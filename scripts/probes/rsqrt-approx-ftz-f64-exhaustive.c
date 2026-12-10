// rsqrt-approx-ftz-f64-exhaustive: `rsqrt.approx.ftz.f64` (9.7.3.17) on the local GPU for every
// one of the 2^32 upper words of the operand, each with the low word 0x00000000 and with the
// low word 0xffffffff, each result tested on the host against what the model allows:
//
//   * the result is a function of the upper word: the two results of an upper word are equal;
//   * the low word of the result is zero;
//   * the table on the upper word `u`, read in the 1.11.20 format (a sign, an exponent of
//     11 bits, a mantissa of 20 bits): a NaN (exponent all ones, mantissa not zero) gives
//     exactly 0x7fffffff00000000; `+Inf` gives `+0`; `-Inf` a NaN; a zero or a subnormal number
//     (exponent zero) the infinity of its sign;
//   * a negative normal upper word (no row in the table; `1.0 / sqrt` of a negative number) a
//     NaN;
//   * a positive normal upper word a positive normal number (`1 / sqrt(t)` lies between
//     2^-512 and 2^511, so no exact result is subnormal).
//
// It counts how many of the NaN results for `-Inf` and for negative normal upper words are
// 0x7fffffff00000000 (the section gives those bits for input NaNs only).
//
// And, as an observation that the section does not fix ("a fast approximation", no bound),
// for a positive normal upper word: the error of the result `r` from `1/sqrt(t)` of the
// truncated operand `t` (the upper word with the low word zero), relative
// (`|r sqrt(t) - 1|`) and in units of the 20-bit mantissa at `1/sqrt(t)`. `q = r * r * t` is
// exact in the host's `long double` (64 bits of significand: `r` and `t` have 21 significant
// bits each, so `q` has at most 63); `sqrtl(q)` and `1/sqrtl(t)` are rounded there, so the
// errors are those of `long double`, about 2^-64 relative, which is far below what they
// measure. A result within half a unit is counted as such by that computation.
//
// The module is assembled by `ptxas -O0 -arch=sm_120` (the toolchain the model is of) and the
// driver loads the assembled image.
//
//   gcc -O2 -o rsqrt-approx-ftz-f64-exhaustive rsqrt-approx-ftz-f64-exhaustive.c
//       -I$CUDA_HOME/include -lcuda -lm   (one line)
//   scripts/gpu.sh ./rsqrt-approx-ftz-f64-exhaustive
//
// Exit status 0 if every result is one the model allows (the shape above).
//
// Observed on an RTX 5090 (target sm_120, PTX ISA 9.2, CUDA 13.2, `ptxas -O0`), 2026-12-10:
// every one of the 2^33 results is allowed. The two results of each upper word are equal, so
// the result is a function of the upper word (for the low words 0 and 0xffffffff), and the low
// word of every result is zero. Of the upper words, 2,097,150 are NaNs (each gives
// 0x7fffffff00000000), 2 infinities (`+Inf` gives `+0`, `-Inf` 0x7fffffff00000000; with the low
// word all ones the operand is a double NaN, and the result is the same), 2,097,152 have the
// exponent zero (the infinity of their sign; with the low word all ones `u = 0` is a subnormal
// double, and the result is still `+Inf`), 2,145,386,496 are negative normal numbers, each of
// which gives 0x7fffffff00000000, and 2,145,386,496 positive normal ones, each of which gives a
// positive normal number. No NaN result is another than 0x7fffffff00000000. As an observation,
// which the model does not have: of the positive normal upper words, 1,023 (the powers of four)
// give `1/sqrt(t)` exactly; 1,193,066,589 results are within half a unit of the 20-bit mantissa
// at `1/sqrt(t)`, 2,144,271,426 within one unit, and 1,115,070 beyond one unit (the largest
// 1.062792 units, u = 00104017, result 5fdfc0a600000000); the largest relative error is
// 9.29789587e-07 = 0.974955 * 2^-20 (u = 002f81ab, result 5fd01ff300000000).
#include <cuda.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#define CK(x) do { CUresult r_ = (x); if (r_ != CUDA_SUCCESS) { const char *s_; cuGetErrorString(r_, &s_); \
  fprintf(stderr, "error %d (%s) at %s\n", (int)r_, s_ ? s_ : "?", #x); exit(1); } } while (0)

// Thread `i` takes the upper word `base + i` and stores the results for the low word zero
// and for the low word all ones.
static const char *ptx =
  ".version 9.2\n.target sm_120\n.address_size 64\n"
  ".visible .entry k(.param .u64 pbuf, .param .u32 pbase)\n{\n"
  "  .reg .u64 %p, %o, %w; .reg .u32 %base, %i, %c, %t, %n; .reg .f64 %a, %r;\n"
  "  ld.param.u64 %p, [pbuf]; ld.param.u32 %base, [pbase];\n"
  "  mov.u32 %c, %ctaid.x; mov.u32 %n, %ntid.x; mov.u32 %t, %tid.x;\n"
  "  mad.lo.u32 %i, %c, %n, %t;\n"
  "  cvt.u64.u32 %o, %i; shl.b64 %o, %o, 4; add.u64 %p, %p, %o;\n"
  "  add.u32 %i, %i, %base; cvt.u64.u32 %w, %i; shl.b64 %w, %w, 32;\n"
  "  mov.b64 %a, %w; rsqrt.approx.ftz.f64 %r, %a; st.global.f64 [%p], %r;\n"
  "  or.b64 %w, %w, 4294967295; mov.b64 %a, %w;\n"
  "  rsqrt.approx.ftz.f64 %r, %a; st.global.f64 [%p+8], %r;\n"
  "  ret;\n}\n";

// Upper words whose two results are printed: the zeros, subnormal ones, the infinities
// (whose operand with the low word all ones is an f64 NaN), NaNs, negative numbers, 1, 2, 4,
// and the ends of the normal range.
#define NSEL 16
static const uint32_t sel[NSEL] = {0x00000000, 0x80000000, 0x00000001, 0x800fffff, 0x7ff00000,
  0xfff00000, 0x7ff00001, 0xfff80000, 0x3ff00000, 0x40000000, 0x40100000, 0xbff00000,
  0x00100000, 0x80100000, 0x7fefffff, 0xffefffff};
static uint64_t selr[NSEL][2];

#define SIGN 0x8000000000000000ull
#define EXP  0x7ff0000000000000ull
#define CNAN 0x7fffffff00000000ull

static int is_nan(uint64_t r) { return (r & EXP) == EXP && (r & 0x000fffffffffffffull) != 0; }

// The shape the model asks of the result for the upper word `u`. Returns 0 if allowed,
// otherwise a number for the kind of failure.
static int check(uint32_t u, uint64_t r) {
  uint64_t s = (uint64_t)(u >> 31) << 63;
  uint32_t ue = (u >> 20) & 0x7ff, um = u & 0xfffff;
  if (r & 0xffffffffull) return 1;                         // low word not zero
  if (ue == 0x7ff && um != 0) return r == CNAN ? 0 : 2;    // input NaN: the canonical NaN
  if (ue == 0x7ff) return s ? (is_nan(r) ? 0 : 3) : (r == 0 ? 0 : 3);  // -Inf: NaN; +Inf: +0
  if (ue == 0) return r == (s | EXP) ? 0 : 4;              // zero or subnormal: infinity
  if (s) return is_nan(r) ? 0 : 5;                         // negative normal: a NaN
  if (r & SIGN) return 6;                                  // positive normal: positive
  if ((r & EXP) == EXP) return 7;                          // infinity or NaN
  if ((r & EXP) == 0) return 8;                            // zero or subnormal
  return 0;
}

// Assemble the module with `ptxas -O0` and read the image.
static void *assemble(void) {
  const char *cuda = getenv("CUDA_HOME") ? getenv("CUDA_HOME") : "/usr/local/cuda";
  char dir[] = "/tmp/rsqrt-f64-exhaustive-XXXXXX", src[64], img[64], cmd[512];
  if (!mkdtemp(dir)) { perror("mkdtemp"); exit(1); }
  snprintf(src, sizeof src, "%s/k.ptx", dir); snprintf(img, sizeof img, "%s/k.cubin", dir);
  FILE *f = fopen(src, "w"); fputs(ptx, f); fclose(f);
  snprintf(cmd, sizeof cmd, "%s/bin/ptxas -O0 -arch=sm_120 -o %s %s", cuda, img, src);
  if (system(cmd) != 0) { fprintf(stderr, "ptxas failed\n"); exit(1); }
  f = fopen(img, "rb"); fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
  void *data = malloc(n); if (fread(data, 1, n, f) != (size_t)n) exit(1); fclose(f);
  remove(src); remove(img); rmdir(dir);
  return data;
}

static long double ld_of(uint64_t w) { double f; memcpy(&f, &w, 8); return (long double)f; }

int main(void) {
  CUdevice dev; CUcontext ctx; CUmodule mod; CUfunction fn; CUdeviceptr d;
  void *image = assemble();
  const size_t chunk = (size_t)1 << 24;
  uint64_t *buf = malloc(chunk * 16);
  CK(cuInit(0)); CK(cuDeviceGet(&dev, 0)); CK(cuCtxCreate(&ctx, NULL, 0, dev));
  CK(cuModuleLoadData(&mod, image)); CK(cuModuleGetFunction(&fn, mod, "k"));
  CK(cuMemAlloc(&d, chunk * 16));
  uint64_t words = 0, differ = 0, fail[9] = {0}, fail1[9] = {0};
  uint64_t nan_w = 0, inf_w = 0, zsub_w = 0, neg_w = 0, pos_w = 0;
  uint64_t neg_canon = 0, neg_other = 0, ninf_canon = 0;
  uint64_t exact = 0, in_half = 0, in_one = 0, beyond_one = 0;
  uint64_t hist[9] = {0};      // error in units: floor(|e|*4) for |e| < 2, then >= 2
  long double worst_rel = 0, worst_ulp = 0; uint32_t worst_rel_u = 0, worst_ulp_u = 0;
  uint64_t worst_rel_r = 0, worst_ulp_r = 0, other_nan = 0;
  int shown = 0;
  for (uint64_t base = 0; base < ((uint64_t)1 << 32); base += chunk) {
    uint32_t b = (uint32_t)base; void *args[2] = {&d, &b};
    CK(cuLaunchKernel(fn, 1 << 14, 1, 1, 1 << 10, 1, 1, 0, 0, args, 0));
    CK(cuCtxSynchronize()); CK(cuMemcpyDtoH(buf, d, chunk * 16));
    for (size_t i = 0; i < chunk; i++) {
      uint32_t u = b + (uint32_t)i;
      uint64_t r0 = buf[2 * i], r1 = buf[2 * i + 1];
      words++;
      for (int k = 0; k < NSEL; k++) if (sel[k] == u) { selr[k][0] = r0; selr[k][1] = r1; }
      if (r0 != r1) {
        differ++;
        if (shown < 20) { printf("DIFFERS  u=%08x  low 0: %016llx  low ffffffff: %016llx\n", u,
                                 (unsigned long long)r0, (unsigned long long)r1); shown++; }
      }
      int c0 = check(u, r0), c1 = check(u, r1);
      fail[c0]++; fail1[c1]++;
      if ((c0 || c1) && shown < 40) {
        printf("NOT ALLOWED (%d,%d)  u=%08x  low 0: %016llx  low ffffffff: %016llx\n", c0, c1, u,
               (unsigned long long)r0, (unsigned long long)r1); shown++;
      }
      if (is_nan(r0) && r0 != CNAN) other_nan++;
      if (is_nan(r1) && r1 != CNAN) other_nan++;
      uint32_t ue = (u >> 20) & 0x7ff, um = u & 0xfffff;
      if (ue == 0x7ff) {
        if (um) nan_w++;
        else { inf_w++; if ((u >> 31) && r0 == CNAN && r1 == CNAN) ninf_canon++; }
        continue;
      }
      if (ue == 0) { zsub_w++; continue; }
      if (u >> 31) {
        neg_w++;
        if (r0 == CNAN && r1 == CNAN) neg_canon++; else neg_other++;
        continue;
      }
      pos_w++;
      if (c0) continue;
      long double t = ld_of((uint64_t)u << 32), y = ld_of(r0);
      long double q = y * y * t;                           // exact: at most 63 bits
      long double rel = fabsl(sqrtl(q) - 1.0L);
      if (rel > worst_rel) { worst_rel = rel; worst_rel_u = u; worst_rel_r = r0; }
      long double y0 = 1.0L / sqrtl(t);
      int e; frexpl(y0, &e);                               // 2^(e-1) <= y0 < 2^e
      long double unit = ldexpl(1.0L, e - 1 - 20);
      long double err = fabsl(y - y0) / unit;
      if (err > worst_ulp) { worst_ulp = err; worst_ulp_u = u; worst_ulp_r = r0; }
      if (q == 1.0L) exact++;
      if (err <= 1.0L) in_one++; else beyond_one++;
      if (err <= 0.5L) in_half++;
      int k = (int)(err * 4); if (k > 8) k = 8; hist[k]++;
    }
  }
  printf("upper words: %llu (NaN %llu, infinity %llu, zero or subnormal %llu, negative normal %llu, positive normal %llu)\n",
         (unsigned long long)words, (unsigned long long)nan_w, (unsigned long long)inf_w,
         (unsigned long long)zsub_w, (unsigned long long)neg_w, (unsigned long long)pos_w);
  printf("results that differ between the low word 0 and 0xffffffff: %llu\n",
         (unsigned long long)differ);
  const char *kinds[9] = {"allowed", "low word not zero", "NaN: not 0x7fffffff00000000",
                          "infinity: -Inf not a NaN, or +Inf not +0", "zero/subnormal: not the infinity of its sign",
                          "negative normal: not a NaN", "positive normal: negative",
                          "positive normal: infinity or NaN", "positive normal: zero or subnormal"};
  for (int k = 0; k < 9; k++)
    printf("  %-46s low 0: %llu   low ffffffff: %llu\n", kinds[k], (unsigned long long)fail[k],
           (unsigned long long)fail1[k]);
  printf("NaN results other than 0x7fffffff00000000: %llu\n", (unsigned long long)other_nan);
  printf("-Inf with both results 0x7fffffff00000000: %llu of 1\n", (unsigned long long)ninf_canon);
  printf("negative normal upper words with both results 0x7fffffff00000000: %llu; others: %llu\n",
         (unsigned long long)neg_canon, (unsigned long long)neg_other);
  printf("positive normal: 1/sqrt(t) exactly: %llu; within half a unit of the 20-bit mantissa at 1/sqrt(t): %llu; within one unit: %llu; beyond one unit: %llu\n",
         (unsigned long long)exact, (unsigned long long)in_half, (unsigned long long)in_one,
         (unsigned long long)beyond_one);
  printf("error in units at 1/sqrt(t), by quarters [0,.25) [.25,.5) ... [1.75,2) [2,inf):");
  for (int k = 0; k < 9; k++) printf(" %llu", (unsigned long long)hist[k]);
  printf("\n");
  printf("largest relative error |r sqrt(t) - 1|: %.9Lg = %.6Lf * 2^-20 (u=%08x, result %016llx)\n",
         worst_rel, worst_rel * ldexpl(1.0L, 20), worst_rel_u, (unsigned long long)worst_rel_r);
  printf("largest error in units of the 20-bit mantissa at 1/sqrt(t): %.6Lf (u=%08x, result %016llx)\n",
         worst_ulp, worst_ulp_u, (unsigned long long)worst_ulp_r);
  for (int k = 0; k < NSEL; k++)
    printf("u=%08x  low 0: %016llx  low ffffffff: %016llx\n", sel[k], (unsigned long long)selr[k][0],
           (unsigned long long)selr[k][1]);
  cuMemFree(d); cuModuleUnload(mod); cuCtxDestroy(ctx);
  int bad = differ != 0;
  for (int k = 1; k < 9; k++) bad |= fail[k] || fail1[k];
  return bad;
}
