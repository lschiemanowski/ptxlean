// rcp-approx-ftz-f64-exhaustive: `rcp.approx.ftz.f64` (9.7.3.14) on the local GPU for every
// one of the 2^32 upper words of the operand, each with the low word 0x00000000 and with the
// low word 0xffffffff, each result tested on the host against what the section fixes:
//
//   * the result is a function of the upper word: the two results of an upper word are equal;
//   * the low word of the result is zero;
//   * the table on the upper word `u`, read in the 1.11.20 format (a sign, an exponent of
//     11 bits, a mantissa of 20 bits): a NaN (exponent all ones, mantissa not zero) gives
//     exactly 0x7fffffff00000000; an infinity (exponent all ones, mantissa zero) the zero of
//     its sign; a zero or a subnormal number (exponent zero) the infinity of its sign;
//   * for a normal upper word the result has its sign, is finite and is not subnormal (a
//     subnormal result is flushed to a zero of its sign).
//
// And, as an observation that the section does not fix ("a fast, gross approximation", no
// bound), for a normal upper word whose result is a number: the error of the result `r` from
// the exact reciprocal `1/t` of the truncated operand `t` (the upper word with the low word
// zero), relative (`|r t - 1|`) and in units of the 20-bit mantissa at `1/t`
// (`2^(floor(log2(1/t)) - 20)`, with no lower bound on the exponent), and how many results are
// within one such unit, within half of one, and are `1/t` rounded to nearest in 21 bits. The
// products are exact: `t` and `r` have 21 significant bits each, so `r * t` has at most 42
// and lies near 1, and `r * t - 1` is exact (Sterbenz). For the operands whose exact
// reciprocal is at most 2^-1022 (`|t| >= 2^1022`), it counts which results are a zero and
// which a number.
//
// The module is assembled by `ptxas -O0 -arch=sm_120` (the toolchain the model is of) and the
// driver loads the assembled image.
//
//   gcc -O2 -o rcp-approx-ftz-f64-exhaustive rcp-approx-ftz-f64-exhaustive.c
//       -I$CUDA_HOME/include -lcuda -lm   (one line)
//   scripts/gpu.sh ./rcp-approx-ftz-f64-exhaustive
//
// Exit status 0 if every result is one the section allows (the shape above).
//
// Observed on an RTX 5090 (target sm_120, PTX ISA 9.2, CUDA 13.2, `ptxas -O0`), 2026-12-10:
// every one of the 2^33 results is allowed. The two results of each upper word are equal, so
// the result is a function of the upper word, and the low word of every result is zero. Of the
// upper words, 2,097,150 are NaNs (each gives 0x7fffffff00000000), 2 infinities (the zero of
// their sign; with the low word all ones the operand is a double NaN, and the result is still
// the zero), 2,097,152 have the exponent zero (the infinity of their sign; with the low word all
// ones `u = 0` is a subnormal double, and the result is still `+Inf`), and 4,290,772,992 are
// normal. Of the normal ones, 4,194,302 give a zero of their sign, all of them with
// `|t| > 2^1022`, where `1/t` is below 2^-1022; `t = +-2^1022` gives `+-2^-1022`, and no
// operand with `|t| < 2^1022` gives a zero. As an observation, which the model does not
// have: the other 4,286,578,690 results are within one unit of the 20-bit mantissa at `1/t`
// (the largest 0.988606 units, u = 0010803b, result 7fcf075200000000), 2,437,960,562 of
// them within half a unit; the largest relative error is 9.25461791e-07 = 0.970417 * 2^-20
// (u = 001fe8bf, result 7fc00ba800000000).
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
  "  mov.b64 %a, %w; rcp.approx.ftz.f64 %r, %a; st.global.f64 [%p], %r;\n"
  "  or.b64 %w, %w, 4294967295; mov.b64 %a, %w;\n"
  "  rcp.approx.ftz.f64 %r, %a; st.global.f64 [%p+8], %r;\n"
  "  ret;\n}\n";

// Upper words whose two results are printed: the zeros, subnormal ones, the infinities
// (whose operand with the low word all ones is an f64 NaN), NaNs, 1, 2, the ends of the
// normal range and the words about 2^1022.
#define NSEL 16
static const uint32_t sel[NSEL] = {0x00000000, 0x80000000, 0x00000001, 0x800fffff, 0x7ff00000,
  0xfff00000, 0x7ff00001, 0xfff80000, 0x3ff00000, 0xc0000000, 0x00100000, 0x7fefffff,
  0x7fd00000, 0x7fcfffff, 0xffd00001, 0x3ff80000};
static uint64_t selr[NSEL][2];

static double d_of(uint64_t w) { double f; memcpy(&f, &w, 8); return f; }

#define SIGN 0x8000000000000000ull
#define EXP  0x7ff0000000000000ull

// The shape the section asks of the result for the upper word `u`. Returns 0 if allowed,
// otherwise a number for the kind of failure.
static int check(uint32_t u, uint64_t r) {
  uint64_t s = (uint64_t)(u >> 31) << 63;
  uint32_t ue = (u >> 20) & 0x7ff, um = u & 0xfffff;
  if (r & 0xffffffffull) return 1;                         // low word not zero
  if (ue == 0x7ff && um != 0) return r == 0x7fffffff00000000ull ? 0 : 2;
  if (ue == 0x7ff) return r == s ? 0 : 3;                  // infinity: zero of its sign
  if (ue == 0) return r == (s | EXP) ? 0 : 4;              // zero or subnormal: infinity
  if ((r & SIGN) != s) return 5;                           // sign
  if ((r & EXP) == EXP) return 6;                          // infinity or NaN
  if ((r & EXP) == 0 && (r & ~SIGN) != 0) return 7;        // subnormal
  return 0;
}

// Assemble the module with `ptxas -O0` and read the image.
static void *assemble(void) {
  const char *cuda = getenv("CUDA_HOME") ? getenv("CUDA_HOME") : "/usr/local/cuda";
  char dir[] = "/tmp/rcp-f64-exhaustive-XXXXXX", src[64], img[64], cmd[512];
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

int main(void) {
  CUdevice dev; CUcontext ctx; CUmodule mod; CUfunction fn; CUdeviceptr d;
  void *image = assemble();
  const size_t chunk = (size_t)1 << 24;
  uint64_t *buf = malloc(chunk * 16);
  CK(cuInit(0)); CK(cuDeviceGet(&dev, 0)); CK(cuCtxCreate(&ctx, NULL, 0, dev));
  CK(cuModuleLoadData(&mod, image)); CK(cuModuleGetFunction(&fn, mod, "k"));
  CK(cuMemAlloc(&d, chunk * 16));
  uint64_t words = 0, differ = 0, fail[8] = {0}, fail1[8] = {0};
  uint64_t nan_w = 0, inf_w = 0, zsub_w = 0, normal_w = 0;
  uint64_t num = 0, zero_res = 0, zero_low = 0, zero_high = 0, num_high = 0;
  uint64_t in_half = 0, in_one = 0, beyond_one = 0, nearest = 0;
  uint64_t hist[9] = {0};      // error in units: floor(|e|*4) for |e| < 2, then >= 2
  double worst_rel = 0, worst_ulp = 0; uint32_t worst_rel_u = 0, worst_ulp_u = 0;
  uint64_t worst_rel_r = 0, worst_ulp_r = 0;
  uint32_t first_zero_low = 0; int have_zero_low = 0; int shown = 0;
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
      uint32_t ue = (u >> 20) & 0x7ff, um = u & 0xfffff;
      if (ue == 0x7ff) { if (um) nan_w++; else inf_w++; continue; }
      if (ue == 0) { zsub_w++; continue; }
      normal_w++;
      if (c0) continue;
      double x = fabs(d_of((uint64_t)u << 32));
      int high = x >= ldexp(1.0, 1022);                   // exact 1/t at most 2^-1022
      if ((r0 & ~SIGN) == 0) {
        zero_res++;
        if (high) zero_high++;
        else { zero_low++; if (!have_zero_low) { first_zero_low = u; have_zero_low = 1; } }
        continue;
      }
      if (high) num_high++;
      num++;
      double y = fabs(d_of(r0));
      double rel = fabs(x * y - 1.0);
      if (rel > worst_rel) { worst_rel = rel; worst_rel_u = u; worst_rel_r = r0; }
      int e; frexp(x, &e);                                 // 2^(e-1) <= x < 2^e
      int pow2 = (x == ldexp(1.0, e - 1));
      int eq = pow2 ? (1 - e) : (-e);                      // 2^eq <= 1/x < 2^(eq+1)
      double unit = ldexp(1.0, eq - 20);
      double err = rel / (unit * x);                       // |y - 1/x| in units at 1/x
      if (err > worst_ulp) { worst_ulp = err; worst_ulp_u = u; worst_ulp_r = r0; }
      if (err <= 1.0) in_one++; else beyond_one++;
      if (err <= 0.5) { in_half++; nearest++; }
      int k = (int)(err * 4); if (k > 8) k = 8; hist[k]++;
    }
  }
  printf("upper words: %llu (NaN %llu, infinity %llu, zero or subnormal %llu, normal %llu)\n",
         (unsigned long long)words, (unsigned long long)nan_w, (unsigned long long)inf_w,
         (unsigned long long)zsub_w, (unsigned long long)normal_w);
  printf("results that differ between the low word 0 and 0xffffffff: %llu\n",
         (unsigned long long)differ);
  const char *kinds[8] = {"allowed", "low word not zero", "NaN not 0x7fffffff00000000",
                          "infinity: not the zero of its sign", "zero/subnormal: not the infinity of its sign",
                          "normal: other sign", "normal: infinity or NaN", "normal: subnormal"};
  for (int k = 0; k < 8; k++)
    printf("  %-46s low 0: %llu   low ffffffff: %llu\n", kinds[k], (unsigned long long)fail[k],
           (unsigned long long)fail1[k]);
  printf("normal upper words, results a zero: %llu (|t| >= 2^1022: %llu; |t| < 2^1022: %llu%s",
         (unsigned long long)zero_res, (unsigned long long)zero_high, (unsigned long long)zero_low,
         have_zero_low ? ", first at u=" : ")\n");
  if (have_zero_low) printf("%08x)\n", first_zero_low);
  printf("normal upper words with |t| >= 2^1022 whose result is a number: %llu\n",
         (unsigned long long)num_high);
  printf("results a number: %llu; within half a unit of the 20-bit mantissa at 1/t: %llu; within one unit: %llu; beyond one unit: %llu\n",
         (unsigned long long)num, (unsigned long long)nearest, (unsigned long long)in_one,
         (unsigned long long)beyond_one);
  printf("error in units at 1/t, by quarters [0,.25) [.25,.5) ... [1.75,2) [2,inf):");
  for (int k = 0; k < 9; k++) printf(" %llu", (unsigned long long)hist[k]);
  printf("\n");
  printf("largest relative error |r t - 1|: %.9g = %.6f * 2^-20 (u=%08x, result %016llx)\n",
         worst_rel, worst_rel * ldexp(1.0, 20), worst_rel_u, (unsigned long long)worst_rel_r);
  printf("largest error in units of the 20-bit mantissa at 1/t: %.6f (u=%08x, result %016llx)\n",
         worst_ulp, worst_ulp_u, (unsigned long long)worst_ulp_r);
  for (int k = 0; k < NSEL; k++)
    printf("u=%08x  low 0: %016llx  low ffffffff: %016llx\n", sel[k], (unsigned long long)selr[k][0],
           (unsigned long long)selr[k][1]);
  cuMemFree(d); cuModuleUnload(mod); cuCtxDestroy(ctx);
  int bad = differ != 0;
  for (int k = 1; k < 8; k++) bad |= fail[k] || fail1[k];
  return bad;
}
