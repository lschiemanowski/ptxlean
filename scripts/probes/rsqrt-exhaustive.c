// rsqrt-exhaustive: `rsqrt.approx.f32` and `rsqrt.approx.ftz.f32` on the local GPU for every
// one of the 2^32 single-precision encodings, each result tested on the host against the set of
// results the model allows (`Rsqrt.allowed` in `PTXLean/Instructions/Rsqrt.lean`):
//
//   a NaN for a NaN, for -Inf and for a negative number that is not zero; +0 for +Inf; -Inf for
//   -0 and +Inf for +0; for a positive number a result within the relative error
//   E = 1.071773462537 * 2^-23 of 1/sqrt(x): |r - 1/sqrt(x)| <= E / sqrt(x). With `.ftz` a subnormal
//   operand is a zero of its sign, and the result is the infinity of that sign.
//
// The test is exact. The relative error |r sqrt(x) - 1| is first computed in double precision,
// where it is within about 2^-51 of the true one: a result whose computed error is more than
// 2^-43 from E is decided by it. Nearer the bound it is decided in integers: for r > 0 the
// bound is (1 - E)^2 <= r^2 x <= (1 + E)^2, and with E = N / D, N = 1071773462537,
// D = 10^12 * 2^23 = 5^12 * 2^35, that is (D - N)^2 <= r^2 x * 5^24 * 2^70 <= (D + N)^2. Both
// sides are an integer of at most 128 bits times a power of two (r^2 x has a significand of at
// most 72 bits, 5^24 is below 2^56, D + N below 2^63), compared in 128-bit integers.
//
// Then `rsqrt.approx.f64` on 2^28 positive finite double-precision operands of pseudo-random bits
// (a fixed seed): whether each result is a positive finite number, as the model asks; and, for
// an observation and not for the model, the largest relative error
// |r sqrt(x) - 1| seen, in units of 2^-52, computed in the host's `long double` (64 bits of
// significand: within about 2^-62 of the true one), and how the results lie relative to
// 1/sqrt(x) rounded to nearest (computed in `long double` and rounded to a double, which is the
// correctly rounded value unless 1/sqrt(x) is within about 2^-63 of a midpoint).
//
// The module is assembled by `ptxas -O0 -arch=sm_120` (the toolchain the model is of, as for
// the probes and the fuzzer), and the driver loads the assembled image; it is not handed the
// text, which it would compile with its own settings. So what this shows is of the module
// `ptxas -O0` assembles, and of nothing else.
//
// Prints how many results are allowed, how they lie relative to the correctly rounded value
// (for single precision the host's 1/sqrt in double precision rounded to a single: equal, one
// or two below, one or two above, another), how many
// were decided in integers, the largest relative error seen in units of 2^-23 (as computed in
// double precision) and as a fraction of E, and the first results that are not allowed. It
// counts the NaN results that are not `0x7fffffff`. Exit status 0 if every result is allowed.
//
// Observed on an RTX 5090 (target sm_120, PTX ISA 9.2, CUDA 13.2, `ptxas -O0`), 2026-12-08, in six
// minutes, with the bound of twelve decimals: the integer test agrees with the one in double
// precision on 3,984,172 pairs; every result is allowed, and every NaN result is `0x7fffffff`.
// Of the 2^32 results of `rsqrt.approx.f32`, 1,675,780,935 are the rounded value, 298,845,300
// the number below it, 164,467,786 the number above it, 1,018 the second number below it, none
// the second number above it, none another allowed result, and 2,155,872,257 are for special
// operands; the largest relative error is 1.045795 * 2^-23 = 0.975761 of the bound
// (a = 0x00000041). Of `rsqrt.approx.ftz.f32`: 1,669,171,922, 297,737,657, 163,795,837, 1,016,
// 0, 0 and 2,164,260,864; the same largest error (a = 0x01020000). No result was near enough to
// the bound to be decided in integers. `rsqrt.approx.f64` on 2^28 operands: every result a
// positive finite number; 268,266,810 rounded to nearest, 141,822 one below, 26,824 one above,
// no other and no NaN; the largest relative error is 0.507812 * 2^-52 (a = 0x164ff50b097d493b).
//
//   gcc -O2 -o rsqrt-exhaustive rsqrt-exhaustive.c -I$CUDA_HOME/include -lcuda -lm
//   scripts/gpu.sh ./rsqrt-exhaustive
#include <cuda.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#define CK(x) do { CUresult r_ = (x); if (r_ != CUDA_SUCCESS) { const char *s_; cuGetErrorString(r_, &s_); \
  fprintf(stderr, "error %d (%s) at %s\n", (int)r_, s_ ? s_ : "?", #x); exit(1); } } while (0)

// Thread `i` of the launch takes the encoding `base + i` and stores the two results; `k64`
// takes the double-precision operand `i` of the buffer and stores its result in its place.
static const char *ptx =
  ".version 9.2\n.target sm_120\n.address_size 64\n"
  ".visible .entry k(.param .u64 pbuf, .param .u32 pbase)\n{\n"
  "  .reg .u64 %p, %o; .reg .u32 %base, %i, %c, %t, %n; .reg .f32 %a, %r;\n"
  "  ld.param.u64 %p, [pbuf]; ld.param.u32 %base, [pbase];\n"
  "  mov.u32 %c, %ctaid.x; mov.u32 %n, %ntid.x; mov.u32 %t, %tid.x;\n"
  "  mad.lo.u32 %i, %c, %n, %t;\n"
  "  cvt.u64.u32 %o, %i; shl.b64 %o, %o, 3; add.u64 %p, %p, %o;\n"
  "  add.u32 %i, %i, %base; mov.b32 %a, %i;\n"
  "  rsqrt.approx.f32 %r, %a; st.global.f32 [%p], %r;\n"
  "  rsqrt.approx.ftz.f32 %r, %a; st.global.f32 [%p+4], %r;\n"
  "  ret;\n}\n"
  ".visible .entry k64(.param .u64 pbuf)\n{\n"
  "  .reg .u64 %p, %o; .reg .u32 %i, %c, %t, %n; .reg .f64 %a, %r;\n"
  "  ld.param.u64 %p, [pbuf];\n"
  "  mov.u32 %c, %ctaid.x; mov.u32 %n, %ntid.x; mov.u32 %t, %tid.x;\n"
  "  mad.lo.u32 %i, %c, %n, %t;\n"
  "  cvt.u64.u32 %o, %i; shl.b64 %o, %o, 3; add.u64 %p, %p, %o;\n"
  "  ld.global.f64 %a, [%p]; rsqrt.approx.f64 %r, %a; st.global.f64 [%p], %r;\n"
  "  ret;\n}\n";

typedef unsigned __int128 u128;

static float f_of(uint32_t w) { float f; memcpy(&f, &w, 4); return f; }
static uint32_t w_of(float f) { uint32_t w; memcpy(&w, &f, 4); return w; }
static double d_of(uint64_t w) { double f; memcpy(&f, &w, 8); return f; }
static uint64_t dw_of(double f) { uint64_t w; memcpy(&w, &f, 8); return w; }
static int is_nan(uint32_t w) { return (w & 0x7fffffffu) > 0x7f800000u; }
static int is_inf(uint32_t w) { return (w & 0x7fffffffu) == 0x7f800000u; }
static int is_zero(uint32_t w) { return (w & 0x7fffffffu) == 0; }
static int is_sub(uint32_t w) { return (w & 0x7f800000u) == 0 && !is_zero(w); }

// A positive finite encoding as m * 2^e.
static void split(uint32_t w, uint64_t *m, int *e) {
  uint32_t ex = (w >> 23) & 0xff, fr = w & 0x7fffff;
  if (ex == 0) { *m = fr; *e = -149; } else { *m = (1u << 23) | fr; *e = (int)ex - 150; }
}

static int bitlen(u128 v) {
  uint64_t hi = (uint64_t)(v >> 64), lo = (uint64_t)v;
  return hi ? 128 - __builtin_clzll(hi) : (lo ? 64 - __builtin_clzll(lo) : 0);
}

// The sign of A * 2^a - B * 2^b, for A, B > 0 below 2^128.
static int cmp_scaled(u128 A, int a, u128 B, int b) {
  int la = bitlen(A) + a, lb = bitlen(B) + b;
  if (la != lb) return la < lb ? -1 : 1;
  if (a >= b) A <<= (a - b); else B <<= (b - a);
  return A < B ? -1 : (A > B ? 1 : 0);
}

static const double E = 1.071773462537 * 0x1p-23;   // within 2^-52 of its size of N / D
static uint64_t exact_tests = 0;

// The relative error |r sqrt(a) - 1| of the positive finite `r` for the positive finite `a`, in
// double precision.
static double rel_of(uint32_t a, uint32_t r) {
  return fabs((double)f_of(r) * sqrt((double)f_of(a)) - 1.0);
}

// The same in integers: `r` (positive finite) is within the relative error E of 1/sqrt(a).
static int within_exact(uint32_t a, uint32_t r) {
  uint64_t mx, mr; int ex, er;
  split(a, &mx, &ex); split(r, &mr, &er);
  const u128 five24 = 59604644775390625ull;                       // 5^24
  u128 lhs = (u128)mr * mr * mx * five24;                          // r^2 x 5^24 / 2^(2er+ex)
  const u128 D = (u128)244140625 << 35, N = 1071773462537ull;      // 5^12 * 2^35 = 10^12 * 2^23
  u128 hi = (D + N) * (D + N), lo = (D - N) * (D - N);
  return cmp_scaled(lhs, 2 * er + ex + 70, hi, 0) <= 0 && cmp_scaled(lo, 0, lhs, 2 * er + ex + 70) <= 0;
}

// `r` is within the relative error E of 1/sqrt(a), for the positive finite `a`.
static int within(uint32_t a, uint32_t r) {
  if (is_nan(r) || is_inf(r) || is_zero(r) || (r >> 31)) return 0;
  double rel = rel_of(a, r);
  if (rel < E - 0x1p-43) return 1;
  if (rel > E + 0x1p-43) return 0;
  exact_tests++;
  return within_exact(a, r);
}

// A check of the integer test against the one in double precision, where that one is
// decisive: on 4,000,000 pairs of an operand and a result near its value, up to four units
// away. Stops the program if they differ.
static void self_test(void) {
  uint64_t checked = 0, s = 0x2026120800000001ull;
  for (int i = 0; i < 4000000; i++) {
    s ^= s << 13; s ^= s >> 7; s ^= s << 17;
    uint32_t a = (uint32_t)(s >> 33);                              // positive
    if (is_zero(a) || is_inf(a) || is_nan(a)) continue;
    uint32_t ref = w_of((float)(1.0 / sqrt((double)f_of(a))));
    uint32_t r = ref + (int)((s >> 8) % 9) - 4;
    if (is_nan(r) || is_inf(r) || is_zero(r) || (r >> 31)) continue;
    double rel = rel_of(a, r);
    if (fabs(rel - E) < 0x1p-40) continue;
    checked++;
    if (within_exact(a, r) != (rel < E)) {
      fprintf(stderr, "the integer test differs: a=%08x r=%08x rel=%g\n", a, r, rel); exit(2);
    }
  }
  printf("the integer test agrees with the one in double precision on %llu pairs\n",
         (unsigned long long)checked);
}

static int allowed(uint32_t a, uint32_t r, int ftz) {
  if (ftz && is_sub(a)) a &= 0x80000000u;
  if (is_nan(a)) return is_nan(r);
  if (is_inf(a)) return (a >> 31) ? is_nan(r) : r == 0;
  if (is_zero(a)) return r == ((a & 0x80000000u) | 0x7f800000u);
  if (a >> 31) return is_nan(r);
  return within(a, r);
}

// Assemble the module with `ptxas -O0` and read the image.
static void *assemble(void) {
  const char *cuda = getenv("CUDA_HOME") ? getenv("CUDA_HOME") : "/usr/local/cuda";
  char dir[] = "/tmp/rsqrt-exhaustive-XXXXXX", src[64], img[64], cmd[512];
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

static uint64_t rng = 0x9731600000000001ull;
static uint64_t next(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

int main(void) {
  CUdevice dev; CUcontext ctx; CUmodule mod; CUfunction fn, fn64; CUdeviceptr d;
  self_test();
  void *image = assemble();
  const size_t chunk = (size_t)1 << 24;
  uint32_t *buf = malloc(chunk * 8);
  CK(cuInit(0)); CK(cuDeviceGet(&dev, 0)); CK(cuCtxCreate(&ctx, NULL, 0, dev));
  CK(cuModuleLoadData(&mod, image)); CK(cuModuleGetFunction(&fn, mod, "k"));
  CK(cuModuleGetFunction(&fn64, mod, "k64"));
  CK(cuMemAlloc(&d, chunk * 8));
  // [form][0: equal to the rounded value, 1: one below, 2: one above, 3: a special operand
  //        (NaN, infinity, zero, negative, and with .ftz a subnormal one), 4: two below,
  //        5: two above, 6: another allowed result, 7: not allowed]
  uint64_t count[2][8]; memset(count, 0, sizeof count);
  double worst[2] = {0, 0}; uint32_t worst_a[2] = {0, 0}, worst_r[2] = {0, 0};
  int shown = 0; uint64_t othernan[2] = {0, 0};
  for (uint64_t base = 0; base < ((uint64_t)1 << 32); base += chunk) {
    uint32_t b = (uint32_t)base; void *args[2] = {&d, &b};
    CK(cuLaunchKernel(fn, 1 << 14, 1, 1, 1 << 10, 1, 1, 0, 0, args, 0));
    CK(cuCtxSynchronize()); CK(cuMemcpyDtoH(buf, d, chunk * 8));
    for (size_t i = 0; i < chunk; i++) {
      uint32_t a = b + (uint32_t)i;
      for (int ftz = 0; ftz < 2; ftz++) {
        uint32_t r = buf[2 * i + ftz];
        uint32_t af = (ftz && is_sub(a)) ? (a & 0x80000000u) : a;
        int special = is_nan(af) || is_inf(af) || is_zero(af) || (af >> 31);
        uint32_t ref = special ? 0 : w_of((float)(1.0 / sqrt((double)f_of(af))));
        int ok = allowed(a, r, ftz), cls;
        if (!ok) cls = 7;
        else if (special) cls = 3;
        else if (r == ref) cls = 0;
        else if (r + 1 == ref) cls = 1;
        else if (r == ref + 1) cls = 2;
        else if (r + 2 == ref) cls = 4;
        else if (r == ref + 2) cls = 5;
        else cls = 6;
        count[ftz][cls]++;
        if (is_nan(r) && r != 0x7fffffffu) othernan[ftz]++;
        if (!special && !is_nan(r) && !is_inf(r) && !is_zero(r)) {
          double rel = rel_of(af, r);
          if (rel > worst[ftz]) { worst[ftz] = rel; worst_a[ftz] = a; worst_r[ftz] = r; }
        }
        if ((cls == 7 || cls == 6) && shown < 40) {
          printf("%s  a=%08x  %s  result=%08x  rounded=%08x\n", cls == 7 ? "NOT ALLOWED" : "other",
                 a, ftz ? "rsqrt.approx.ftz.f32" : "rsqrt.approx.f32    ", r, ref);
          shown++;
        }
      }
    }
  }
  for (int ftz = 0; ftz < 2; ftz++)
    printf("%s: equal to the rounded value %llu, one below %llu, one above %llu, two below %llu, "
           "two above %llu, special operand %llu, other allowed %llu, NOT ALLOWED %llu; largest "
           "relative error %.6f * 2^-23 = %.6f of the bound (a=%08x, result=%08x)\n",
           ftz ? "rsqrt.approx.ftz.f32" : "rsqrt.approx.f32",
           (unsigned long long)count[ftz][0], (unsigned long long)count[ftz][1],
           (unsigned long long)count[ftz][2], (unsigned long long)count[ftz][4],
           (unsigned long long)count[ftz][5], (unsigned long long)count[ftz][3],
           (unsigned long long)count[ftz][6], (unsigned long long)count[ftz][7],
           worst[ftz] * 8388608.0, worst[ftz] / E, worst_a[ftz], worst_r[ftz]);
  printf("NaN results other than 0x7fffffff: %llu without .ftz, %llu with it\n",
         (unsigned long long)othernan[0], (unsigned long long)othernan[1]);
  printf("results decided in integers, near the bound: %llu\n", (unsigned long long)exact_tests);

  // Double precision, on a sample: the model asks a positive finite result (`notpos64` counts
  // the others); the error is an observation.
  uint64_t *ops = malloc(chunk * 8), *res = malloc(chunk * 8);
  uint64_t c64[4] = {0, 0, 0, 0}, nan64 = 0, notpos64 = 0; long double worst64 = 0; uint64_t wa = 0, wr = 0;
  for (int round = 0; round < 16; round++) {
    for (size_t i = 0; i < chunk; i++) {
      uint64_t x;
      do { x = next() >> 1; } while ((x >> 52) == 0x7ff || x == 0);   // positive finite
      ops[i] = x;
    }
    CK(cuMemcpyHtoD(d, ops, chunk * 8));
    void *args[1] = {&d};
    CK(cuLaunchKernel(fn64, 1 << 14, 1, 1, 1 << 10, 1, 1, 0, 0, args, 0));
    CK(cuCtxSynchronize()); CK(cuMemcpyDtoH(res, d, chunk * 8));
    for (size_t i = 0; i < chunk; i++) {
      uint64_t a = ops[i], r = res[i];
      if ((r >> 63) || r == 0 || ((r >> 52) & 0x7ff) == 0x7ff) notpos64++;
      if (((r >> 52) & 0x7ff) == 0x7ff && (r & 0xfffffffffffffull)) { nan64++; continue; }
      long double s = sqrtl((long double)d_of(a));
      long double rel = fabsl((long double)d_of(r) * s - 1.0L);
      if (rel > worst64) { worst64 = rel; wa = a; wr = r; }
      uint64_t ref = dw_of((double)(1.0L / s));
      c64[r == ref ? 0 : r + 1 == ref ? 1 : r == ref + 1 ? 2 : 3]++;
    }
  }
  printf("rsqrt.approx.f64 on %llu positive finite operands: equal to the rounded value %llu, one "
         "below %llu, one above %llu, other %llu, NaN %llu, NOT A POSITIVE FINITE NUMBER %llu; "
         "largest relative error %.6Lf * 2^-52 "
         "(a=%016llx, result=%016llx)\n", (unsigned long long)(16 * chunk),
         (unsigned long long)c64[0], (unsigned long long)c64[1], (unsigned long long)c64[2],
         (unsigned long long)c64[3], (unsigned long long)nan64, (unsigned long long)notpos64, worst64 * 4503599627370496.0L,
         (unsigned long long)wa, (unsigned long long)wr);
  cuMemFree(d); cuModuleUnload(mod); cuCtxDestroy(ctx);
  return (count[0][7] || count[1][7] || notpos64) ? 1 : 0;
}
