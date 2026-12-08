// sqrt-exhaustive: `sqrt.approx.f32` and `sqrt.approx.ftz.f32` on the local GPU for every one
// of the 2^32 single-precision encodings, each result tested on the host against the set of
// results the model allows (`Sqrt.allowed` in `PTXLean/Instructions/Sqrt.lean`):
//
//   a NaN for a NaN, for -Inf and for a negative number that is not zero; +Inf for +Inf; the
//   zero itself for a zero; for a positive number a result within the relative error 2^-23
//   of the exact square root: |r - sqrt(x)| <= 2^-23 * sqrt(x). With `.ftz` a subnormal
//   operand is a zero of its sign, and the result is that zero.
//
// The test is exact. The relative error is first computed in double precision, where the
// root of a single is within 2^-53 of its size and the difference with the result exact up
// to that, so the computed error is within 2^-51 of the true one: a result whose computed
// error is more than 2^-43 from the bound 2^-23 is decided by it. Nearer the bound it is
// decided in integers: for r > 0, |r - sqrt(x)| <= e * sqrt(x) is
// r / (1 + e) <= sqrt(x) <= r / (1 - e), and squaring, with e = 2^-23,
// (2^23 - 1)^2 * x <= 2^46 * r^2 <= (2^23 + 1)^2 * x. Both sides are a significand of at most
// 71 bits times a power of two, compared in 128-bit integers.
//
// The module is assembled by `ptxas -O0 -arch=sm_120` (the toolchain the model is of, as for
// the probes and the fuzzer), and the driver loads the assembled image; it is not handed the
// text, which it would compile with its own settings.
//
// Prints how many results are allowed, how they lie relative to the correctly rounded square
// root (the host's `sqrtf`, round to nearest), how many were decided in integers, the
// largest relative error seen against the exact root, in units of 2^-23 (as computed in
// double precision), and the first results that are not allowed. Exit status 0 if every
// result is allowed. It also counts the NaN results that are not `0x7fffffff`. It takes a few
// minutes.
//
// Observed on an RTX 5090 (target sm_120, PTX ISA 9.2, CUDA 13.2, `ptxas -O0`), 2026-12-08:
// every result is allowed, and every NaN result is `0x7fffffff`. (A first version handed the
// text to the driver; its counts were the same.) Of the 2^32 results of `sqrt.approx.f32`, 1,778,281,860 are the correctly
// rounded root, 331,824,969 the number below it, 28,988,210 the number above it, and
// 2,155,872,257 are for special operands; the largest relative error is 0.838925 * 2^-23
// (a = 0x0021202a). Of `sqrt.approx.ftz.f32`: 1,771,321,451, 330,517,754, 28,867,227 and
// 2,164,260,864; 0.838925 * 2^-23 (a = 0x008480a8). No result was near enough to the bound to
// be decided in integers.
//
//   gcc -O2 -o sqrt-exhaustive sqrt-exhaustive.c -I$CUDA_HOME/include -lcuda -lm
//   scripts/gpu.sh ./sqrt-exhaustive
#include <cuda.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#define CK(x) do { CUresult r_ = (x); if (r_ != CUDA_SUCCESS) { const char *s_; cuGetErrorString(r_, &s_); \
  fprintf(stderr, "error %d (%s) at %s\n", (int)r_, s_ ? s_ : "?", #x); exit(1); } } while (0)

// Thread `i` of the launch takes the encoding `base + i` and stores the two results.
static const char *ptx =
  ".version 9.2\n.target sm_120\n.address_size 64\n"
  ".visible .entry k(.param .u64 pbuf, .param .u32 pbase)\n{\n"
  "  .reg .u64 %p, %o; .reg .u32 %base, %i, %c, %t, %n; .reg .f32 %a, %r;\n"
  "  ld.param.u64 %p, [pbuf]; ld.param.u32 %base, [pbase];\n"
  "  mov.u32 %c, %ctaid.x; mov.u32 %n, %ntid.x; mov.u32 %t, %tid.x;\n"
  "  mad.lo.u32 %i, %c, %n, %t;\n"
  "  cvt.u64.u32 %o, %i; shl.b64 %o, %o, 3; add.u64 %p, %p, %o;\n"
  "  add.u32 %i, %i, %base; mov.b32 %a, %i;\n"
  "  sqrt.approx.f32 %r, %a; st.global.f32 [%p], %r;\n"
  "  sqrt.approx.ftz.f32 %r, %a; st.global.f32 [%p+4], %r;\n"
  "  ret;\n}\n";

typedef unsigned __int128 u128;

static float f_of(uint32_t w) { float f; memcpy(&f, &w, 4); return f; }
static uint32_t w_of(float f) { uint32_t w; memcpy(&w, &f, 4); return w; }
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

// The sign of A * 2^a - B * 2^b, for A, B > 0 below 2^100.
static int cmp_scaled(u128 A, int a, u128 B, int b) {
  int la = bitlen(A) + a, lb = bitlen(B) + b;
  if (la != lb) return la < lb ? -1 : 1;
  if (a >= b) A <<= (a - b); else B <<= (b - a);
  return A < B ? -1 : (A > B ? 1 : 0);
}

static uint64_t exact_tests = 0;

// The relative error of the positive finite `r` against the root of the positive finite `a`,
// in double precision.
static double rel_of(uint32_t a, uint32_t r) {
  double s = sqrt((double)f_of(a));
  return fabs((double)f_of(r) - s) / s;
}

// `r` is within the relative error 2^-23 of the square root of the positive finite `a`.
static int within(uint32_t a, uint32_t r) {
  if (is_nan(r) || is_inf(r) || is_zero(r) || (r >> 31)) return 0;
  double rel = rel_of(a, r);
  if (rel < 0x1p-23 - 0x1p-43) return 1;
  if (rel > 0x1p-23 + 0x1p-43) return 0;
  exact_tests++;
  uint64_t mx, mr; int ex, er;
  split(a, &mx, &ex); split(r, &mr, &er);
  u128 r2 = (u128)mr * mr;                                        // r^2 = r2 * 2^(2 er)
  u128 hi = (u128)((1u << 23) + 1) * ((1u << 23) + 1) * mx;       // (2^23 + 1)^2 * x
  u128 lo = (u128)((1u << 23) - 1) * ((1u << 23) - 1) * mx;       // (2^23 - 1)^2 * x
  return cmp_scaled(r2, 2 * er + 46, hi, ex) <= 0 && cmp_scaled(lo, ex, r2, 2 * er + 46) <= 0;
}

static int allowed(uint32_t a, uint32_t r, int ftz) {
  if (ftz && is_sub(a)) a &= 0x80000000u;
  if (is_nan(a)) return is_nan(r);
  if (is_inf(a)) return (a >> 31) ? is_nan(r) : r == 0x7f800000u;
  if (is_zero(a)) return r == a;
  if (a >> 31) return is_nan(r);
  return within(a, r);
}

// Assemble the module with `ptxas -O0` and read the image.
static void *assemble(void) {
  const char *cuda = getenv("CUDA_HOME") ? getenv("CUDA_HOME") : "/usr/local/cuda";
  char dir[] = "/tmp/sqrt-exhaustive-XXXXXX", src[64], img[64], cmd[512];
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
  uint32_t *buf = malloc(chunk * 8);
  CK(cuInit(0)); CK(cuDeviceGet(&dev, 0)); CK(cuCtxCreate(&ctx, NULL, 0, dev));
  CK(cuModuleLoadData(&mod, image)); CK(cuModuleGetFunction(&fn, mod, "k"));
  CK(cuMemAlloc(&d, chunk * 8));
  // [form][0: equal to the rounded root, 1: one below, 2: one above, 3: a special operand
  //        (NaN, infinity, zero, negative, and with .ftz a subnormal one), 4: another
  //        allowed result, 5: not allowed]
  uint64_t count[2][6]; memset(count, 0, sizeof count);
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
        uint32_t ref = w_of(sqrtf(f_of(af)));
        int ok = allowed(a, r, ftz), cls;
        if (!ok) cls = 5;
        else if (special) cls = 3;
        else if (r == ref) cls = 0;
        else if (r + 1 == ref) cls = 1;
        else if (r == ref + 1) cls = 2;
        else cls = 4;
        count[ftz][cls]++;
        if (is_nan(r) && r != 0x7fffffffu) othernan[ftz]++;
        if (!special && !is_nan(r) && !is_inf(r)) {
          double rel = rel_of(af, r);
          if (rel > worst[ftz]) { worst[ftz] = rel; worst_a[ftz] = a; worst_r[ftz] = r; }
        }
        if ((cls == 5 || cls == 4) && shown < 40) {
          printf("%s  a=%08x  %s  result=%08x  rounded=%08x\n", cls == 5 ? "NOT ALLOWED" : "other",
                 a, ftz ? "sqrt.approx.ftz.f32" : "sqrt.approx.f32    ", r, ref);
          shown++;
        }
      }
    }
  }
  for (int ftz = 0; ftz < 2; ftz++)
    printf("%s: equal to the rounded root %llu, one below %llu, one above %llu, special operand "
           "%llu, other allowed %llu, NOT ALLOWED %llu; largest relative error %.6f * 2^-23 "
           "(a=%08x, result=%08x)\n", ftz ? "sqrt.approx.ftz.f32" : "sqrt.approx.f32",
           (unsigned long long)count[ftz][0], (unsigned long long)count[ftz][1],
           (unsigned long long)count[ftz][2], (unsigned long long)count[ftz][3],
           (unsigned long long)count[ftz][4], (unsigned long long)count[ftz][5],
           worst[ftz] * 8388608.0, worst_a[ftz], worst_r[ftz]);
  printf("NaN results other than 0x7fffffff: %llu without .ftz, %llu with it\n",
         (unsigned long long)othernan[0], (unsigned long long)othernan[1]);
  printf("results decided in integers, near the bound: %llu\n", (unsigned long long)exact_tests);
  cuMemFree(d); cuModuleUnload(mod); cuCtxDestroy(ctx);
  return (count[0][5] || count[1][5]) ? 1 : 0;
}
