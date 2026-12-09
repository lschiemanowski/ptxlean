// rcp-exhaustive: `rcp.approx.f32` and `rcp.approx.ftz.f32` on the local GPU for every one
// of the 2^32 single-precision encodings, each result tested on the host against the set of
// results the model allows (`Rcp.allowed` in `PTXLean/Instructions/Rcp.lean`):
//
//   a NaN for a NaN; a zero of the same sign for an infinity; an infinity of the same sign
//   for a zero; otherwise a result within one unit in the last place of the exact `1/a`,
//   where the unit is the larger of the one at `1/a` and the one at the result, an infinity
//   counts as 2^128, and a zero or an infinity has the sign of `a`. With `.ftz` a subnormal
//   operand is a zero, and the result is a zero if `|1/a| <= 2^-126` allows a subnormal one,
//   and is not subnormal.
//
// The test is exact: with `x = |a|` and `y = |r|`, `|y - 1/x| <= u` is `|x*y - 1| <= u*x`,
// and `x*y` and `u*x` are doubles without rounding (two significands of 24 bits; exponents
// far inside the range of a double).
//
// The module is assembled by `ptxas -O0 -arch=sm_120` (the toolchain the model is of, as for
// the probes and the fuzzer), and the driver loads the assembled image; it is not handed the
// text, which it would compile with its own settings.
//
// Prints how many results are allowed, how they lie relative to the correctly rounded
// `1/a` (the host's division, round to nearest), the largest error seen where the result is
// a number (not a zero, which `.ftz` gives for a flushed result, nor an infinity), in units
// in the last place at `1/a` (computed in double precision: `|x*y - 1| / (u*x)`, both exact,
// one rounding in the quotient), the NaN results that are not `0x7fffffff`, and the first
// results that are not allowed. Exit status 0 if every result is allowed. It takes a few
// minutes.
//
// Observed on an RTX 5090 (target sm_120, PTX ISA 9.2, CUDA 13.2), 2026-11-29, with the text
// handed to the driver: every result is allowed, with the counts below.
//
// Observed again with the image of `ptxas -O0`, 2026-12-08: every result is allowed. Of the
// 2^32 results of `rcp.approx.f32`, 3,711,541,618 are the correctly rounded `1/a`,
// 283,324,232 the number below it in value and 283,324,232 the number above it, and
// 16,777,214 are NaNs for NaNs; of `rcp.approx.ftz.f32`, 3,719,494,994, 279,347,544,
// 279,347,544 and 16,777,214. (A first version counted below and above by the encoding,
// which is in the other order for negative numbers, and printed 192,272,544 and 374,375,920,
// with `.ftz` 188,860,392 and 369,834,696; the sums are the same. Review round 1.) Every NaN
// result is `0x7fffffff`. The largest
// error where the result is a number is 0.984809 units in the last place at `1/a` for
// `rcp.approx.f32` (a = 0x7e81dfff, whose reciprocal is subnormal: 0x007e26ee), and 0.974873
// for `rcp.approx.ftz.f32` (a = 0x0081cfff, result 0x7e7c6cf6).
//
//   gcc -O2 -o rcp-exhaustive rcp-exhaustive.c -I$CUDA_HOME/include -lcuda -lm
//   scripts/gpu.sh ./rcp-exhaustive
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
  "  rcp.approx.f32 %r, %a; st.global.f32 [%p], %r;\n"
  "  rcp.approx.ftz.f32 %r, %a; st.global.f32 [%p+4], %r;\n"
  "  ret;\n}\n";

static float f_of(uint32_t w) { float f; memcpy(&f, &w, 4); return f; }
static uint32_t w_of(float f) { uint32_t w; memcpy(&w, &f, 4); return w; }
static int is_nan(uint32_t w) { return (w & 0x7fffffffu) > 0x7f800000u; }
static int is_inf(uint32_t w) { return (w & 0x7fffffffu) == 0x7f800000u; }
static int is_zero(uint32_t w) { return (w & 0x7fffffffu) == 0; }
static int is_sub(uint32_t w) { return (w & 0x7f800000u) == 0 && !is_zero(w); }

// The unit in the last place at a positive number, with no upper bound on the exponent.
static double ulp_at(double v) {
  int e; frexp(v, &e); e -= 1;               // 2^e <= v < 2^(e+1)
  if (e < -126) e = -126;
  return ldexp(1.0, e - 23);
}

// `r` is within one unit in the last place of `1/a`, for `a` finite and not zero. With
// `x = |a|` and `y` the size of `r`, negative if `r` has the other sign, the distance of
// `r` from `1/a` is `|y - 1/x|`. An infinity is allowed if `1/x` is at most one unit below
// 2^128, or above it.
static int within(uint32_t a, uint32_t r) {
  if (is_nan(r)) return 0;
  int same = ((a ^ r) >> 31) == 0;
  if ((is_zero(r) || is_inf(r)) && !same) return 0;
  double x = fabs((double)f_of(a));
  double y = is_inf(r) ? ldexp(1.0, 128) : fabs((double)f_of(r));
  if (!same) y = -y;
  int e; double m = frexp(x, &e);            // x = m * 2^e, 0.5 <= m < 1
  int eq = (m == 0.5) ? (1 - e) : (-e);      // 2^eq <= 1/x < 2^(eq+1)
  if (eq < -126) eq = -126;
  double uq = ldexp(1.0, eq - 23);
  double uy = is_zero(r) ? ldexp(1.0, -149) : ulp_at(fabs(y));
  double u = uq > uy ? uq : uy;
  if (is_inf(r)) return x * y - 1.0 <= u * x;   // 2^128 - 1/x <= u
  return fabs(x * y - 1.0) <= u * x;
}

static int allowed(uint32_t a, uint32_t r, int ftz) {
  if (ftz && is_sub(a)) a &= 0x80000000u;
  if (is_nan(a)) return is_nan(r);
  if (is_inf(a)) return r == (a & 0x80000000u);
  if (is_zero(a)) return r == ((a & 0x80000000u) | 0x7f800000u);
  if (!ftz) return within(a, r);
  if (is_sub(r)) return 0;
  if (is_zero(r)) return ((a ^ r) >> 31) == 0 && fabs((double)f_of(a)) >= ldexp(1.0, 126);
  return within(a, r);
}

// The place of an encoding that is not a NaN in the order of the values: the encodings of
// negative numbers count down from -0 (review round 1: the encodings themselves are in the
// other order for negative numbers, so "below" and "above" were exchanged there).
static int64_t ord_of(uint32_t w) {
  return (w >> 31) ? -(int64_t)(w & 0x7fffffffu) : (int64_t)w;
}

// The error of a result that is a number, in units in the last place at `1/a`, for `a`
// finite and not zero.
static double err_of(uint32_t a, uint32_t r) {
  double x = fabs((double)f_of(a)), y = fabs((double)f_of(r));
  int e; double m = frexp(x, &e);
  int eq = (m == 0.5) ? (1 - e) : (-e);
  if (eq < -126) eq = -126;
  double uq = ldexp(1.0, eq - 23);
  return fabs(x * y - 1.0) / (uq * x);
}

// Assemble the module with `ptxas -O0` and read the image.
static void *assemble(void) {
  const char *cuda = getenv("CUDA_HOME") ? getenv("CUDA_HOME") : "/usr/local/cuda";
  char dir[] = "/tmp/rcp-exhaustive-XXXXXX", src[64], img[64], cmd[512];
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
  // [form][0: equal to the rounded 1/a, 1: the number below it (smaller in value), 2: the
  //        number above it (larger in value), 3: a NaN for a NaN,
  //        4: another allowed result, 5: not allowed]
  uint64_t count[2][6]; memset(count, 0, sizeof count);
  int shown = 0; uint64_t othernan[2] = {0, 0};
  double worst[2] = {0, 0}; uint32_t worst_a[2] = {0, 0}, worst_r[2] = {0, 0};
  for (uint64_t base = 0; base < ((uint64_t)1 << 32); base += chunk) {
    uint32_t b = (uint32_t)base; void *args[2] = {&d, &b};
    CK(cuLaunchKernel(fn, 1 << 14, 1, 1, 1 << 10, 1, 1, 0, 0, args, 0));
    CK(cuCtxSynchronize()); CK(cuMemcpyDtoH(buf, d, chunk * 8));
    for (size_t i = 0; i < chunk; i++) {
      uint32_t a = b + (uint32_t)i;
      for (int ftz = 0; ftz < 2; ftz++) {
        uint32_t r = buf[2 * i + ftz];
        uint32_t af = (ftz && is_sub(a)) ? (a & 0x80000000u) : a;
        uint32_t ref = w_of(1.0f / f_of(af));
        if (ftz && is_sub(ref)) ref &= 0x80000000u;
        int ok = allowed(a, r, ftz), cls;
        if (!ok) cls = 5;
        else if (is_nan(a)) cls = 3;
        else if (r == ref) cls = 0;
        else if (ord_of(r) + 1 == ord_of(ref)) cls = 1;
        else if (ord_of(r) == ord_of(ref) + 1) cls = 2;
        else cls = 4;
        count[ftz][cls]++;
        if (is_nan(r) && r != 0x7fffffffu) othernan[ftz]++;
        if (ok && !is_nan(af) && !is_inf(af) && !is_zero(af) && !is_zero(r) && !is_inf(r) && !is_nan(r)) {
          double e = err_of(af, r);
          if (e > worst[ftz]) { worst[ftz] = e; worst_a[ftz] = a; worst_r[ftz] = r; }
        }
        if ((cls == 5 || cls == 4) && shown < 40) {
          printf("%s  a=%08x  %s  result=%08x  rounded=%08x\n", cls == 5 ? "NOT ALLOWED" : "other",
                 a, ftz ? "rcp.approx.ftz.f32" : "rcp.approx.f32    ", r, ref);
          shown++;
        }
      }
    }
  }
  for (int ftz = 0; ftz < 2; ftz++)
    printf("%s: equal to the rounded 1/a %llu, one below %llu, one above %llu, NaN for NaN %llu, "
           "other allowed %llu, NOT ALLOWED %llu\n", ftz ? "rcp.approx.ftz.f32" : "rcp.approx.f32",
           (unsigned long long)count[ftz][0], (unsigned long long)count[ftz][1],
           (unsigned long long)count[ftz][2], (unsigned long long)count[ftz][3],
           (unsigned long long)count[ftz][4], (unsigned long long)count[ftz][5]);
  for (int ftz = 0; ftz < 2; ftz++)
    printf("%s: largest error where the result is a number %.6f units in the last place at 1/a "
           "(a=%08x, result=%08x)\n", ftz ? "rcp.approx.ftz.f32" : "rcp.approx.f32", worst[ftz],
           worst_a[ftz], worst_r[ftz]);
  printf("NaN results other than 0x7fffffff: %llu without .ftz, %llu with it\n",
         (unsigned long long)othernan[0], (unsigned long long)othernan[1]);
  cuMemFree(d); cuModuleUnload(mod); cuCtxDestroy(ctx);
  return (count[0][5] || count[1][5]) ? 1 : 0;
}
