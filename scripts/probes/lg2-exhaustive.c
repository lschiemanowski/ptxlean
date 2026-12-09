// lg2-exhaustive: `lg2.approx.f32` and `lg2.approx.ftz.f32` on the local GPU for every one of
// the 2^32 single-precision encodings, each result tested on the host against the set of
// results the section allows, read as `Lg2.allowed` in `PTXLean/Instructions/Lg2.lean` reads
// it, but with a reference of its own for log2 x instead of the model's enclosure:
//
//   the table of the section for the special operands (-Inf and a negative number give a
//   NaN, a zero gives -Inf, +Inf gives +Inf, a NaN a NaN); a negative subnormal number
//   without `.ftz` is a negative number, and gives a NaN; with `.ftz` the operand is flushed
//   first and the table applied to the zero: a subnormal operand of either sign gives -Inf.
//   The negative subnormal operands are counted as a class of their own. For a positive number x, with
//   y = log2 x and B = 2^-22 if 0.5 < x < 2 (the absolute bound) and B = 2^-22 * |y|
//   otherwise (the relative bound): a number r with |r - y| <= B, and a zero of either sign
//   where |y| <= B. With `.ftz` a subnormal operand is a zero of its sign, no result is
//   subnormal, and a zero of a sign is allowed where a subnormal number of that sign or
//   zero is (where a multiple of 2^-149 of that sign below 2^-126 in magnitude lies within
//   B of y).
//
// **The reference for log2 x.** The host's `log2` in double precision (glibc, within an ulp
// of a double, 2^-52 relative); every comparison with the bound whose margin is below
// 2^-44 * max(1, |y|) is made again with `log2q` of libquadmath in 128-bit floating point
// (113 bits); were that margin below 2^-100 * max(1, |y|) too, the case is counted as
// undecided and taken as allowed (none was). A power of two gives an exact integer in
// either. The difference r - y is computed in the precision of the reference; r is exact
// in both.
//
// The module is assembled by `ptxas -O0 -arch=sm_120` (the toolchain the model is of, as for
// the probes and the fuzzer), and the driver loads the assembled image; it is not handed the
// text, which it would compile with its own settings.
//
// Prints, for each form, how many results are allowed by the class of the operand, the
// largest error in each range of the operand, in units of the bound of that range (2^-22
// absolute in (0.5, 2), 2^-22 relative outside), with the operand where it is, and the
// results that are zeros, subnormal numbers, NaNs other than 0x7fffffff and infinities;
// how many comparisons needed `log2q`; and the first results that are not allowed. Exit
// status 0 if every result is allowed.
//
// Observed on an RTX 5090 (target sm_120, PTX ISA 9.2, CUDA 13.2, `ptxas -O0`), 2026-12-09, in
// 52 s: every result is allowed. What it printed:
//
//   lg2.approx.f32:
//     in (0.5, 2), absolute bound: 16777215 operands, 16777215 allowed, 0 NOT ALLOWED; zero results 1, subnormal results 0; largest error 0.902732 of the bound (a=3f075fff, result=bf6b4f8a)
//     normal, at most 0.5, relative bound: 1048576001 operands, 1048576001 allowed, 0 NOT ALLOWED; zero results 0, subnormal results 0; largest error 0.961525 of the bound (a=3ef3ffde, result=bf88ddb1)
//     normal, at least 2, relative bound: 1065353216 operands, 1065353216 allowed, 0 NOT ALLOWED; zero results 0, subnormal results 0; largest error 0.637599 of the bound (a=40028060, result=3f8392f3)
//     subnormal (without .ftz), relative bound: 8388607 operands, 8388607 allowed, 0 NOT ALLOWED; zero results 0, subnormal results 0; largest error 0.502897 of the bound (a=001e7e33, result=c30011d0)
//     negative subnormal, as the operand was before `.ftz` (a NaN without it, -Inf with it): 8388607 operands, 8388607 allowed, 0 NOT ALLOWED; zero results 0, subnormal results 0
//     special: a zero, an infinity, a NaN, a negative normal number, and with .ftz a positive subnormal one: 2147483650 operands, 2147483650 allowed, 0 NOT ALLOWED; zero results 0, subnormal results 0
//     NaN results other than 0x7fffffff: 0; infinite results: 3
//   lg2.approx.ftz.f32:
//     in (0.5, 2), absolute bound: 16777215 operands, 16777215 allowed, 0 NOT ALLOWED; zero results 1, subnormal results 0; largest error 0.902732 of the bound (a=3f075fff, result=bf6b4f8a)
//     normal, at most 0.5, relative bound: 1048576001 operands, 1048576001 allowed, 0 NOT ALLOWED; zero results 0, subnormal results 0; largest error 0.961525 of the bound (a=3ef3ffde, result=bf88ddb1)
//     normal, at least 2, relative bound: 1065353216 operands, 1065353216 allowed, 0 NOT ALLOWED; zero results 0, subnormal results 0; largest error 0.637599 of the bound (a=40028060, result=3f8392f3)
//     negative subnormal, as the operand was before `.ftz` (a NaN without it, -Inf with it): 8388607 operands, 8388607 allowed, 0 NOT ALLOWED; zero results 0, subnormal results 0
//     special: a zero, an infinity, a NaN, a negative normal number, and with .ftz a positive subnormal one: 2155872257 operands, 2155872257 allowed, 0 NOT ALLOWED; zero results 0, subnormal results 0
//     NaN results other than 0x7fffffff: 0; infinite results: 16777217
//   comparisons decided with log2q: 0; undecided even there: 0
//
//   gcc -O2 -fopenmp -o lg2-exhaustive lg2-exhaustive.c -I$CUDA_HOME/include -lcuda -lquadmath -lm
//   scripts/gpu.sh ./lg2-exhaustive
#include <cuda.h>
#include <math.h>
#include <quadmath.h>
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
  "  lg2.approx.f32 %r, %a; st.global.f32 [%p], %r;\n"
  "  lg2.approx.ftz.f32 %r, %a; st.global.f32 [%p+4], %r;\n"
  "  ret;\n}\n";

static float f_of(uint32_t w) { float f; memcpy(&f, &w, 4); return f; }
static int is_nan(uint32_t w) { return (w & 0x7fffffffu) > 0x7f800000u; }
static int is_inf(uint32_t w) { return (w & 0x7fffffffu) == 0x7f800000u; }
static int is_zero(uint32_t w) { return (w & 0x7fffffffu) == 0; }
static int is_sub(uint32_t w) { return (w & 0x7f800000u) == 0 && !is_zero(w); }

static uint64_t quad_decisions = 0, undecided = 0;

static const __float128 BOUND = 0x1p-22Q, TINY = 0x1p-126Q, SUB = 0x1p-149Q;

// The margin of a result r (finite, a zero counting as 0) against y: B - |r - y|, which is
// not negative exactly when r is within the bound; with `.ftz` and a zero result, the
// margin of the multiple of 2^-149 of the zero's sign nearest y below 2^-126.
static __float128 margin(__float128 y, int in_range, uint32_t r, int ftz) {
  __float128 b = in_range ? BOUND : BOUND * fabsq(y);
  if (is_zero(r) && ftz) {
    int neg = r >> 31;
    __float128 t = neg ? -y : y;                     // the zero's sign made positive
    __float128 v = t <= 0 ? 0 : (t >= TINY ? TINY - SUB : floorq(t / SUB) * SUB);
    __float128 m = b - fabsq(t - v);
    // the multiple above, where it is nearer
    __float128 v2 = v + SUB;
    if (v2 < TINY) { __float128 m2 = b - fabsq(t - v2); if (m2 > m) m = m2; }
    return m;
  }
  __float128 x = is_zero(r) ? 0 : (__float128)f_of(r);
  return b - fabsq(x - y);
}

// Allowed for a positive number `x` (after `.ftz`) and a result `r`; `ld` is the host's
// log2 x in double precision.
static int allowed_pos(float x, double ld, uint32_t r, int ftz) {
  if (is_nan(r) || is_inf(r)) return 0;
  if (ftz && is_sub(r)) return 0;
  int in_range = x > 0.5f && x < 2.0f;
  __float128 m = margin((__float128)ld, in_range, r, ftz);
  __float128 scale = fabs(ld) > 1 ? (__float128)fabs(ld) : 1;
  if (fabsq(m) >= 0x1p-44Q * scale) return m >= 0;
  #pragma omp atomic
  quad_decisions++;
  __float128 yq = log2q((__float128)x);
  m = margin(yq, in_range, r, ftz);
  if (fabsq(m) >= 0x1p-100Q * scale) return m >= 0;
  #pragma omp atomic
  undecided++;
  return 1;
}

// The classes of an operand (after `.ftz`) the counts are kept by.
enum { C_IN, C_LOW, C_HIGH, C_SUB, C_NEGSUB, C_SPECIAL, NCLASS };
static const char *cname[NCLASS] = {
  "in (0.5, 2), absolute bound", "normal, at most 0.5, relative bound",
  "normal, at least 2, relative bound", "subnormal (without .ftz), relative bound",
  "negative subnormal, as the operand was before `.ftz` (a NaN without it, -Inf with it)",
  "special: a zero, an infinity, a NaN, a negative normal number, and with .ftz a positive subnormal one"};

// Assemble the module with `ptxas -O0` and read the image.
static void *assemble(void) {
  const char *cuda = getenv("CUDA_HOME") ? getenv("CUDA_HOME") : "/usr/local/cuda";
  char dir[] = "/tmp/lg2-exhaustive-XXXXXX", src[64], img[64], cmd[512];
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
  double *ld = malloc(chunk * sizeof(double));
  CK(cuInit(0)); CK(cuDeviceGet(&dev, 0)); CK(cuCtxCreate(&ctx, NULL, 0, dev));
  CK(cuModuleLoadData(&mod, image)); CK(cuModuleGetFunction(&fn, mod, "k"));
  CK(cuMemAlloc(&d, chunk * 8));
  // [form][class]: operands, allowed, not allowed; zero results, subnormal results.
  uint64_t total[2][NCLASS], ok[2][NCLASS], bad[2][NCLASS], zeros[2][NCLASS], subs[2][NCLASS];
  memset(total, 0, sizeof total); memset(ok, 0, sizeof ok); memset(bad, 0, sizeof bad);
  memset(zeros, 0, sizeof zeros); memset(subs, 0, sizeof subs);
  double worst[2][NCLASS]; uint32_t worst_a[2][NCLASS], worst_r[2][NCLASS];
  memset(worst, 0, sizeof worst); memset(worst_a, 0, sizeof worst_a); memset(worst_r, 0, sizeof worst_r);
  uint64_t othernan[2] = {0, 0}, infs[2] = {0, 0};
  int shown = 0;
  for (uint64_t base = 0; base < ((uint64_t)1 << 32); base += chunk) {
    uint32_t b = (uint32_t)base; void *args[2] = {&d, &b};
    CK(cuLaunchKernel(fn, 1 << 14, 1, 1, 1 << 10, 1, 1, 0, 0, args, 0));
    CK(cuCtxSynchronize()); CK(cuMemcpyDtoH(buf, d, chunk * 8));
    // The reference, on all cores: log2 of every positive finite operand (with `.ftz` a
    // subnormal operand is a zero, and needs none).
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < chunk; i++) {
      float x = f_of(b + (uint32_t)i);
      ld[i] = (x > 0 && !isinf(x)) ? log2((double)x) : 0;
    }
    for (int ftz = 0; ftz < 2; ftz++) {
      uint64_t t_[NCLASS] = {0}, o_[NCLASS] = {0}, z_[NCLASS] = {0}, s_[NCLASS] = {0};
      uint64_t on = 0, oi = 0;
      double w_[NCLASS] = {0}; uint32_t wa_[NCLASS] = {0}, wr_[NCLASS] = {0};
      #pragma omp parallel
      {
        uint64_t t[NCLASS] = {0}, o[NCLASS] = {0}, z[NCLASS] = {0}, s[NCLASS] = {0}, n_ = 0, i_ = 0;
        double w[NCLASS] = {0}; uint32_t wa[NCLASS] = {0}, wr[NCLASS] = {0};
        #pragma omp for schedule(static)
        for (size_t i = 0; i < chunk; i++) {
          uint32_t a = b + (uint32_t)i, r = buf[2 * i + ftz];
          int negsub = is_sub(a) && (a >> 31);
          if (ftz && is_sub(a)) a &= 0x80000000u;
          float x = f_of(a);
          int cls, good;
          // A negative subnormal operand: without `.ftz` a negative number (a NaN); with it
          // flushed to -0 first, and then the table (-Inf).
          if (negsub) { cls = C_NEGSUB; good = ftz ? r == 0xff800000u : is_nan(r); }
          else if (is_nan(a) || (a >> 31 && !is_zero(a))) { cls = C_SPECIAL; good = is_nan(r); }
          else if (is_zero(a)) { cls = C_SPECIAL; good = r == 0xff800000u; }
          else if (is_inf(a)) { cls = C_SPECIAL; good = r == 0x7f800000u; }
          else {
            cls = is_sub(a) ? C_SUB : (x > 0.5f && x < 2.0f) ? C_IN : x <= 0.5f ? C_LOW : C_HIGH;
            good = allowed_pos(x, ld[i], r, ftz);
            if (!is_nan(r) && !is_inf(r)) {
              double rv = is_zero(r) ? 0 : (double)f_of(r);
              double err = fabs(rv - ld[i]) / (cls == C_IN ? 0x1p-22 : 0x1p-22 * fabs(ld[i]));
              if (err > w[cls]) { w[cls] = err; wa[cls] = b + (uint32_t)i; wr[cls] = r; }
            }
          }
          t[cls]++; if (good) o[cls]++;
          if (is_zero(r)) z[cls]++;
          if (is_sub(r)) s[cls]++;
          if (is_nan(r) && r != 0x7fffffffu) n_++;
          if (is_inf(r)) i_++;
          if (!good) {
            #pragma omp critical
            if (shown < 40) {
              printf("NOT ALLOWED  a=%08x  %s  result=%08x\n", b + (uint32_t)i,
                     ftz ? "lg2.approx.ftz.f32" : "lg2.approx.f32", r);
              shown++;
            }
          }
        }
        #pragma omp critical
        {
          for (int c = 0; c < NCLASS; c++) {
            t_[c] += t[c]; o_[c] += o[c]; z_[c] += z[c]; s_[c] += s[c];
            if (w[c] > w_[c] || (w[c] == w_[c] && w[c] > 0 && wa[c] < wa_[c])) {
              w_[c] = w[c]; wa_[c] = wa[c]; wr_[c] = wr[c];
            }
          }
          on += n_; oi += i_;
        }
      }
      for (int c = 0; c < NCLASS; c++) {
        total[ftz][c] += t_[c]; ok[ftz][c] += o_[c]; bad[ftz][c] += t_[c] - o_[c];
        zeros[ftz][c] += z_[c]; subs[ftz][c] += s_[c];
        if (w_[c] > worst[ftz][c]) { worst[ftz][c] = w_[c]; worst_a[ftz][c] = wa_[c]; worst_r[ftz][c] = wr_[c]; }
      }
      othernan[ftz] += on; infs[ftz] += oi;
    }
  }
  uint64_t notok = 0;
  for (int ftz = 0; ftz < 2; ftz++) {
    printf("%s:\n", ftz ? "lg2.approx.ftz.f32" : "lg2.approx.f32");
    for (int c = 0; c < NCLASS; c++) {
      if (!total[ftz][c]) continue;
      printf("  %s: %llu operands, %llu allowed, %llu NOT ALLOWED; zero results %llu, subnormal results %llu",
             cname[c], (unsigned long long)total[ftz][c], (unsigned long long)ok[ftz][c],
             (unsigned long long)bad[ftz][c], (unsigned long long)zeros[ftz][c], (unsigned long long)subs[ftz][c]);
      if (c != C_SPECIAL && c != C_NEGSUB)
        printf("; largest error %.6f of the bound (a=%08x, result=%08x)", worst[ftz][c], worst_a[ftz][c], worst_r[ftz][c]);
      printf("\n");
      notok += bad[ftz][c];
    }
    printf("  NaN results other than 0x7fffffff: %llu; infinite results: %llu\n",
           (unsigned long long)othernan[ftz], (unsigned long long)infs[ftz]);
  }
  printf("comparisons decided with log2q: %llu; undecided even there: %llu\n",
         (unsigned long long)quad_decisions, (unsigned long long)undecided);
  cuMemFree(d); cuModuleUnload(mod); cuCtxDestroy(ctx);
  return notok ? 1 : 0;
}
