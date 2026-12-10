// sin-exhaustive: `sin.approx.f32` and `sin.approx.ftz.f32` on the local GPU for every one of
// the 2^32 single-precision encodings, each result tested on the host against what the
// section allows (`Sin.allowed` in `PTXLean/Instructions/Sin.lean` reads the same text, with
// the bounds replaced by rationals slightly above them and the exact value by an enclosure;
// this program tests the bounds of the text itself, which allow less, with a reference of its
// own for sin x):
//
//   the table of the section for the special operands (-Inf and +Inf give a NaN, a zero gives
//   itself, a NaN gives a NaN); for a number x with |x| <= 2π a result y with
//   |y - sin x| <= 2^-20.5, for 2π < |x| <= 100π one with |y - sin x| <= 2^-14.7 (no infinity
//   and no NaN; a zero of either sign where 0 is within the bound); beyond 100π any result,
//   but with `.ftz` none that is subnormal.
//   With `.ftz` a subnormal operand is a zero of its sign, no result is subnormal, and a zero
//   of a sign is allowed where a subnormal number of that sign is within the bound.
//
// **The reference for sin x.** The host's `sin` in double precision (glibc: its argument
// reduction is exact, and its result within an ulp of a double, below 2^-52 absolute), of x
// converted exactly. A result is decided in double precision where its distance from sin x
// is more than 2^-40 from the bound; otherwise again with `sinq` of libquadmath in 128-bit
// floating point (113 bits) against the bound computed there (`exp2q`); were that within
// 2^-100 of the bound too, the case is counted as undecided and taken as allowed. The two
// ends of the ranges, 2π and 100π, are compared in double precision: the numbers of single
// precision next to them are at least 1.7·10^-7 and 5.8·10^-6 away from them, far more than
// the error of the double (below 10^-13).
//
// The module is assembled by `ptxas -O0 -arch=sm_120` (the toolchain the model is of, as for
// the probes and the fuzzer), and the driver loads the assembled image; it is not handed the
// text, which it would compile with its own settings.
//
// Prints for each form how many results are allowed and how many not, the first ones that are
// not, the largest error |y - sin x| in each range (as a power of two, with its operand), how
// many results were subnormal numbers, -0, or numbers of the other sign than sin x, how many
// decisions needed `sinq` and how many were left open; and beyond 100π, as an observation, how
// many results were NaN, infinite, or outside [-1, 1], and the largest |y|. It also counts the
// NaN results that are not `0x7fffffff`. Exit status 0 if every result is allowed.
//
// Observed on an RTX 5090 (target sm_120, PTX ISA 9.2, CUDA 13.2, `ptxas -O0`), 2026-12-09:
// every result is allowed, in both forms.
// Of `sin.approx.f32`: the largest error on |x| <= 2π is 2^-20.552 (a = 0x40527e14, the result
// 0xbe1657c8), against the bound 2^-20.5; on 2π < |x| <= 100π 2^-14.740 (a = 0x439b846e, the
// result 0xbc8a6b53), against 2^-14.7. No result in the ranges is subnormal, and 100 are
// numbers of the other sign than sin x; of the operands in [-100π, 100π], the zeros and the
// subnormal ones included, 877,203,531 give -0. No decision needed `sinq`. Beyond 100π
// (2,009,454,394 operands of each form) no result is a NaN, infinite or subnormal (with `.ftz`
// a subnormal one would not be allowed), none is outside [-1, 1]. Every NaN result is
// `0x7fffffff`. Of `sin.approx.ftz.f32` the same, the count of -0 too. Rerun after review
// round 1 (the rule of `.ftz` beyond 100π, the count of -0 over every operand of the range),
// in 21 s of the GPU and 385 s of the host's cores; the first run found the same.
//
//   gcc -O2 -fopenmp -o sin-exhaustive sin-exhaustive.c -I$CUDA_HOME/include -lcuda -lquadmath -lm
//   scripts/gpu.sh ./sin-exhaustive
#include <cuda.h>
#include <math.h>
#include <omp.h>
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
  "  sin.approx.f32 %r, %a; st.global.f32 [%p], %r;\n"
  "  sin.approx.ftz.f32 %r, %a; st.global.f32 [%p+4], %r;\n"
  "  ret;\n}\n";

static float f_of(uint32_t w) { float f; memcpy(&f, &w, 4); return f; }
static int is_nan(uint32_t w) { return (w & 0x7fffffffu) > 0x7f800000u; }
static int is_inf(uint32_t w) { return (w & 0x7fffffffu) == 0x7f800000u; }
static int is_zero(uint32_t w) { return (w & 0x7fffffffu) == 0; }
static int is_sub(uint32_t w) { return (w & 0x7f800000u) == 0 && !is_zero(w); }

static const double TWO_PI = 6.283185307179586, HUNDRED_PI = 314.1592653589793;
static const double MINSUB = 0x1p-149, MAXSUB = 0x1p-126 - 0x1p-149;

// What a thread of the host counts; merged after each chunk.
typedef struct {
  uint64_t allowed[2], not_allowed[2], special[2], beyond[2];
  uint64_t subnormal[2], negzero[2], other_sign[2], nan_other[2];
  uint64_t quad[2], undecided[2];
  uint64_t b_nan[2], b_inf[2], b_out[2], b_sub[2];
  double worst[2][2]; uint32_t worst_a[2][2], worst_r[2][2];   // [form][near, far]
  double b_max[2]; uint32_t b_max_a[2];
  uint32_t bad_a[2][8], bad_r[2][8]; int bad_n[2];
} Tally;

static void merge(Tally *t, const Tally *u) {
  for (int f = 0; f < 2; f++) {
    t->allowed[f] += u->allowed[f]; t->not_allowed[f] += u->not_allowed[f];
    t->special[f] += u->special[f]; t->beyond[f] += u->beyond[f];
    t->subnormal[f] += u->subnormal[f]; t->negzero[f] += u->negzero[f];
    t->other_sign[f] += u->other_sign[f]; t->nan_other[f] += u->nan_other[f];
    t->quad[f] += u->quad[f]; t->undecided[f] += u->undecided[f];
    t->b_nan[f] += u->b_nan[f]; t->b_inf[f] += u->b_inf[f]; t->b_out[f] += u->b_out[f];
    t->b_sub[f] += u->b_sub[f];
    for (int g = 0; g < 2; g++)
      if (u->worst[f][g] > t->worst[f][g]) {
        t->worst[f][g] = u->worst[f][g]; t->worst_a[f][g] = u->worst_a[f][g]; t->worst_r[f][g] = u->worst_r[f][g];
      }
    if (u->b_max[f] > t->b_max[f]) { t->b_max[f] = u->b_max[f]; t->b_max_a[f] = u->b_max_a[f]; }
    for (int k = 0; k < u->bad_n[f] && t->bad_n[f] < 8; k++) {
      t->bad_a[f][t->bad_n[f]] = u->bad_a[f][k]; t->bad_r[f][t->bad_n[f]] = u->bad_r[f][k]; t->bad_n[f]++;
    }
  }
}

// The subnormal number of the sign `neg` nearest to s: a multiple of the smallest one.
static double nearest_sub(double s, int neg) {
  double v = neg ? -s : s;                        // as if the sign were +
  if (v < MINSUB) v = MINSUB; else if (v > MAXSUB) v = MAXSUB;
  v = ldexp(nearbyint(ldexp(v, 149)), -149);
  return neg ? -v : v;
}

// `d` is within the bound of the range (`far`: 2^-14.7, else 2^-20.5). `x` and the value `v`
// the distance is measured from are passed for a decision in 128-bit floating point.
static int within(double d, int far, float x, double v, int f, Tally *t) {
  double e = far ? 0x1p-15 * 1.2311444133449163 : 0x1p-21 * M_SQRT2;   // 2^-14.7, 2^-20.5
  if (fabs(d - e) > 0x1p-40) return d <= e;
  t->quad[f]++;
  __float128 sq = sinq((__float128)x), eq = exp2q(far ? -14.7Q : -20.5Q);
  __float128 dq = (__float128)v - sq; if (dq < 0) dq = -dq;
  __float128 gap = dq - eq; if (gap < 0) gap = -gap;
  if (gap <= (__float128)0x1p-100) { t->undecided[f]++; return 1; }
  return dq <= eq;
}

static void check(uint32_t a, uint32_t r, int f, Tally *t) {
  if (is_nan(r) && r != 0x7fffffffu) t->nan_other[f]++;
  // -0 among the results of every operand in [-100π, 100π], the zeros and the subnormal ones
  // (which `.ftz` flushes) included.
  if (r == 0x80000000u && !is_nan(a) && !is_inf(a) && fabs((double)f_of(a)) <= HUNDRED_PI) t->negzero[f]++;
  uint32_t af = (f && is_sub(a)) ? (a & 0x80000000u) : a;
  int ok;
  if (is_nan(af) || is_inf(af)) { ok = is_nan(r); t->special[f]++; }
  else if (is_zero(af)) { ok = r == af; t->special[f]++; }
  else {
    float x = f_of(af);
    double ax = fabs((double)x), s = sin((double)x);
    if (ax > HUNDRED_PI) {
      ok = !(f && is_sub(r)); t->beyond[f]++;        // any result, but with `.ftz` none subnormal
      if (is_nan(r)) t->b_nan[f]++;
      else if (is_inf(r)) t->b_inf[f]++;
      else {
        double y = fabs((double)f_of(r));
        if (y > 1) t->b_out[f]++;
        if (is_sub(r)) t->b_sub[f]++;
        if (y > t->b_max[f]) { t->b_max[f] = y; t->b_max_a[f] = a; }
      }
    } else {
      int far = ax > TWO_PI;
      if (is_nan(r) || is_inf(r) || (f && is_sub(r))) ok = 0;
      else {
        double y = (double)f_of(r), d = fabs(y - s);
        if (is_sub(r)) t->subnormal[f]++;
        if (!is_zero(r) && ((r >> 31) != (s < 0))) t->other_sign[f]++;
        ok = within(d, far, x, y, f, t);
        if (!ok && f && is_zero(r)) {                // a subnormal number of its sign, flushed
          double v = nearest_sub(s, r >> 31);
          ok = within(fabs(v - s), far, x, v, f, t);
        }
        if (ok && d > t->worst[f][far]) { t->worst[f][far] = d; t->worst_a[f][far] = a; t->worst_r[f][far] = r; }
      }
    }
  }
  if (ok) t->allowed[f]++;
  else {
    t->not_allowed[f]++;
    if (t->bad_n[f] < 8) { t->bad_a[f][t->bad_n[f]] = a; t->bad_r[f][t->bad_n[f]] = r; t->bad_n[f]++; }
  }
}

// Assemble the module with `ptxas -O0` and read the image.
static void *assemble(void) {
  const char *cuda = getenv("CUDA_HOME") ? getenv("CUDA_HOME") : "/usr/local/cuda";
  char dir[] = "/tmp/sin-exhaustive-XXXXXX", src[64], img[64], cmd[512];
  if (!mkdtemp(dir)) { perror("mkdtemp"); exit(1); }
  snprintf(src, sizeof src, "%s/k.ptx", dir); snprintf(img, sizeof img, "%s/k.cubin", dir);
  FILE *fl = fopen(src, "w"); fputs(ptx, fl); fclose(fl);
  snprintf(cmd, sizeof cmd, "%s/bin/ptxas -O0 -arch=sm_120 -o %s %s", cuda, img, src);
  if (system(cmd) != 0) { fprintf(stderr, "ptxas failed\n"); exit(1); }
  fl = fopen(img, "rb"); fseek(fl, 0, SEEK_END); long n = ftell(fl); fseek(fl, 0, SEEK_SET);
  void *data = malloc(n); if (fread(data, 1, n, fl) != (size_t)n) exit(1); fclose(fl);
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
  Tally all; memset(&all, 0, sizeof all);
  for (uint64_t base = 0; base < ((uint64_t)1 << 32); base += chunk) {
    uint32_t b = (uint32_t)base; void *args[2] = {&d, &b};
    CK(cuLaunchKernel(fn, 1 << 14, 1, 1, 1 << 10, 1, 1, 0, 0, args, 0));
    CK(cuCtxSynchronize()); CK(cuMemcpyDtoH(buf, d, chunk * 8));
    #pragma omp parallel
    {
      Tally t; memset(&t, 0, sizeof t);
      #pragma omp for schedule(static)
      for (size_t i = 0; i < chunk; i++)
        for (int f = 0; f < 2; f++) check(b + (uint32_t)i, buf[2 * i + f], f, &t);
      #pragma omp critical
      merge(&all, &t);
    }
  }
  for (int f = 0; f < 2; f++) {
    const char *form = f ? "sin.approx.ftz.f32" : "sin.approx.f32";
    printf("%s: %llu allowed, %llu NOT ALLOWED; operands: %llu special, %llu beyond 100pi\n", form,
           (unsigned long long)all.allowed[f], (unsigned long long)all.not_allowed[f],
           (unsigned long long)all.special[f], (unsigned long long)all.beyond[f]);
    for (int k = 0; k < all.bad_n[f]; k++)
      printf("  NOT ALLOWED  a=%08x (%.9g)  result=%08x (%.9g)  sin a=%.17g\n", all.bad_a[f][k],
             f_of(all.bad_a[f][k]), all.bad_r[f][k], f_of(all.bad_r[f][k]), sin((double)f_of(all.bad_a[f][k])));
    for (int g = 0; g < 2; g++)
      printf("  largest error on %s: 2^%.4f = %.6g (a=%08x, result=%08x)\n",
             g ? "2pi < |x| <= 100pi (bound 2^-14.7)" : "|x| <= 2pi (bound 2^-20.5)",
             log2(all.worst[f][g]), all.worst[f][g], all.worst_a[f][g], all.worst_r[f][g]);
    printf("  results in the ranges: %llu subnormal, %llu numbers of the other sign than sin x; "
           "%llu -0 of the operands in [-100pi, 100pi], zeros and subnormal ones included\n",
           (unsigned long long)all.subnormal[f], (unsigned long long)all.other_sign[f],
           (unsigned long long)all.negzero[f]);
    printf("  decided with sinq: %llu; undecided even there: %llu\n",
           (unsigned long long)all.quad[f], (unsigned long long)all.undecided[f]);
    printf("  beyond 100pi: %llu NaN, %llu infinite, %llu subnormal, %llu outside [-1, 1]; largest |y| %.9g (a=%08x)\n",
           (unsigned long long)all.b_nan[f], (unsigned long long)all.b_inf[f], (unsigned long long)all.b_sub[f],
           (unsigned long long)all.b_out[f],
           all.b_max[f], all.b_max_a[f]);
    printf("  NaN results other than 0x7fffffff: %llu\n", (unsigned long long)all.nan_other[f]);
  }
  cuMemFree(d); cuModuleUnload(mod); cuCtxDestroy(ctx);
  return (all.not_allowed[0] || all.not_allowed[1]) ? 1 : 0;
}
