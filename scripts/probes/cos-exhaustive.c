// cos-exhaustive: `cos.approx.f32` and `cos.approx.ftz.f32` on the local GPU for every one of
// the 2^32 single-precision encodings, each result tested on the host against what the
// section allows (`Cos.allowed` in `PTXLean/Instructions/Cos.lean` reads the same text, with
// the bounds replaced by rationals slightly above them and the exact value by an enclosure;
// this program tests the bounds of the text itself, which allow less, with a reference of its
// own for cos x):
//
//   the table of the section for the special operands (-Inf and +Inf give a NaN, -0.0 and
//   +0.0 give +1.0, a NaN gives a NaN); for a number x with |x| <= 2π a result y with
//   |y - cos x| <= 2^-20.4, for 2π < |x| <= 100π one with |y - cos x| <= 2^-14.7 (no infinity
//   and no NaN; a zero of either sign where 0 is within the bound); beyond 100π any result,
//   but with `.ftz` none that is subnormal.
//   With `.ftz` a subnormal operand is a zero of its sign, so the result is +1.0 exactly; no
//   result is subnormal, and a zero of a sign is allowed where a subnormal number of that sign
//   is within the bound.
//
// **The reference for cos x.** The host's `cos` in double precision (glibc: its argument
// reduction is exact, and its result within an ulp of a double, below 2^-52 absolute), of x
// converted exactly. A result is decided in double precision where its distance from cos x
// is more than 2^-40 from the bound; otherwise again with `cosq` of libquadmath in 128-bit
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
// Every operand is counted in exactly one of three classes, and the program checks that they
// add up to 2^32: special (a NaN, an infinity, a zero, and with `.ftz` a subnormal number,
// which is a zero there), in the ranges (a number with |x| <= 100π, the subnormal ones without
// `.ftz` among them), beyond 100π. It prints for each form how many results are allowed and
// how many not, the first ones that are not, the largest error |y - cos x| in each range (as a
// power of two, with its operand), how many decisions needed `cosq` and how many were left
// open; of the results of every operand x that is not a NaN or an infinity and has
// |x| <= 100π (the zeros and the subnormal ones included, whatever `.ftz` makes of them): how
// many are subnormal numbers, -0, +0, above 1, or numbers of the other sign than cos x; and
// beyond 100π, as an observation, how many results were NaN, infinite, subnormal or outside
// [-1, 1], and the largest |y|. It also counts the NaN results that are not `0x7fffffff`.
// Exit status 0 if every result is allowed.
//
// Observed on an RTX 5090 (target sm_120, PTX ISA 9.2, CUDA 13.2, `ptxas -O0`), 2026-12-09:
// every result is allowed, in both forms. Of each form 2^32 operands: 16,777,218 special
// without `.ftz` (33,554,432 with it, the subnormal ones among them), 2,268,735,684 in
// [-100π, 100π] (2,251,958,470 with `.ftz`), 2,009,454,394 beyond 100π. Of `cos.approx.f32`: the
// largest error on |x| <= 2π is 2^-20.4268 (a = 0x409ccdb6, the result 0x3e3f198d), against the
// bound 2^-20.4; on 2π < |x| <= 100π 2^-14.7380 (a = 0x439c53b9, the result 0x3d8634e2), against
// 2^-14.7. Of the results of the operands in [-100π, 100π], the zeros and the subnormal ones
// included: none subnormal, 110 are -0, 110 are +0, none above 1, 92 numbers of the other sign
// than cos x. No decision needed `cosq`. Beyond 100π no result is a NaN, infinite or
// subnormal, none is outside [-1, 1]. Every NaN result is `0x7fffffff`. Of `cos.approx.ftz.f32`
// the same, but for the counts of the operands said above. 38 s in all (GPU and 64 cores of
// the host).
//
//   gcc -O2 -fopenmp -o cos-exhaustive cos-exhaustive.c -I$CUDA_HOME/include -lcuda -lquadmath -lm
//   scripts/gpu.sh ./cos-exhaustive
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
  "  cos.approx.f32 %r, %a; st.global.f32 [%p], %r;\n"
  "  cos.approx.ftz.f32 %r, %a; st.global.f32 [%p+4], %r;\n"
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
  uint64_t allowed[2], not_allowed[2], special[2], in_range[2], beyond[2];
  uint64_t subnormal[2], negzero[2], poszero[2], above_one[2], other_sign[2], nan_other[2];
  uint64_t quad[2], undecided[2];
  uint64_t b_nan[2], b_inf[2], b_out[2], b_sub[2];
  double worst[2][2]; uint32_t worst_a[2][2], worst_r[2][2];   // [form][near, far]
  double b_max[2]; uint32_t b_max_a[2];
  uint32_t bad_a[2][8], bad_r[2][8]; int bad_n[2];
} Tally;

static void merge(Tally *t, const Tally *u) {
  for (int f = 0; f < 2; f++) {
    t->allowed[f] += u->allowed[f]; t->not_allowed[f] += u->not_allowed[f];
    t->special[f] += u->special[f]; t->in_range[f] += u->in_range[f]; t->beyond[f] += u->beyond[f];
    t->subnormal[f] += u->subnormal[f]; t->negzero[f] += u->negzero[f]; t->poszero[f] += u->poszero[f];
    t->above_one[f] += u->above_one[f];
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

// The subnormal number of the sign `neg` nearest to c: a multiple of the smallest one.
static double nearest_sub(double c, int neg) {
  double v = neg ? -c : c;                        // as if the sign were +
  if (v < MINSUB) v = MINSUB; else if (v > MAXSUB) v = MAXSUB;
  v = ldexp(nearbyint(ldexp(v, 149)), -149);
  return neg ? -v : v;
}

// `d` is within the bound of the range (`far`: 2^-14.7, else 2^-20.4). `x` and the value `v`
// the distance is measured from are passed for a decision in 128-bit floating point.
static int within(double d, int far, float x, double v, int f, Tally *t) {
  double e = far ? 0x1p-15 * 1.2311444133449163 : 0x1p-21 * 1.515716566510398;   // 2^-14.7, 2^-20.4
  if (fabs(d - e) > 0x1p-40) return d <= e;
  t->quad[f]++;
  __float128 cq = cosq((__float128)x), eq = exp2q(far ? -14.7Q : -20.4Q);
  __float128 dq = (__float128)v - cq; if (dq < 0) dq = -dq;
  __float128 gap = dq - eq; if (gap < 0) gap = -gap;
  if (gap <= (__float128)0x1p-100) { t->undecided[f]++; return 1; }
  return dq <= eq;
}

static void check(uint32_t a, uint32_t r, int f, Tally *t) {
  if (is_nan(r) && r != 0x7fffffffu) t->nan_other[f]++;
  // The kinds of results of every operand in [-100π, 100π], the zeros and the subnormal ones
  // (which `.ftz` flushes) included; the sign is compared with cos of the operand as it is.
  if (!is_nan(a) && !is_inf(a) && fabs((double)f_of(a)) <= HUNDRED_PI) {
    double c = cos((double)f_of(a));
    if (r == 0x80000000u) t->negzero[f]++;
    if (r == 0x00000000u) t->poszero[f]++;
    if (is_sub(r)) t->subnormal[f]++;
    if (!is_nan(r) && !is_inf(r) && (double)f_of(r) > 1) t->above_one[f]++;
    if (!is_zero(r) && !is_nan(r) && ((r >> 31) != (c < 0))) t->other_sign[f]++;
  }
  uint32_t af = (f && is_sub(a)) ? (a & 0x80000000u) : a;
  int ok;
  if (is_nan(af) || is_inf(af)) { ok = is_nan(r); t->special[f]++; }
  else if (is_zero(af)) { ok = r == 0x3f800000u; t->special[f]++; }
  else {
    float x = f_of(af);
    double ax = fabs((double)x), c = cos((double)x);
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
      t->in_range[f]++;
      if (is_nan(r) || is_inf(r) || (f && is_sub(r))) ok = 0;
      else {
        double y = (double)f_of(r), d = fabs(y - c);
        ok = within(d, far, x, y, f, t);
        if (!ok && f && is_zero(r)) {                // a subnormal number of its sign, flushed
          double v = nearest_sub(c, r >> 31);
          ok = within(fabs(v - c), far, x, v, f, t);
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
  char dir[] = "/tmp/cos-exhaustive-XXXXXX", src[64], img[64], cmd[512];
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
  int bad = 0;
  for (int f = 0; f < 2; f++) {
    const char *form = f ? "cos.approx.ftz.f32" : "cos.approx.f32";
    uint64_t total = all.special[f] + all.in_range[f] + all.beyond[f];
    printf("%s: %llu allowed, %llu NOT ALLOWED; operands: %llu special, %llu in [-100pi, 100pi], "
           "%llu beyond 100pi, %llu in all%s\n", form,
           (unsigned long long)all.allowed[f], (unsigned long long)all.not_allowed[f],
           (unsigned long long)all.special[f], (unsigned long long)all.in_range[f],
           (unsigned long long)all.beyond[f], (unsigned long long)total,
           total == ((uint64_t)1 << 32) ? "" : "  <-- NOT 2^32");
    if (total != ((uint64_t)1 << 32) || all.allowed[f] + all.not_allowed[f] != ((uint64_t)1 << 32)) bad = 1;
    for (int k = 0; k < all.bad_n[f]; k++)
      printf("  NOT ALLOWED  a=%08x (%.9g)  result=%08x (%.9g)  cos a=%.17g\n", all.bad_a[f][k],
             f_of(all.bad_a[f][k]), all.bad_r[f][k], f_of(all.bad_r[f][k]), cos((double)f_of(all.bad_a[f][k])));
    for (int g = 0; g < 2; g++)
      printf("  largest error on %s: 2^%.4f = %.6g (a=%08x, result=%08x)\n",
             g ? "2pi < |x| <= 100pi (bound 2^-14.7)" : "|x| <= 2pi (bound 2^-20.4)",
             log2(all.worst[f][g]), all.worst[f][g], all.worst_a[f][g], all.worst_r[f][g]);
    printf("  results of the operands in [-100pi, 100pi], zeros and subnormal ones included: "
           "%llu subnormal, %llu -0, %llu +0, %llu above 1, %llu numbers of the other sign than cos x\n",
           (unsigned long long)all.subnormal[f], (unsigned long long)all.negzero[f],
           (unsigned long long)all.poszero[f], (unsigned long long)all.above_one[f],
           (unsigned long long)all.other_sign[f]);
    printf("  decided with cosq: %llu; undecided even there: %llu\n",
           (unsigned long long)all.quad[f], (unsigned long long)all.undecided[f]);
    printf("  beyond 100pi: %llu NaN, %llu infinite, %llu subnormal, %llu outside [-1, 1]; largest |y| %.9g (a=%08x)\n",
           (unsigned long long)all.b_nan[f], (unsigned long long)all.b_inf[f], (unsigned long long)all.b_sub[f],
           (unsigned long long)all.b_out[f],
           all.b_max[f], all.b_max_a[f]);
    printf("  NaN results other than 0x7fffffff: %llu\n", (unsigned long long)all.nan_other[f]);
  }
  cuMemFree(d); cuModuleUnload(mod); cuCtxDestroy(ctx);
  return (bad || all.not_allowed[0] || all.not_allowed[1]) ? 1 : 0;
}
