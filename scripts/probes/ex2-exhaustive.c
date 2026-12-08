// ex2-exhaustive: `ex2.approx.f32` and `ex2.approx.ftz.f32` on the local GPU for every one of
// the 2^32 single-precision encodings, each result tested on the host against the set of
// results the section allows, read as `Ex2.allowed` in `PTXLean/Instructions/Ex2.lean` reads
// it, but with a reference of its own for 2^x instead of the model's enclosure:
//
//   the table of the section for the special operands (-Inf gives +0, a zero gives +1, +Inf
//   gives +Inf, a NaN a NaN); for a number x, a result within two units in the last place of
//   RN(2^x), the correctly rounded result to nearest. The unit is the larger of the one at
//   RN(2^x) and the one at the result; +Inf counts as 2^128; where RN(2^x) is +0 the results
//   within two units are +0 and the two smallest subnormal numbers. With `.ftz` a subnormal
//   operand is a zero of its sign, no result is subnormal, and +0 is allowed where a
//   subnormal number would be.
//
// **The reference for RN(2^x).** For x >= 128, 2^x is beyond the format: +Inf. For
// x <= -150, 2^x is at most half the smallest subnormal number: +0 (at -150 a tie, to the
// even +0). Between, 2^x is computed with the host's `exp2` in double precision (glibc,
// within a few units of 2^-52 relative), and rounded to single precision; where the double
// is within 2^-45 relative of a midpoint between two singles, the rounding is decided again
// with `exp2q` of libquadmath in 128-bit floating point (113 bits, within a few units of
// 2^-112 relative); were that within 2^-100 of a midpoint too, the case is counted and both
// neighbours are taken as RN(2^x) (none was). An integer x gives an exact power of two in
// either. The result of the device is tested exactly: a distance between two singles, and
// their units, are exact in double precision where it matters (a difference that is not
// exact is far beyond two units).
//
// The module is assembled by `ptxas -O0 -arch=sm_120` (the toolchain the model is of, as for
// the probes and the fuzzer), and the driver loads the assembled image; it is not handed the
// text, which it would compile with its own settings.
//
// Prints for each form how many results are allowed, how they lie relative to RN(2^x) (in
// numbers of the format), the largest error against 2^x in units in the last place at 2^x (in
// double precision, over every x with -150 < x < 128, where 2^x is a number of the format or
// rounds to one; with `.ftz` not where RN(2^x) is subnormal or +0, whose result is +0), how many rounding decisions needed `exp2q`, and the first results that
// are not allowed. Exit status 0 if every result is allowed. It also counts the NaN results
// that are not `0x7fffffff`.
//
// Observed on an RTX 5090 (target sm_120, PTX ISA 9.2, CUDA 13.2, `ptxas -O0`), 2026-12-08, in
// 222 s (the counts and maxima as rerun after review round 1, with the maxima over the whole
// range -150 < x < 128; the first run measured them over -149 < x < 127 and found the same):
// every result is allowed, and every NaN result is `0x7fffffff`. Of `ex2.approx.f32`,
// where RN(2^x) is a normal number or +Inf: 3,073,860,188 results are RN(2^x), 106,067,572
// one number below, 978,574 two below, 82,000,033 one above; largest error 2.054984 ulp
// against 2^x (a = 0xbda01000); where RN(2^x) is subnormal or +0: 1,015,137,432, 140,177, 5,063
// and 1,039; 2.383436 ulp (a = 0xc2fc500a); 16,777,218 special operands. Of
// `ex2.approx.ftz.f32`: the same where RN(2^x) is normal, and RN(2^x) flushed (+0) for all
// 1,015,283,711 others; 33,554,432 special operands (the subnormal ones among them). 364
// roundings were decided with `exp2q`, none was left open.
//
//   gcc -O2 -fopenmp -o ex2-exhaustive ex2-exhaustive.c -I$CUDA_HOME/include -lcuda -lquadmath -lm
//   scripts/gpu.sh ./ex2-exhaustive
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
  "  ex2.approx.f32 %r, %a; st.global.f32 [%p], %r;\n"
  "  ex2.approx.ftz.f32 %r, %a; st.global.f32 [%p+4], %r;\n"
  "  ret;\n}\n";

static float f_of(uint32_t w) { float f; memcpy(&f, &w, 4); return f; }
static uint32_t w_of(float f) { uint32_t w; memcpy(&w, &f, 4); return w; }
static int is_nan(uint32_t w) { return (w & 0x7fffffffu) > 0x7f800000u; }
static int is_inf(uint32_t w) { return (w & 0x7fffffffu) == 0x7f800000u; }
static int is_zero(uint32_t w) { return (w & 0x7fffffffu) == 0; }
static int is_sub(uint32_t w) { return (w & 0x7f800000u) == 0 && !is_zero(w); }

static uint64_t quad_decisions = 0, undecided = 0;

// A positive single, as a double, rounded to nearest; the single's code. Doubles hold
// every single exactly, and `(float)` rounds to nearest, ties to even, with subnormal
// singles and overflow to +Inf.
static uint32_t code_of(double v) { return w_of((float)v); }

// The midpoint above the positive finite single `c` (the code), as a double: exact.
static double mid_above(uint32_t c) {
  double lo = (double)f_of(c), hi = (double)f_of(c + 1);   // c + 1 may be +Inf
  if (c + 1 == 0x7f800000u) hi = 0x1p128;
  return (lo + hi) / 2;
}

// RN(2^x) for a finite x with -150 < x < 128, as a code, from d = exp2(x) in double
// precision; `*both` is set where the rounding could not be decided (the other candidate is
// then the next code).
static uint32_t rn_exp2(float x, double d, int *both) {
  *both = 0;
  uint32_t c = code_of(d);
  // The midpoints around d: below c and above c.
  double up = (c == 0x7f800000u) ? 0x1p128 : mid_above(c);
  double down = (c == 0) ? 0 : mid_above(c - 1);
  double m = (fabs(d - up) < fabs(d - down)) ? up : down;
  if (m == 0 || fabs(d - m) > 0x1p-45 * d) return c;
  // Near a midpoint: decide in 128-bit floating point.
  #pragma omp atomic
  quad_decisions++;
  __float128 q = exp2q((__float128)x);
  __float128 mq = (__float128)m;
  __float128 dist = q - mq;
  if (dist < 0) dist = -dist;
  uint32_t lo = (m == up) ? c : c - 1;              // the single below the midpoint
  if (dist > q * (__float128)0x1p-100) return q > mq ? lo + 1 : lo;
  #pragma omp atomic
  undecided++;
  *both = 1;
  return lo;
}

// The unit in the last place at a positive number, as a double: exact.
static double ulp_at(double q) {
  int e = ilogb(q);
  if (e < -126) e = -126;
  return ldexp(1.0, e - 23);
}

// `r` (a code) is within two units of the value `c` (a code of +0, a positive number or
// +Inf); with `ftz` no result is subnormal.
static int within(uint32_t c, uint32_t r, int ftz) {
  if (is_nan(r)) return 0;
  if (ftz && is_sub(r)) return 0;
  if (c == 0) {
    if (r == 0) return 1;
    return !ftz && !(r >> 31) && !is_inf(r) && (double)f_of(r) <= 2 * 0x1p-149;
  }
  double q = is_inf(c) ? 0x1p128 : (double)f_of(c);
  if (r >> 31) return 0;                          // c is positive: a result of the other sign is not within
  if (r == 0) return ftz ? q <= 0x1p-126 + 0x1p-149 : q <= 2 * 0x1p-149;
  double x = is_inf(r) ? 0x1p128 : (double)f_of(r);
  double u = ulp_at(q) > ulp_at(x) ? ulp_at(q) : ulp_at(x);
  return fabs(x - q) <= 2 * u;
}

// The reference for an operand: RN(2^x) and whether its neighbour above is taken too, for
// -150 < x < 128.
typedef struct { uint32_t c; int both; } Ref;

static int allowed(uint32_t a, uint32_t r, int ftz, Ref ref, int *dist, int *special) {
  *special = 1; *dist = 0;
  if (ftz && is_sub(a)) a &= 0x80000000u;
  if (is_nan(a)) return is_nan(r);
  if (is_inf(a)) return (a >> 31) ? r == 0 : r == 0x7f800000u;
  if (is_zero(a)) return r == 0x3f800000u;
  *special = 0;
  float x = f_of(a);
  if (x >= 128) { *dist = (int)((int64_t)r - 0x7f800000); return within(0x7f800000u, r, ftz); }
  if (x <= -150) { *dist = (int)((int64_t)r - 0); return within(0, r, ftz); }
  // With `.ftz` the distance is from RN(2^x) flushed.
  uint32_t c = (ftz && is_sub(ref.c)) ? 0 : ref.c;
  *dist = (int)((int64_t)r - (int64_t)c);
  return within(ref.c, r, ftz) || (ref.both && within(ref.c + 1, r, ftz));
}

// Assemble the module with `ptxas -O0` and read the image.
static void *assemble(void) {
  const char *cuda = getenv("CUDA_HOME") ? getenv("CUDA_HOME") : "/usr/local/cuda";
  char dir[] = "/tmp/ex2-exhaustive-XXXXXX", src[64], img[64], cmd[512];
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
  Ref *ref = malloc(chunk * sizeof(Ref)); double *ev = malloc(chunk * sizeof(double));
  CK(cuInit(0)); CK(cuDeviceGet(&dev, 0)); CK(cuCtxCreate(&ctx, NULL, 0, dev));
  CK(cuModuleLoadData(&mod, image)); CK(cuModuleGetFunction(&fn, mod, "k"));
  CK(cuMemAlloc(&d, chunk * 8));
  // [form][where RN(2^x) is: 0 a normal number or +Inf, 1 subnormal or +0]
  //   [distance from RN(2^x) + 4, for -4..4; 9: farther; 10: a special operand; 11: not allowed]
  uint64_t count[2][2][12]; memset(count, 0, sizeof count);
  double worst[2][2] = {{0, 0}, {0, 0}}; uint32_t worst_a[2][2] = {{0}}, worst_r[2][2] = {{0}};
  int shown = 0; uint64_t othernan[2] = {0, 0};
  for (uint64_t base = 0; base < ((uint64_t)1 << 32); base += chunk) {
    uint32_t b = (uint32_t)base; void *args[2] = {&d, &b};
    CK(cuLaunchKernel(fn, 1 << 14, 1, 1, 1 << 10, 1, 1, 0, 0, args, 0));
    CK(cuCtxSynchronize()); CK(cuMemcpyDtoH(buf, d, chunk * 8));
    // The reference, on all cores: one for both forms (with `.ftz` a subnormal operand is a
    // zero, and needs none).
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < chunk; i++) {
      float x = f_of(b + (uint32_t)i);
      ref[i].c = 0; ref[i].both = 0; ev[i] = 0;
      if (x > -150 && x < 128) { ev[i] = exp2((double)x); ref[i].c = rn_exp2(x, ev[i], &ref[i].both); }
    }
    for (size_t i = 0; i < chunk; i++) {
      uint32_t a = b + (uint32_t)i;
      for (int ftz = 0; ftz < 2; ftz++) {
        uint32_t r = buf[2 * i + ftz];
        int dist, special;
        int ok = allowed(a, r, ftz, ref[i], &dist, &special);
        int cls = !ok ? 11 : special ? 10 : (dist < -4 || dist > 4) ? 9 : dist + 4;
        float xa = f_of(a);
        int low = !special && (xa <= -150 || (xa < 128 && ref[i].c < 0x00800000u));
        count[ftz][low][cls]++;
        if (is_nan(r) && r != 0x7fffffffu) othernan[ftz]++;
        uint32_t af = (ftz && is_sub(a)) ? (a & 0x80000000u) : a;
        float x = f_of(af);
        if (!special && x > -150 && x < 128 && !is_nan(r) && !is_inf(r) && !(ftz && low)) {
          double e = ev[i];
          double err = fabs((double)f_of(r) - e) / ulp_at(e);
          if (err > worst[ftz][low]) { worst[ftz][low] = err; worst_a[ftz][low] = a; worst_r[ftz][low] = r; }
        }
        if ((cls == 11 || cls == 9) && shown < 40) {
          printf("%s  a=%08x  %s  result=%08x  distance=%d\n", cls == 11 ? "NOT ALLOWED" : "far",
                 a, ftz ? "ex2.approx.ftz.f32" : "ex2.approx.f32    ", r, dist);
          shown++;
        }
      }
    }
  }
  for (int ftz = 0; ftz < 2; ftz++)
    for (int low = 0; low < 2; low++) {
      printf("%s, RN(2^x) %s: by the distance from RN(2^x)%s:", ftz ? "ex2.approx.ftz.f32" : "ex2.approx.f32",
             low ? "subnormal or +0" : "normal or +Inf", ftz && low ? " flushed" : "");
      for (int k = 0; k < 9; k++) printf(" %+d: %llu,", k - 4, (unsigned long long)count[ftz][low][k]);
      printf(" farther: %llu; special operand %llu; NOT ALLOWED %llu", (unsigned long long)count[ftz][low][9],
             (unsigned long long)count[ftz][low][10], (unsigned long long)count[ftz][low][11]);
      if (!(ftz && low))
        printf("; largest error %.6f ulp (a=%08x, result=%08x)", worst[ftz][low], worst_a[ftz][low], worst_r[ftz][low]);
      printf("\n");
    }
  printf("NaN results other than 0x7fffffff: %llu without .ftz, %llu with it\n",
         (unsigned long long)othernan[0], (unsigned long long)othernan[1]);
  printf("roundings decided with exp2q: %llu; undecided even there: %llu\n",
         (unsigned long long)quad_decisions, (unsigned long long)undecided);
  cuMemFree(d); cuModuleUnload(mod); cuCtxDestroy(ctx);
  return (count[0][0][11] || count[0][1][11] || count[1][0][11] || count[1][1][11]) ? 1 : 0;
}
