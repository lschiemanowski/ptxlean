// tanh-exhaustive: `tanh.approx.f32` on the local GPU for every one of the 2^32
// single-precision encodings, each result tested on the host against the set of results
// the section allows, read as `Tanh.allowed` in `PTXLean/Instructions/Tanh.lean` reads it,
// but with a reference of its own for tanh x instead of the model's enclosure:
//
//   the table of the section for the special operands (-Inf gives -1.0, -0.0 gives -0.0,
//   +0.0 gives +0.0, +Inf gives +1.0, a NaN a NaN), exactly; for a number x, a number r of
//   the format with the sign of x and |r - tanh x| <= 2^-11 |tanh x|: no zero, no
//   infinity, no NaN. Subnormal operands are numbers like any other.
//
// **The reference for tanh x.** `tanh` is odd, so x > 0 is enough, and |r| is tested.
// Every r with |r| >= 1 + 2^-11 is not allowed, as tanh x < 1. Otherwise t = tanh x is
// computed with the host's `tanh` in double precision (glibc, within a few units of 2^-52
// relative), and e = |r - t| / t; e is decided against 2^-11 where it is farther than
// 2^-40 from it. Otherwise the decision is made again with `tanhq` of libquadmath in
// 128-bit floating point (113 bits, within a few units of 2^-112), where the distance is
// more than 2^-100. What is left are the results that lie exactly at a bound for the
// reference itself, and they are decided by what is known of tanh exactly: 0 < tanh x < x
// and tanh x < 1. So r = x (1 + 2^-11) is not allowed (r - tanh x > 2^-11 x > 2^-11 tanh x);
// r = x (1 - 2^-11) is allowed where x < 2^-20 (tanh x (1 - 2^-11) <= x (1 - 2^-11) = r as
// tanh x < x, and r <= tanh x (1 + 2^-11) as tanh x > x - x^3/3 and x^2 / 3 < 2^-10);
// r = 1 - 2^-11 is allowed where `tanhq` gives 1 (x > 39, where tanh x > 1 - 2^-112: r is
// at least tanh x (1 - 2^-11) as tanh x < 1, and at most tanh x (1 + 2^-11)). Any other is
// counted as undecided and reported; none was.
//
// The module is assembled by `ptxas -O0 -arch=sm_120` (the toolchain the model is of, as for
// the probes and the fuzzer), and the driver loads the assembled image; it is not handed the
// text, which it would compile with its own settings.
//
// Prints how many results are allowed, the special operands, the largest relative error
// against tanh x (in double precision, over every operand that is a number; with `tanhq`
// near the bound), a count of the results by their relative error in powers of two, how many
// decisions needed `tanhq`, and the first results that are not allowed. Exit status 0 if
// every result is allowed. It also counts the NaN results that are not `0x7fffffff`.
//
// Observed on an RTX 5090 (target sm_120, PTX ISA 9.2, CUDA 13.2, `ptxas -O0`): see the
// header of `PTXLean/Instructions/Tanh.lean`, which has the output of the run.
//
//   gcc -O2 -fopenmp -o tanh-exhaustive tanh-exhaustive.c -I$CUDA_HOME/include -lcuda -lquadmath -lm
//   scripts/gpu.sh ./tanh-exhaustive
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

// Thread `i` of the launch takes the encoding `base + i` and stores the result.
static const char *ptx =
  ".version 9.2\n.target sm_120\n.address_size 64\n"
  ".visible .entry k(.param .u64 pbuf, .param .u32 pbase)\n{\n"
  "  .reg .u64 %p, %o; .reg .u32 %base, %i, %c, %t, %n; .reg .f32 %a, %r;\n"
  "  ld.param.u64 %p, [pbuf]; ld.param.u32 %base, [pbase];\n"
  "  mov.u32 %c, %ctaid.x; mov.u32 %n, %ntid.x; mov.u32 %t, %tid.x;\n"
  "  mad.lo.u32 %i, %c, %n, %t;\n"
  "  cvt.u64.u32 %o, %i; shl.b64 %o, %o, 2; add.u64 %p, %p, %o;\n"
  "  add.u32 %i, %i, %base; mov.b32 %a, %i;\n"
  "  tanh.approx.f32 %r, %a; st.global.f32 [%p], %r;\n"
  "  ret;\n}\n";

static float f_of(uint32_t w) { float f; memcpy(&f, &w, 4); return f; }
static int is_nan(uint32_t w) { return (w & 0x7fffffffu) > 0x7f800000u; }
static int is_inf(uint32_t w) { return (w & 0x7fffffffu) == 0x7f800000u; }
static int is_zero(uint32_t w) { return (w & 0x7fffffffu) == 0; }

static uint64_t quad_decisions = 0, exact_decisions = 0, undecided = 0;

// The result r (a code) for the operand a (a code), with the relative error against tanh x
// where both are numbers of the same sign (else -1). 1 if allowed.
static int allowed(uint32_t a, uint32_t r, int *special, double *err) {
  *special = 1; *err = -1;
  if (is_nan(a)) return is_nan(r);
  if (is_inf(a)) return r == ((a >> 31) ? 0xbf800000u : 0x3f800000u);
  if (is_zero(a)) return r == a;
  *special = 0;
  if (is_nan(r) || is_inf(r) || is_zero(r) || (r >> 31) != (a >> 31)) return 0;
  double x = fabs((double)f_of(a)), y = fabs((double)f_of(r));
  double t = tanh(x);
  double e = fabs(y - t) / t;
  *err = e;
  if (y >= 1 + 0x1p-11) return 0;
  if (fabs(e - 0x1p-11) > 0x1p-40) return e <= 0x1p-11;
  #pragma omp atomic
  quad_decisions++;
  __float128 tq = tanhq((__float128)x);
  __float128 eq = fabsq((__float128)y - tq) / tq;
  *err = (double)eq;
  if (fabsq(eq - (__float128)0x1p-11) > (__float128)0x1p-100) return eq <= (__float128)0x1p-11;
  #pragma omp atomic
  exact_decisions++;
  if (y == x * (1 + 0x1p-11)) return 0;
  if (y == x * (1 - 0x1p-11) && x < 0x1p-20) return 1;
  if (tq == 1 && y == 1 - 0x1p-11) return 1;
  #pragma omp atomic
  undecided++;
  return 1;
}

// Assemble the module with `ptxas -O0` and read the image.
static void *assemble(void) {
  const char *cuda = getenv("CUDA_HOME") ? getenv("CUDA_HOME") : "/usr/local/cuda";
  char dir[] = "/tmp/tanh-exhaustive-XXXXXX", src[64], img[64], cmd[512];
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
  uint32_t *buf = malloc(chunk * 4);
  unsigned char *ok = malloc(chunk), *sp = malloc(chunk); double *er = malloc(chunk * sizeof(double));
  CK(cuInit(0)); CK(cuDeviceGet(&dev, 0)); CK(cuCtxCreate(&ctx, NULL, 0, dev));
  CK(cuModuleLoadData(&mod, image)); CK(cuModuleGetFunction(&fn, mod, "k"));
  CK(cuMemAlloc(&d, chunk * 4));
  // Results of operands that are numbers, by the relative error: [0] exactly 0 in double,
  // [k] for 2^-(k+1) < e <= 2^-k with k = 1..40, [41] at most 2^-41 but not 0; above 2^-1.
  uint64_t hist[42], above = 0; memset(hist, 0, sizeof hist);
  uint64_t numbers = 0, specials = 0, allowed_n = 0, not_allowed = 0, othernan = 0;
  double worst = 0; uint32_t worst_a = 0, worst_r = 0;
  int shown = 0;
  for (uint64_t base = 0; base < ((uint64_t)1 << 32); base += chunk) {
    uint32_t b = (uint32_t)base; void *args[2] = {&d, &b};
    CK(cuLaunchKernel(fn, 1 << 14, 1, 1, 1 << 10, 1, 1, 0, 0, args, 0));
    CK(cuCtxSynchronize()); CK(cuMemcpyDtoH(buf, d, chunk * 4));
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < chunk; i++) {
      int s; double e;
      ok[i] = (unsigned char)allowed(b + (uint32_t)i, buf[i], &s, &e);
      sp[i] = (unsigned char)s; er[i] = e;
    }
    for (size_t i = 0; i < chunk; i++) {
      uint32_t a = b + (uint32_t)i, r = buf[i];
      if (ok[i]) allowed_n++; else not_allowed++;
      if (sp[i]) specials++; else numbers++;
      if (is_nan(r) && r != 0x7fffffffu) othernan++;
      if (!sp[i] && er[i] >= 0) {
        double e = er[i];
        if (e > 0.5) above++;
        else {
          int k = 0;
          if (e != 0) { k = 1; while (k < 41 && e <= ldexp(1.0, -(k + 1))) k++; }
          hist[k]++;
        }
        if (e > worst) { worst = e; worst_a = a; worst_r = r; }
      }
      if (!ok[i] && shown < 40) {
        printf("NOT ALLOWED  a=%08x (%.9g)  result=%08x (%.9g)  relative error %.6g\n",
               a, f_of(a), r, f_of(r), er[i]);
        shown++;
      }
    }
  }
  printf("tanh.approx.f32 on all 2^32 operands: %llu results allowed, %llu NOT ALLOWED; "
         "%llu operands are numbers, %llu special (zeros, infinities, NaNs)\n",
         (unsigned long long)allowed_n, (unsigned long long)not_allowed,
         (unsigned long long)numbers, (unsigned long long)specials);
  printf("largest relative error against tanh x: %.6e = 2^%.4f (a=%08x = %.9g, result=%08x = %.9g)\n",
         worst, log2(worst), worst_a, f_of(worst_a), worst_r, f_of(worst_r));
  printf("results of numbers by the relative error e: e = 0 (in double): %llu", (unsigned long long)hist[0]);
  for (int k = 1; k <= 40; k++)
    if (hist[k]) printf("; 2^-%d < e <= 2^-%d: %llu", k + 1, k, (unsigned long long)hist[k]);
  printf("; 0 < e <= 2^-41: %llu; e > 2^-1: %llu\n", (unsigned long long)hist[41],
         (unsigned long long)above);
  printf("NaN results other than 0x7fffffff: %llu\n", (unsigned long long)othernan);
  printf("decisions with tanhq: %llu; by the exact facts: %llu; undecided: %llu\n",
         (unsigned long long)quad_decisions, (unsigned long long)exact_decisions,
         (unsigned long long)undecided);
  cuMemFree(d); cuModuleUnload(mod); cuCtxDestroy(ctx);
  return not_allowed ? 1 : 0;
}
