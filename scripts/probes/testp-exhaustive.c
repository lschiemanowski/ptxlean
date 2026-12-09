// testp-exhaustive: the six tests of `testp` (9.7.3.1) on the local GPU, for every one of the
// 2^32 single-precision encodings, and for 4,128,768 double-precision ones: every sign and
// every exponent field, each with 1,008 fraction fields (0, 1, 2, 2^50, 2^51 - 1, 2^51,
// 2^51 + 1 and 2^52 - 1, and 1,000 from a fixed pseudo-random sequence). Each result is
// compared on the host with the section as read here:
//
//   .finite      "not infinite or NaN"
//   .infinite    "positive or negative infinity"
//   .number      "not NaN"
//   .notanumber  NaN
//   .normal      "a normal number (not NaN, not infinity)"; "positive and negative zero are
//                considered normal numbers"
//   .subnormal   "a subnormal number (not NaN, not infinity)"
//
// The class of an operand is taken from the host's `fpclassify` on the value the encoding
// stands for (FP_NAN, FP_INFINITE, FP_ZERO, FP_SUBNORMAL, FP_NORMAL), not from the fields of
// the encoding as the model reads them; the program is compiled without `-ffast-math`, so the
// host does not flush subnormal numbers. So the device is compared with the IEEE 754 classes of
// the values, and the model with the device by `scripts/probes/testp-vectors.py`.
//
// The module is assembled by `ptxas -O0 -arch=sm_120` (the toolchain the model is of), and
// the driver loads the assembled image. Each thread runs the six tests on its operand, one
// after another into one predicate register, and stores the six results as the bits 0 to 5
// of a byte, in the order above.
//
// Prints, for each type, how many operands of each class were run and how many results
// differ from the section (with the first few that do). Exit status 0 if none differs.
//
//   gcc -O2 -fopenmp -o testp-exhaustive testp-exhaustive.c -I$CUDA_HOME/include -lcuda -lm
//   scripts/gpu.sh ./testp-exhaustive
// (`scripts/probes/testp.py --exhaustive` does both.)
#include <cuda.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#define CK(x) do { CUresult r_ = (x); if (r_ != CUDA_SUCCESS) { const char *s_; cuGetErrorString(r_, &s_); \
  fprintf(stderr, "error %d (%s) at %s\n", (int)r_, s_ ? s_ : "?", #x); exit(1); } } while (0)

#define TESTS(T, X) \
  "  mov.u32 %m, 0;\n" \
  "  testp.finite." T " %p, " X ";     selp.u32 %w, 1, 0, %p;  or.b32 %m, %m, %w;\n" \
  "  testp.infinite." T " %p, " X ";   selp.u32 %w, 2, 0, %p;  or.b32 %m, %m, %w;\n" \
  "  testp.number." T " %p, " X ";     selp.u32 %w, 4, 0, %p;  or.b32 %m, %m, %w;\n" \
  "  testp.notanumber." T " %p, " X "; selp.u32 %w, 8, 0, %p;  or.b32 %m, %m, %w;\n" \
  "  testp.normal." T " %p, " X ";     selp.u32 %w, 16, 0, %p; or.b32 %m, %m, %w;\n" \
  "  testp.subnormal." T " %p, " X ";  selp.u32 %w, 32, 0, %p; or.b32 %m, %m, %w;\n"

// k32: thread `i` tests the encoding `base + i` and stores its byte at `out[i]`.
// k64: thread `i` tests the encoding `in[i]` and stores its byte at `out[i]`.
static const char *ptx =
  ".version 9.2\n.target sm_120\n.address_size 64\n"
  ".visible .entry k32(.param .u64 pout, .param .u32 pbase)\n{\n"
  "  .reg .u64 %o, %off; .reg .u32 %base, %i, %c, %n, %t, %a, %m, %w; .reg .f32 %x; .reg .pred %p;\n"
  "  ld.param.u64 %o, [pout]; ld.param.u32 %base, [pbase];\n"
  "  mov.u32 %c, %ctaid.x; mov.u32 %n, %ntid.x; mov.u32 %t, %tid.x;\n"
  "  mad.lo.u32 %i, %c, %n, %t;\n"
  "  cvt.u64.u32 %off, %i; add.u64 %o, %o, %off;\n"
  "  add.u32 %a, %i, %base; mov.b32 %x, %a;\n"
  TESTS("f32", "%x")
  "  st.global.u8 [%o], %m;\n"
  "  ret;\n}\n"
  ".visible .entry k64(.param .u64 pout, .param .u64 pin, .param .u32 pcount)\n{\n"
  "  .reg .u64 %o, %in, %off; .reg .u32 %i, %c, %n, %t, %m, %w, %count; .reg .f64 %x; .reg .pred %p, %out;\n"
  "  ld.param.u64 %o, [pout]; ld.param.u64 %in, [pin]; ld.param.u32 %count, [pcount];\n"
  "  mov.u32 %c, %ctaid.x; mov.u32 %n, %ntid.x; mov.u32 %t, %tid.x;\n"
  "  mad.lo.u32 %i, %c, %n, %t;\n"
  "  setp.ge.u32 %out, %i, %count; @%out bra DONE;\n"
  "  cvt.u64.u32 %off, %i; add.u64 %o, %o, %off;\n"
  "  shl.b64 %off, %off, 3; add.u64 %in, %in, %off; ld.global.f64 %x, [%in];\n"
  TESTS("f64", "%x")
  "  st.global.u8 [%o], %m;\n"
  "DONE:\n  ret;\n}\n";

static const char *names[6] = {"finite", "infinite", "number", "notanumber", "normal", "subnormal"};

// What the section gives for an operand of the class `c` (of `fpclassify`): bit k for the
// k-th test.
static unsigned expected(int c) {
  int nan = c == FP_NAN, inf = c == FP_INFINITE;
  unsigned m = 0;
  if (!nan && !inf) m |= 1;                       // finite
  if (inf) m |= 2;                                // infinite
  if (!nan) m |= 4;                               // number
  if (nan) m |= 8;                                // notanumber
  if (c == FP_NORMAL || c == FP_ZERO) m |= 16;    // normal; zeros are normal
  if (c == FP_SUBNORMAL) m |= 32;                 // subnormal
  return m;
}

static int cls_index(int c) {
  return c == FP_NAN ? 0 : c == FP_INFINITE ? 1 : c == FP_ZERO ? 2 : c == FP_SUBNORMAL ? 3 : 4;
}
static const char *cls_names[5] = {"NaN", "infinity", "zero", "subnormal", "normal"};

static void *assemble(void) {
  const char *cuda = getenv("CUDA_HOME") ? getenv("CUDA_HOME") : "/usr/local/cuda";
  char dir[] = "/tmp/testp-exhaustive-XXXXXX", src[64], img[64], cmd[512];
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

static uint64_t rng = 0x9e3779b97f4a7c15ull;
static uint64_t next(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

int main(void) {
  CUdevice dev; CUcontext ctx; CUmodule mod; CUfunction k32, k64; CUdeviceptr dout, din;
  void *image = assemble();
  const size_t chunk = (size_t)1 << 28;
  uint8_t *buf = malloc(chunk);
  CK(cuInit(0)); CK(cuDeviceGet(&dev, 0)); CK(cuCtxCreate(&ctx, NULL, 0, dev));
  CK(cuModuleLoadData(&mod, image));
  CK(cuModuleGetFunction(&k32, mod, "k32")); CK(cuModuleGetFunction(&k64, mod, "k64"));
  CK(cuMemAlloc(&dout, chunk));
  uint64_t count[2][5], bad[2] = {0, 0};
  memset(count, 0, sizeof count);
  int shown = 0;

  // Single precision: every encoding.
  for (uint64_t base = 0; base < ((uint64_t)1 << 32); base += chunk) {
    uint32_t b = (uint32_t)base; void *args[2] = {&dout, &b};
    CK(cuLaunchKernel(k32, chunk / 1024, 1, 1, 1024, 1, 1, 0, 0, args, 0));
    CK(cuCtxSynchronize()); CK(cuMemcpyDtoH(buf, dout, chunk));
    uint64_t c5[5] = {0, 0, 0, 0, 0}, nbad = 0;
    #pragma omp parallel for schedule(static) reduction(+:c5[:5], nbad)
    for (size_t i = 0; i < chunk; i++) {
      uint32_t a = b + (uint32_t)i; float x; memcpy(&x, &a, 4);
      int c = fpclassify(x);
      c5[cls_index(c)]++;
      if (buf[i] != expected(c)) nbad++;
    }
    for (int k = 0; k < 5; k++) count[0][k] += c5[k];
    bad[0] += nbad;
    if (nbad) for (size_t i = 0; i < chunk && shown < 20; i++) {
      uint32_t a = b + (uint32_t)i; float x; memcpy(&x, &a, 4);
      unsigned want = expected(fpclassify(x));
      if (buf[i] != want) {
        printf("DIFFERS  .f32 a=%08x:", a);
        for (int k = 0; k < 6; k++)
          if (((buf[i] >> k) & 1) != ((want >> k) & 1))
            printf(" %s device %d section %d;", names[k], (buf[i] >> k) & 1, (want >> k) & 1);
        printf("\n"); shown++;
      }
    }
  }

  // Double precision: every sign and exponent field, with 1,008 fraction fields each.
  const uint64_t fixed[8] = {0, 1, 2, (uint64_t)1 << 50, ((uint64_t)1 << 51) - 1, (uint64_t)1 << 51,
                             ((uint64_t)1 << 51) + 1, ((uint64_t)1 << 52) - 1};
  uint64_t fracs[1008];
  for (int j = 0; j < 8; j++) fracs[j] = fixed[j];
  for (int j = 8; j < 1008; j++) fracs[j] = next() & (((uint64_t)1 << 52) - 1);
  uint32_t n64 = 2 * 2048 * 1008;
  uint64_t *in = malloc((size_t)n64 * 8);
  size_t k = 0;
  for (uint64_t s = 0; s < 2; s++)
    for (uint64_t e = 0; e < 2048; e++)
      for (int j = 0; j < 1008; j++) in[k++] = (s << 63) | (e << 52) | fracs[j];
  CK(cuMemAlloc(&din, (size_t)n64 * 8));
  CK(cuMemcpyHtoD(din, in, (size_t)n64 * 8));
  void *args64[3] = {&dout, &din, &n64};
  CK(cuLaunchKernel(k64, (n64 + 1023) / 1024, 1, 1, 1024, 1, 1, 0, 0, args64, 0));
  CK(cuCtxSynchronize()); CK(cuMemcpyDtoH(buf, dout, n64));
  for (uint32_t i = 0; i < n64; i++) {
    double x; memcpy(&x, &in[i], 8);
    int c = fpclassify(x);
    count[1][cls_index(c)]++;
    unsigned want = expected(c);
    if (buf[i] != want) {
      bad[1]++;
      if (shown < 40) {
        printf("DIFFERS  .f64 a=%016llx:", (unsigned long long)in[i]);
        for (int t = 0; t < 6; t++)
          if (((buf[i] >> t) & 1) != ((want >> t) & 1))
            printf(" %s device %d section %d;", names[t], (buf[i] >> t) & 1, (want >> t) & 1);
        printf("\n"); shown++;
      }
    }
  }

  for (int t = 0; t < 2; t++) {
    uint64_t total = 0;
    for (int c = 0; c < 5; c++) total += count[t][c];
    printf("%s: %llu operands (", t ? ".f64" : ".f32", (unsigned long long)total);
    for (int c = 0; c < 5; c++)
      printf("%s%s %llu", c ? ", " : "", cls_names[c], (unsigned long long)count[t][c]);
    printf("), each through the six tests: %llu operands with a result that differs from the section\n",
           (unsigned long long)bad[t]);
  }
  cuMemFree(dout); cuMemFree(din); cuModuleUnload(mod); cuCtxDestroy(ctx);
  return (bad[0] || bad[1]) ? 1 : 0;
}
