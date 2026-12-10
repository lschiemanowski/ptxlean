// max-half-exhaustive: half-precision `max` (PTX ISA 9.7.4.8) on the local GPU for every one
// of the 2^32 pairs of 16-bit operands, each result tested on the host against a reference
// of its own, written here from the text of 9.7.4.8 and not from the model. The program is
// that of `min` (`min-half-exhaustive.c`, 9.7.4.7) with the reference of this section and one
// count more.
//
// The forms: the twelve scalar ones, `max{.ftz}{.NaN}{.xorsign.abs}.f16` and
// `max{.NaN}{.xorsign.abs}.bf16`, and the twelve packed ones, `.f16x2` and `.bf16x2`. Thread
// `i` of a launch takes the pair `n = base + i`: `a = n >> 16`, `b = n & 0xffff`. A scalar
// form takes `a` and `b`. A packed form has `(a, b)` in element 0 and `(b ^ 0x8000, a + b mod
// 2^16)` in element 1; that map of pairs is one to one, so over the run each element sees
// every pair, each time beside another pair in the other element.
//
// **The reference** (`ref_max`), the semantics block of the section for one element: with
// `.xorsign` the exclusive or of the sign bits of `a` and `b`, taken first; with `.ftz` a
// subnormal input is the zero of its sign ("flushes subnormal inputs and results to
// sign-preserving zero"); with `.abs` both have the sign bit cleared; of two NaNs a NaN; with
// `.NaN` a NaN if either is one; of a NaN and a number the number; of two numbers the greater,
// compared as the doubles they are exactly, and of two zeros `+0` ("If values of both inputs
// are 0.0, then +0.0 > -0.0"); with `.xorsign` a result that is not a NaN gets that sign bit.
// The result is an input (flushed, with its sign changed), so no result is subnormal under
// `.ftz` that the flush left. A NaN result is "canonical NaN" with `.NaN`, of which the spec
// gives no encoding in the 16-bit formats, and otherwise "NaN", and "Half-precision
// instructions return an unspecified NaN" (9.7.4): any NaN of the format is allowed; the
// program counts which the device gave, for the elements whose inputs are both NaNs and for
// those with one NaN input under `.NaN`.
//
// **The packed block's line** `if (.xorsign && !isNaN(fA[i])) setSignBit(d[i], xorsign);`,
// where the scalar block has `!isNaN(d)`: the two differ where `fA[i]` is a NaN and `fB[i]` a
// number, without `.NaN`, and `d[i] = fB[i]`. The reference follows the scalar block and the
// text ("If the result of max is NaN then the .xorsign and .abs modifiers will be ignored"),
// so `d[i]` gets the sign of `.xorsign`; the program counts those elements of the packed
// `.xorsign.abs` forms and, of them, the ones where the device gives the literal line's result
// `+|fB[i]|` and not the reference's (`LIT`, `LITPLUS`). Where the sign bits of `fA[i]` and
// `fB[i]` are equal the two are the same bits, `+|fB[i]|`, so those elements are not counted in
// `LITPLUS` whatever the device gives; the readings differ where the signs differ.
//
// The module is assembled by `ptxas -O0 -arch=sm_120` (the toolchain the model is of), and
// the driver loads the assembled image.
//
// Prints for each form the number of results that are allowed, of the NaN elements of each
// of the two kinds, of NaN elements other than `0x7fff`, of the elements of the packed line,
// and the first results that are not allowed. Exit status 0 if every result is allowed.
//
//   gcc -O2 -fopenmp -o max-half-exhaustive max-half-exhaustive.c -I$CUDA_HOME/include -lcuda
//   scripts/gpu.sh ./max-half-exhaustive
#include <cuda.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#define CK(x) do { CUresult r_ = (x); if (r_ != CUDA_SUCCESS) { const char *s_; cuGetErrorString(r_, &s_); \
  fprintf(stderr, "error %d (%s) at %s\n", (int)r_, s_ ? s_ : "?", #x); exit(1); } } while (0)

#define OP "max"

// The forms, scalar ones first, in the order the kernel stores them.
typedef struct { char name[48]; int packed, brain, ftz, nan, xs; } Form;
static Form forms[24];
static int nforms = 0;

static void make_forms(void) {
  for (int packed = 0; packed < 2; packed++)
    for (int brain = 0; brain < 2; brain++)
      for (int ftz = 0; ftz < (brain ? 1 : 2); ftz++)
        for (int nan = 0; nan < 2; nan++)
          for (int xs = 0; xs < 2; xs++) {
            Form *f = &forms[nforms++];
            f->packed = packed; f->brain = brain; f->ftz = ftz; f->nan = nan; f->xs = xs;
            snprintf(f->name, sizeof f->name, OP "%s%s%s.%s%s", ftz ? ".ftz" : "", nan ? ".NaN" : "",
                     xs ? ".xorsign.abs" : "", brain ? "bf16" : "f16", packed ? "x2" : "");
          }
}

// The module: the result of scalar form `k` (0 to 11) at `buf + k * stride + 2 * i`, of
// packed form `k` (12 to 23) at `buf + 12 * stride + (k - 12) * 2 * stride + 4 * i`.
static char *source(void) {
  static char out[16384];
  char *w = out;
  w += sprintf(w,
    ".version 9.2\n.target sm_120\n.address_size 64\n"
    ".visible .entry k(.param .u64 pbuf, .param .u32 pbase, .param .u64 pstride)\n{\n"
    "  .reg .u64 %%p, %%o, %%s; .reg .u32 %%base, %%i, %%c, %%t, %%n, %%ua, %%ub, %%ua1, %%ub1;\n"
    "  .reg .b16 %%a, %%b, %%a1, %%b1, %%r; .reg .b32 %%pa, %%pb, %%R;\n"
    "  ld.param.u64 %%p, [pbuf]; ld.param.u32 %%base, [pbase]; ld.param.u64 %%s, [pstride];\n"
    "  mov.u32 %%c, %%ctaid.x; mov.u32 %%n, %%ntid.x; mov.u32 %%t, %%tid.x;\n"
    "  mad.lo.u32 %%i, %%c, %%n, %%t;\n"
    "  cvt.u64.u32 %%o, %%i; shl.b64 %%o, %%o, 1; add.u64 %%p, %%p, %%o;\n"
    "  add.u32 %%i, %%i, %%base; shr.u32 %%ua, %%i, 16; and.b32 %%ub, %%i, 65535;\n"
    "  xor.b32 %%ua1, %%ub, 32768; add.u32 %%ub1, %%ua, %%ub; and.b32 %%ub1, %%ub1, 65535;\n"
    "  cvt.u16.u32 %%a, %%ua; cvt.u16.u32 %%b, %%ub; cvt.u16.u32 %%a1, %%ua1; cvt.u16.u32 %%b1, %%ub1;\n"
    "  mov.b32 %%pa, {%%a, %%a1}; mov.b32 %%pb, {%%b, %%b1};\n");
  for (int k = 0; k < nforms; k++) {
    if (k == 12) w += sprintf(w, "  add.u64 %%p, %%p, %%o;\n");   // packed results: 4 bytes per thread
    if (!forms[k].packed)
      w += sprintf(w, "  %s %%r, %%a, %%b; st.global.b16 [%%p], %%r; add.u64 %%p, %%p, %%s;\n", forms[k].name);
    else
      w += sprintf(w, "  %s %%R, %%pa, %%pb; st.global.b32 [%%p], %%R; add.u64 %%p, %%p, %%s; add.u64 %%p, %%p, %%s;\n",
                   forms[k].name);
  }
  w += sprintf(w, "  ret;\n}\n");
  return out;
}

// --- The formats ---------------------------------------------------------------------------

typedef struct { int e, m; } Fmt;
static const Fmt F16 = {5, 10}, BF16 = {8, 7};

static int is_nan(Fmt f, uint32_t w) {
  return ((w >> f.m) & ((1u << f.e) - 1)) == (1u << f.e) - 1 && (w & ((1u << f.m) - 1));
}

static int is_sub(Fmt f, uint32_t w) { return ((w >> f.m) & ((1u << f.e) - 1)) == 0 && (w & ((1u << f.m) - 1)); }

static double to_double(Fmt f, uint32_t w) {
  int bias = (1 << (f.e - 1)) - 1;
  uint32_t ex = (w >> f.m) & ((1u << f.e) - 1), fr = w & ((1u << f.m) - 1);
  double v;
  if (ex == (1u << f.e) - 1) v = fr ? __builtin_nan("") : __builtin_inf();
  else if (ex == 0) v = __builtin_ldexp((double)fr, 1 - bias - f.m);
  else v = __builtin_ldexp((double)((1u << f.m) | fr), (int)ex - bias - f.m);
  return (w >> (f.e + f.m)) & 1 ? -v : v;
}

#define ANY_NAN 0xffffffffu

// What the section allows for one element: the bits, or `ANY_NAN` for any NaN.
static uint32_t ref_max(Fmt f, int ftz, int nan, int xs, uint32_t a, uint32_t b) {
  uint32_t sbit = 1u << (f.e + f.m);
  uint32_t xsign = (a ^ b) & sbit;
  if (ftz && is_sub(f, a)) a &= sbit;
  if (ftz && is_sub(f, b)) b &= sbit;
  if (xs) { a &= ~sbit; b &= ~sbit; }
  int na = is_nan(f, a), nb = is_nan(f, b);
  uint32_t r;
  if (na && nb) return ANY_NAN;
  if (nan && (na || nb)) return ANY_NAN;
  if (na) r = b;
  else if (nb) r = a;
  else {
    double x = to_double(f, a), y = to_double(f, b);
    if (x > y) r = a; else if (y > x) r = b;
    else r = (a & sbit) ? b : a;          // equal: of two zeros +0; else one encoding
  }
  if (xs) r = (r & ~sbit) | xsign;
  return r;
}

static void *assemble(const char *ptx) {
  const char *cuda = getenv("CUDA_HOME") ? getenv("CUDA_HOME") : "/usr/local/cuda";
  const char *tmp = getenv("TMPDIR") ? getenv("TMPDIR") : "/tmp";
  char dir[512], src[600], img[600], cmd[2048];
  snprintf(dir, sizeof dir, "%s/max-half-exhaustive-XXXXXX", tmp);
  if (!mkdtemp(dir)) { perror("mkdtemp"); exit(1); }
  snprintf(src, sizeof src, "%s/k.ptx", dir); snprintf(img, sizeof img, "%s/k.cubin", dir);
  FILE *fp = fopen(src, "w"); fputs(ptx, fp); fclose(fp);
  snprintf(cmd, sizeof cmd, "%s/bin/ptxas -O0 -arch=sm_120 -o %s %s", cuda, img, src);
  if (system(cmd) != 0) { fprintf(stderr, "ptxas failed\n%s", ptx); exit(1); }
  fp = fopen(img, "rb"); fseek(fp, 0, SEEK_END); long n = ftell(fp); fseek(fp, 0, SEEK_SET);
  void *data = malloc(n); if (fread(data, 1, n, fp) != (size_t)n) exit(1); fclose(fp);
  remove(src); remove(img); rmdir(dir);
  return data;
}

// [form][0 allowed, 1 not allowed, 2 NaN elements from two NaN inputs, 3 NaN elements from
// one NaN input (with `.NaN`), 4 NaN elements other than 0x7fff, 5 elements of a packed
// `.xorsign.abs` form without `.NaN` with `fA` a NaN and `fB` a number, 6 those of them where
// the device gives `+|fB|` (the literal packed line) and not the sign of `.xorsign`]
enum { OK, BAD, NAN2, NAN1, NOT7FFF, LIT, LITPLUS, NC };

int main(int argc, char **argv) {
  make_forms();
  if (argc > 1 && !strcmp(argv[1], "--ptx")) { fputs(source(), stdout); return 0; }
  CUdevice dev; CUcontext ctx; CUmodule mod; CUfunction fn; CUdeviceptr d;
  void *image = assemble(source());
  const size_t chunk = (size_t)1 << 22;
  const size_t bytes = chunk * (12 * 2 + 12 * 4);
  uint8_t *buf = malloc(bytes);
  CK(cuInit(0)); CK(cuDeviceGet(&dev, 0)); CK(cuCtxCreate(&ctx, NULL, 0, dev));
  CK(cuModuleLoadData(&mod, image)); CK(cuModuleGetFunction(&fn, mod, "k"));
  CK(cuMemAlloc(&d, bytes));
  uint64_t count[24][NC]; memset(count, 0, sizeof count);
  int shown = 0;
  uint64_t stride = chunk * 2;
  for (uint64_t base = 0; base < ((uint64_t)1 << 32); base += chunk) {
    uint32_t b32 = (uint32_t)base; void *args[3] = {&d, &b32, &stride};
    CK(cuLaunchKernel(fn, chunk / 256, 1, 1, 256, 1, 1, 0, 0, args, 0));
    CK(cuCtxSynchronize()); CK(cuMemcpyDtoH(buf, d, bytes));
    uint64_t local[24][NC]; memset(local, 0, sizeof local);
    #pragma omp parallel
    {
      uint64_t c[24][NC]; memset(c, 0, sizeof c);
      #pragma omp for schedule(static)
      for (size_t i = 0; i < chunk; i++) {
        uint32_t n = (uint32_t)base + (uint32_t)i;
        uint32_t ea[2] = {n >> 16, (n & 0xffff) ^ 0x8000};
        uint32_t eb[2] = {n & 0xffff, ((n >> 16) + (n & 0xffff)) & 0xffff};
        for (int fi = 0; fi < 24; fi++) {
          const Form *fm = &forms[fi];
          Fmt f = fm->brain ? BF16 : F16;
          uint32_t got;
          if (!fm->packed) { uint16_t v; memcpy(&v, buf + fi * stride + 2 * i, 2); got = v; }
          else { uint32_t v; memcpy(&v, buf + 12 * stride + (fi - 12) * 2 * stride + 4 * i, 4); got = v; }
          int ok = 1;
          for (int el = 0; el < (fm->packed ? 2 : 1); el++) {
            uint32_t want = ref_max(f, fm->ftz, fm->nan, fm->xs, ea[el], eb[el]);
            uint32_t g = (got >> (16 * el)) & 0xffff;
            if (fm->packed && fm->xs && !fm->nan && is_nan(f, ea[el]) && !is_nan(f, eb[el])) {
              uint32_t sbit = 1u << (f.e + f.m), plus = eb[el] & ~sbit;
              if (fm->ftz && is_sub(f, plus)) plus = 0;
              c[fi][LIT]++;
              if (g == plus && g != want) c[fi][LITPLUS]++;
            }
            if (want == ANY_NAN) {
              if (!is_nan(f, g)) ok = 0;
              else {
                c[fi][is_nan(f, ea[el]) && is_nan(f, eb[el]) ? NAN2 : NAN1]++;
                if (g != 0x7fff) c[fi][NOT7FFF]++;
              }
            } else if (g != want) ok = 0;
          }
          c[fi][ok ? OK : BAD]++;
          if (!ok) {
            #pragma omp critical
            if (shown < 40) {
              shown++;
              printf("NOT ALLOWED  %s a = %#06x, b = %#06x (element 1: %#06x, %#06x): the device gives %#x\n",
                     fm->name, ea[0], eb[0], ea[1], eb[1], got);
            }
          }
        }
      }
      #pragma omp critical
      for (int x = 0; x < 24; x++) for (int y = 0; y < NC; y++) local[x][y] += c[x][y];
    }
    for (int x = 0; x < 24; x++) for (int y = 0; y < NC; y++) count[x][y] += local[x][y];
  }
  int fail = 0;
  for (int fi = 0; fi < 24; fi++) {
    printf("%s  %-28s %llu of %llu results allowed; NaN elements: %llu of two NaNs, %llu of one NaN with .NaN, %llu of them not 0x7fff",
           count[fi][BAD] ? "FAIL" : "ok  ", forms[fi].name, (unsigned long long)count[fi][OK],
           (unsigned long long)(count[fi][OK] + count[fi][BAD]), (unsigned long long)count[fi][NAN2],
           (unsigned long long)count[fi][NAN1], (unsigned long long)count[fi][NOT7FFF]);
    if (count[fi][LIT])
      printf("; fA a NaN and fB a number: %llu elements, %llu of them as the literal packed line only",
             (unsigned long long)count[fi][LIT], (unsigned long long)count[fi][LITPLUS]);
    printf("\n");
    if (count[fi][BAD]) fail = 1;
  }
  return fail;
}
