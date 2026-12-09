// mul-half-exhaustive: half-precision `mul` (PTX ISA 9.7.4.3) on the local GPU for every one
// of the 2^32 pairs of 16-bit operands, each result tested on the host against a reference
// of its own, written here from the text of the section and not from the model.
//
// The forms: the ten scalar ones, `mul{.rn}{.ftz}{.sat}.f16` and `mul{.rn}.bf16`, and the ten
// packed ones, `mul{.rn}{.ftz}{.sat}.f16x2` and `mul{.rn}.bf16x2`. Thread `i` of a launch
// takes the pair `n = base + i`: `a = n >> 16`, `b = n & 0xffff`. A scalar form multiplies `a`
// and `b`. A packed form has `(a, b)` in element 0 and `(b ^ 0x8000, a + b mod 2^16)` in
// element 1; that map of pairs is one to one, so over the run each element sees every pair,
// each time beside another pair in the other element.
//
// **The reference.** An element is decoded into a double (a 16-bit number of either format
// is one exactly), the two are multiplied in double precision by the host (IEEE 754
// binary64, to nearest), and the product is rounded once to the format, to nearest, a tie to
// the even neighbour, by `round_to` below (integer arithmetic on the bits of the double;
// beyond the largest number an infinity; a zero, an infinity and a NaN as the host's product
// gives them: the sign of a zero or an infinity is the exclusive or of the signs, zero times
// an infinity is a NaN). The product of two binary16 numbers is exact in double precision
// (22 significant bits, exponents from -48 to 32), and so is that of two `.bf16` numbers (16
// significant bits, exponents from -266 to 256, all normal in double precision). `round_to`
// is checked against the host's conversion of a double to `_Float16` (GCC's, to nearest) on
// the products of every pair of binary16 numbers: the first line printed.
//
// From the section: `.ftz` "flushes subnormal inputs and results to sign-preserving zero":
// an input below the smallest normal number is a zero of its sign. For a result there are
// three readings, which differ only for exact products just below the smallest normal
// number: a result is flushed if it is below the smallest normal number after rounding with
// no bound on the exponent (IEEE 754's tininess after rounding, the reading of `roundFtz` in
// the model and of single-precision `mul`), or if the exact product is below it (before
// rounding), or if the result rounded in the format is subnormal. The reference takes the
// first; the program counts, for each `.ftz` form, the elements on which the three readings
// do not all agree, and which of them the device gave there. `.sat` "clamps the result to
// [0.0, 1.0]. NaN results are flushed to +0.0f": a NaN, `-0` and every negative result give
// `+0`, a result above 1 gives 1; with `.ftz` the result is flushed first. A NaN result is
// "an unspecified NaN" (9.7.4): any NaN of the format is allowed; the program counts which
// the device gave.
//
// The module is assembled by `ptxas -O0 -arch=sm_120` (the toolchain the model is of), and
// the driver loads the assembled image.
//
// Prints for each form the number of results that are allowed, of those that are a NaN, of
// NaN results other than `0x7fff`, the elements at the boundary of `.ftz` with the reading
// the device followed, and the first results that are not allowed. Exit status 0 if every
// result is allowed.
//
// Observed on an RTX 5090 (target sm_120, PTX ISA 9.2, CUDA 13.2, `ptxas -O0`), 2026-12-09, in
// 9 minutes (with other work on the host): `round_to` agrees with `_Float16` on all
// 4,030,980,092 products that are not a NaN; each of the 20 forms gives an allowed result for
// each of the 4,294,967,296 pairs. NaN elements: 263,987,204 for `mul.f16` and `mul.rn.f16`
// (the pairs with a NaN operand, and zero times infinity), 263,995,388 with `.ftz` (a
// subnormal number times infinity besides), twice that for the `.f16x2` forms (both
// elements), 33,227,780 for `.bf16` and 66,455,560 for `.bf16x2`; none with `.sat`. Every NaN
// element is `0x7fff`. At the boundary of `.ftz`: the count is of the elements on which the
// results of the form under the three readings, compared as bits after `.sat` where the form
// has it, are not all the same, and the device gives the first reading's result on every one:
//   `mul.ftz.f16`, `mul.rn.ftz.f16`            40,936 each (the result before rounding is the
//                                              same on 19,376, in the format on 21,560);
//   `mul.ftz.sat.f16`, `mul.rn.ftz.sat.f16`    20,468 each (9,688; 10,780): a negative product
//                                              is `+0` after `.sat` whether it was flushed or not;
//   `mul.ftz.f16x2`, `mul.rn.ftz.f16x2`        81,872 each (38,752; 43,120), both elements;
//   `mul.ftz.sat.f16x2`, `mul.rn.ftz.sat.f16x2` 40,936 each (19,376; 21,560).
//
//   gcc -O2 -fopenmp -o mul-half-exhaustive mul-half-exhaustive.c -I$CUDA_HOME/include -lcuda
//   scripts/gpu.sh ./mul-half-exhaustive
#include <cuda.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#define CK(x) do { CUresult r_ = (x); if (r_ != CUDA_SUCCESS) { const char *s_; cuGetErrorString(r_, &s_); \
  fprintf(stderr, "error %d (%s) at %s\n", (int)r_, s_ ? s_ : "?", #x); exit(1); } } while (0)

// The forms, in the order the kernel stores them: (type, rn, ftz, sat).
typedef struct { const char *name; int packed, brain, ftz, sat; } Form;
static const Form forms[20] = {
  {"mul.f16", 0, 0, 0, 0}, {"mul.sat.f16", 0, 0, 0, 1}, {"mul.ftz.f16", 0, 0, 1, 0},
  {"mul.ftz.sat.f16", 0, 0, 1, 1}, {"mul.rn.f16", 0, 0, 0, 0}, {"mul.rn.sat.f16", 0, 0, 0, 1},
  {"mul.rn.ftz.f16", 0, 0, 1, 0}, {"mul.rn.ftz.sat.f16", 0, 0, 1, 1}, {"mul.bf16", 0, 1, 0, 0},
  {"mul.rn.bf16", 0, 1, 0, 0},
  {"mul.f16x2", 1, 0, 0, 0}, {"mul.sat.f16x2", 1, 0, 0, 1}, {"mul.ftz.f16x2", 1, 0, 1, 0},
  {"mul.ftz.sat.f16x2", 1, 0, 1, 1}, {"mul.rn.f16x2", 1, 0, 0, 0}, {"mul.rn.sat.f16x2", 1, 0, 0, 1},
  {"mul.rn.ftz.f16x2", 1, 0, 1, 0}, {"mul.rn.ftz.sat.f16x2", 1, 0, 1, 1}, {"mul.bf16x2", 1, 1, 0, 0},
  {"mul.rn.bf16x2", 1, 1, 0, 0}};

#define MODS(t) \
  "  mul." t " %r, %A, %B; ST\n  mul.sat." t " %r, %A, %B; ST\n  mul.ftz." t " %r, %A, %B; ST\n" \
  "  mul.ftz.sat." t " %r, %A, %B; ST\n  mul.rn." t " %r, %A, %B; ST\n  mul.rn.sat." t " %r, %A, %B; ST\n" \
  "  mul.rn.ftz." t " %r, %A, %B; ST\n  mul.rn.ftz.sat." t " %r, %A, %B; ST\n"

// The kernel, with `ST` for the store of the next result and `%A`, `%B` for the operands;
// filled in by `source`.
static const char *body =
  ".version 9.2\n.target sm_120\n.address_size 64\n"
  ".visible .entry k(.param .u64 pbuf, .param .u32 pbase, .param .u64 pstride)\n{\n"
  "  .reg .u64 %p, %o, %s; .reg .u32 %base, %i, %c, %t, %n, %ua, %ub, %ua1, %ub1;\n"
  "  .reg .b16 %a, %b, %a1, %b1, %r; .reg .b32 %pa, %pb, %R;\n"
  "  ld.param.u64 %p, [pbuf]; ld.param.u32 %base, [pbase]; ld.param.u64 %s, [pstride];\n"
  "  mov.u32 %c, %ctaid.x; mov.u32 %n, %ntid.x; mov.u32 %t, %tid.x;\n"
  "  mad.lo.u32 %i, %c, %n, %t;\n"
  "  cvt.u64.u32 %o, %i; shl.b64 %o, %o, 1; add.u64 %p, %p, %o;\n"
  "  add.u32 %i, %i, %base; shr.u32 %ua, %i, 16; and.b32 %ub, %i, 65535;\n"
  "  xor.b32 %ua1, %ub, 32768; add.u32 %ub1, %ua, %ub; and.b32 %ub1, %ub1, 65535;\n"
  "  cvt.u16.u32 %a, %ua; cvt.u16.u32 %b, %ub; cvt.u16.u32 %a1, %ua1; cvt.u16.u32 %b1, %ub1;\n"
  "  mov.b32 %pa, {%a, %a1}; mov.b32 %pb, {%b, %b1};\n"
  "SCALAR"
  "  mul.bf16 %r, %a, %b; st.global.b16 [%p], %r; add.u64 %p, %p, %s;\n"
  "  mul.rn.bf16 %r, %a, %b; st.global.b16 [%p], %r; add.u64 %p, %p, %s;\n"
  "  add.u64 %p, %p, %o;\n"
  "PACKED"
  "  mul.bf16x2 %R, %pa, %pb; st.global.b32 [%p], %R; add.u64 %p, %p, %s; add.u64 %p, %p, %s;\n"
  "  mul.rn.bf16x2 %R, %pa, %pb; st.global.b32 [%p], %R;\n"
  "  ret;\n}\n";

// Replace each occurrence of `from` in `s` by `to`, into a new string.
static char *subst(const char *s, const char *from, const char *to) {
  size_t n = 0, lf = strlen(from), lt = strlen(to);
  for (const char *q = s; (q = strstr(q, from)); q += lf) n++;
  char *out = malloc(strlen(s) + n * lt + 1), *w = out;
  for (const char *q = s;;) {
    const char *h = strstr(q, from);
    if (!h) { strcpy(w, q); break; }
    memcpy(w, q, h - q); w += h - q; memcpy(w, to, lt); w += lt; q = h + lf;
  }
  return out;
}

// The module: results of a scalar form at `buf + form * stride + 2 * i`, of a packed form at
// `buf + 10 * stride + (form - 10) * 2 * stride + 4 * i`.
static char *source(void) {
  char *s = subst(MODS("f16"), "%A", "%a");
  char *t = subst(s, "%B", "%b"); free(s);
  s = subst(t, "ST", "st.global.b16 [%p], %r; add.u64 %p, %p, %s;"); free(t);
  char *k = subst(body, "SCALAR", s); free(s);
  s = subst(MODS("f16x2"), "%A", "%pa");
  t = subst(s, "%B", "%pb"); free(s);
  s = subst(t, "%r", "%R"); free(t);
  t = subst(s, "ST", "st.global.b32 [%p], %R; add.u64 %p, %p, %s; add.u64 %p, %p, %s;"); free(s);
  char *out = subst(k, "PACKED", t); free(k); free(t);
  return out;
}

// --- The formats ---------------------------------------------------------------------------

typedef struct { int e, m; } Fmt;
static const Fmt F16 = {5, 10}, BF16 = {8, 7};

static int is_nan(Fmt f, uint32_t w) {
  return ((w >> f.m) & ((1u << f.e) - 1)) == (1u << f.e) - 1 && (w & ((1u << f.m) - 1));
}

static double to_double(Fmt f, uint32_t w) {
  int bias = (1 << (f.e - 1)) - 1;
  uint32_t ex = (w >> f.m) & ((1u << f.e) - 1), fr = w & ((1u << f.m) - 1);
  double v;
  if (ex == (1u << f.e) - 1) v = fr ? __builtin_nan("") : __builtin_inf();
  else if (ex == 0) v = __builtin_ldexp((double)fr, 1 - bias - f.m);
  else v = __builtin_ldexp((double)((1u << f.m) | fr), (int)ex - bias - f.m);
  return (w >> (f.e + f.m)) & 1 ? -v : v;
}

static int is_sub(Fmt f, uint32_t w) { return ((w >> f.m) & ((1u << f.e) - 1)) == 0 && (w & ((1u << f.m) - 1)); }

// A double rounded once to the format, to nearest, a tie to even: the bits. A NaN gives
// `0xffffffff` (no bits: any NaN is allowed).
static uint32_t round_to(Fmt f, double d) {
  uint64_t u; memcpy(&u, &d, 8);
  uint32_t sign = (uint32_t)(u >> 63) << (f.e + f.m);
  uint32_t inf = ((1u << f.e) - 1) << f.m;
  int dex = (int)((u >> 52) & 0x7ff);
  uint64_t frac = u & ((1ull << 52) - 1);
  if (dex == 0x7ff) return frac ? 0xffffffffu : sign | inf;
  if (dex == 0 && frac == 0) return sign;
  // |d| = M * 2^(E - 52), M with 53 bits (no double here is subnormal: the smallest product
  // is 2^-266).
  if (dex == 0) { fprintf(stderr, "a subnormal double\n"); exit(2); }
  uint64_t M = frac | (1ull << 52);
  int E = dex - 1023;
  int bias = (1 << (f.e - 1)) - 1, emin = 1 - bias, emax = bias;
  int ex = E < emin ? emin : E;
  int s = 52 - E + (ex - f.m);              // |d| / 2^(ex - m) = M / 2^s
  uint64_t k;
  if (s <= 0) k = M << -s;
  else if (s > 60) k = 0;
  else {
    uint64_t lo = M >> s, rem = M & ((1ull << s) - 1), half = 1ull << (s - 1);
    k = lo + ((rem > half || (rem == half && (lo & 1))) ? 1 : 0);
  }
  if (k == 0) return sign;
  if (k >= (2ull << f.m)) { k >>= 1; ex += 1; }   // a carry into the next binade (k was 2^(m+1))
  if (k < (1ull << f.m)) return sign | (uint32_t)k;  // subnormal
  if (ex > emax) return sign | inf;
  return sign | ((uint32_t)(ex + bias) << f.m) | (uint32_t)(k - (1ull << f.m));
}

// Whether a product that is not zero, a NaN or an infinity is "tiny" for `.ftz`, in each of
// the three readings: 0 after rounding with no bound on the exponent, 1 before rounding, 2
// after rounding in the format.
static int tiny(Fmt f, double d, int reading) {
  int bias = (1 << (f.e - 1)) - 1, emin = 1 - bias;
  if (reading == 1) return __builtin_fabs(d) < __builtin_ldexp(1.0, emin);
  if (reading == 2) {
    uint32_t r = round_to(f, d) & ((1u << (f.e + f.m)) - 1);
    return (r >> f.m) == 0;                 // a zero or a subnormal number
  }
  uint64_t u; memcpy(&u, &d, 8);
  int E = (int)((u >> 52) & 0x7ff) - 1023;
  uint64_t M = (u & ((1ull << 52) - 1)) | (1ull << 52);
  int s = 52 - f.m;                         // keep m + 1 bits
  uint64_t lo = M >> s, rem = M & ((1ull << s) - 1), half = 1ull << (s - 1);
  uint64_t k = lo + ((rem > half || (rem == half && (lo & 1))) ? 1 : 0);
  if (k == (2ull << f.m)) E += 1;
  return E < emin;
}

// What the section allows for one element, `.ftz` on results in the given reading: the bits,
// or `0xffffffff` for any NaN.
static uint32_t ref_mul(Fmt f, int ftz, int sat, uint32_t a, uint32_t b, int reading) {
  uint32_t sbit = 1u << (f.e + f.m);
  if (ftz && is_sub(f, a)) a &= sbit;
  if (ftz && is_sub(f, b)) b &= sbit;
  double d = to_double(f, a) * to_double(f, b);
  uint32_t r = round_to(f, d);
  if (ftz && d == d && d != 0 && !__builtin_isinf(d) && tiny(f, d, reading)) r = d < 0 ? sbit : 0;
  if (sat) {
    if (r == 0xffffffffu || (r & sbit)) r = 0;
    else if (to_double(f, r) > 1.0) r = f.e == 5 ? 0x3c00 : 0x3f80;
  }
  return r;
}

static void *assemble(const char *ptx) {
  const char *cuda = getenv("CUDA_HOME") ? getenv("CUDA_HOME") : "/usr/local/cuda";
  const char *tmp = getenv("TMPDIR") ? getenv("TMPDIR") : "/tmp";
  char dir[512], src[600], img[600], cmd[2048];
  snprintf(dir, sizeof dir, "%s/mul-half-exhaustive-XXXXXX", tmp);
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

int main(int argc, char **argv) {
  if (argc > 1 && !strcmp(argv[1], "--ptx")) { fputs(source(), stdout); return 0; }
  CUdevice dev; CUcontext ctx; CUmodule mod; CUfunction fn; CUdeviceptr d;
  void *image = assemble(source());
  const size_t chunk = (size_t)1 << 22;
  const size_t bytes = chunk * (10 * 2 + 10 * 4);
  uint8_t *buf = malloc(bytes);
  CK(cuInit(0)); CK(cuDeviceGet(&dev, 0)); CK(cuCtxCreate(&ctx, NULL, 0, dev));
  CK(cuModuleLoadData(&mod, image)); CK(cuModuleGetFunction(&fn, mod, "k"));
  CK(cuMemAlloc(&d, bytes));
  // [form][0 allowed, 1 not allowed, 2 allowed NaN elements, 3 NaN elements not 0x7fff,
  //  4 elements where the readings of `.ftz` differ, 5, 6, 7 of those the device gave as the
  //  reading 0, 1, 2 gives]
  uint64_t count[20][8]; memset(count, 0, sizeof count);
  uint64_t checked = 0, roundbad = 0;
  int shown = 0;
  uint64_t stride = chunk * 2;
  for (uint64_t base = 0; base < ((uint64_t)1 << 32); base += chunk) {
    uint32_t b32 = (uint32_t)base; void *args[3] = {&d, &b32, &stride};
    CK(cuLaunchKernel(fn, chunk / 256, 1, 1, 256, 1, 1, 0, 0, args, 0));
    CK(cuCtxSynchronize()); CK(cuMemcpyDtoH(buf, d, bytes));
    uint64_t local[20][8]; memset(local, 0, sizeof local);
    uint64_t lchecked = 0, lbad = 0;
    #pragma omp parallel
    {
      uint64_t c[20][8]; memset(c, 0, sizeof c);
      uint64_t ch = 0, bad = 0;
      #pragma omp for schedule(static)
      for (size_t i = 0; i < chunk; i++) {
        uint32_t n = (uint32_t)base + (uint32_t)i;
        uint32_t ea[2] = {n >> 16, (n & 0xffff) ^ 0x8000};
        uint32_t eb[2] = {n & 0xffff, ((n >> 16) + (n & 0xffff)) & 0xffff};
        // The check of `round_to` against the host's conversion to `_Float16`.
        double prod = to_double(F16, ea[0]) * to_double(F16, eb[0]);
        if (prod == prod) {
          _Float16 h = (_Float16)prod; uint16_t hb; memcpy(&hb, &h, 2);
          ch++; if (hb != round_to(F16, prod)) bad++;
        }
        for (int fi = 0; fi < 20; fi++) {
          const Form *fm = &forms[fi];
          Fmt f = fm->brain ? BF16 : F16;
          uint32_t got;
          if (!fm->packed) { uint16_t v; memcpy(&v, buf + fi * stride + 2 * i, 2); got = v; }
          else { uint32_t v; memcpy(&v, buf + 10 * stride + (fi - 10) * 2 * stride + 4 * i, 4); got = v; }
          int ok = 1;
          for (int el = 0; el < (fm->packed ? 2 : 1); el++) {
            uint32_t want = ref_mul(f, fm->ftz, fm->sat, ea[el], eb[el], 0);
            uint32_t g = (got >> (16 * el)) & 0xffff;
            if (fm->ftz) {
              uint32_t w1 = ref_mul(f, 1, fm->sat, ea[el], eb[el], 1), w2 = ref_mul(f, 1, fm->sat, ea[el], eb[el], 2);
              if (w1 != want || w2 != want) {
                c[fi][4]++;
                if (g == want) c[fi][5]++;
                if (g == w1) c[fi][6]++;
                if (g == w2) c[fi][7]++;
              }
            }
            if (want == 0xffffffffu) {
              if (!is_nan(f, g)) ok = 0;
              else { c[fi][2]++; if (g != 0x7fff) c[fi][3]++; }
            } else if (g != want) ok = 0;
          }
          c[fi][ok ? 0 : 1]++;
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
      {
        for (int x = 0; x < 20; x++) for (int y = 0; y < 8; y++) local[x][y] += c[x][y];
        lchecked += ch; lbad += bad;
      }
    }
    for (int x = 0; x < 20; x++) for (int y = 0; y < 8; y++) count[x][y] += local[x][y];
    checked += lchecked; roundbad += lbad;
  }
  printf("%s  round_to agrees with the host's conversion to _Float16 on %llu of %llu products of two binary16 numbers that are not a NaN\n",
         roundbad ? "FAIL" : "ok  ", (unsigned long long)(checked - roundbad), (unsigned long long)checked);
  int fail = roundbad != 0;
  for (int fi = 0; fi < 20; fi++) {
    printf("%s  %-22s %llu of %llu results allowed; %llu NaN elements, %llu of them not 0x7fff",
           count[fi][1] ? "FAIL" : "ok  ", forms[fi].name, (unsigned long long)count[fi][0],
           (unsigned long long)(count[fi][0] + count[fi][1]), (unsigned long long)count[fi][2],
           (unsigned long long)count[fi][3]);
    if (forms[fi].ftz)
      printf("; %llu elements at the boundary of .ftz, where the device gave the result after rounding with no bound on the exponent for %llu, before rounding for %llu, after rounding in the format for %llu",
             (unsigned long long)count[fi][4], (unsigned long long)count[fi][5],
             (unsigned long long)count[fi][6], (unsigned long long)count[fi][7]);
    printf("\n");
    if (count[fi][1]) fail = 1;
  }
  return fail;
}
