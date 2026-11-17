// ptxrun FILE.ptx ENTRY HEXBYTES [SIZE]
// Loads the PTX module, allocates a device buffer of SIZE bytes (default 64) initialised with
// HEXBYTES (rest zero; "@path" reads the hex text from a file), launches ENTRY(buf) with one
// thread, and prints the buffer afterwards, lowest address first, 16 bytes per line.
#include <cuda.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define CK(x) do { CUresult r_ = (x); if (r_ != CUDA_SUCCESS) { const char *s_; cuGetErrorString(r_, &s_); \
  fprintf(stderr, "error %d (%s) at %s\n", (int)r_, s_ ? s_ : "?", #x); exit(1); } } while (0)
int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage\n"); return 2; }
  FILE *f = fopen(argv[1], "rb"); if (!f) { perror("open"); return 2; }
  static char src[1 << 20]; size_t n = fread(src, 1, sizeof src - 1, f); src[n] = 0; fclose(f);
  size_t size = argc > 4 ? strtoul(argv[4], 0, 0) : 64;
  unsigned char *buf = calloc(size + 1, 1);
  char *hex = argv[3];
  if (hex[0] == '@') { FILE *h = fopen(hex + 1, "rb"); if (!h) { perror("open"); return 2; }
    hex = malloc(2 * size + 2); size_t m = 0; int ch;
    while ((ch = fgetc(h)) != EOF && m < 2 * size) if (ch > ' ') hex[m++] = (char)ch;
    hex[m] = 0; fclose(h); }
  size_t hl = strlen(hex);
  for (size_t i = 0; i + 1 < hl && i / 2 < size; i += 2) { unsigned v; sscanf(hex + i, "%2x", &v); buf[i / 2] = (unsigned char)v; }
  CUdevice dev; CUcontext ctx; CUmodule mod; CUfunction fn; CUdeviceptr d;
  CK(cuInit(0)); CK(cuDeviceGet(&dev, 0)); CK(cuCtxCreate(&ctx, NULL, 0, dev));
  static char log[8192]; CUjit_option opts[2] = {CU_JIT_ERROR_LOG_BUFFER, CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES};
  void *vals[2] = {log, (void *)(size_t)sizeof log};
  CUresult r = cuModuleLoadDataEx(&mod, src, 2, opts, vals);
  if (r != CUDA_SUCCESS) { fprintf(stderr, "load failed (%d): %s\n", (int)r, log); return 1; }
  CK(cuModuleGetFunction(&fn, mod, argv[2]));
  CK(cuMemAlloc(&d, size)); CK(cuMemcpyHtoD(d, buf, size));
  void *args[1] = {&d};
  CK(cuLaunchKernel(fn, 1, 1, 1, 1, 1, 1, 0, 0, args, 0)); CK(cuCtxSynchronize());
  CK(cuMemcpyDtoH(buf, d, size));
  for (size_t i = 0; i < size; i++) printf("%02x%s", buf[i], (i % 16 == 15 || i + 1 == size) ? "\n" : " ");
  cuMemFree(d); cuModuleUnload(mod); cuCtxDestroy(ctx); return 0;
}
