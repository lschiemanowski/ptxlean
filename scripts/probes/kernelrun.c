// kernelrun IMAGE ENTRY HEXBYTES SIZE [ARG...]
// Loads a module (PTX text, or what ptxas made of it), allocates a device buffer of SIZE
// bytes initialised with HEXBYTES (rest zero), launches ENTRY with one thread, and prints
// the buffer afterwards, lowest address first, 16 bytes per line.
// The arguments of the kernel, in the order of its parameters:
//   p:OFF    the address of the buffer plus OFF, as 64 bits
//   u32:V    the 32-bit value V
//   u64:V    the 64-bit value V
// Exit code 4: the driver does not accept the module. 3: it refuses the launch. Other
// failures (no device, no driver, a launch that fails) exit with 1.
#include <cuda.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define CK(x) do { CUresult r_ = (x); if (r_ != CUDA_SUCCESS) { const char *s_; cuGetErrorString(r_, &s_); \
  fprintf(stderr, "error %d (%s) at %s\n", (int)r_, s_ ? s_ : "?", #x); exit(1); } } while (0)
#define MAXARGS 16
int main(int argc, char **argv) {
  if (argc < 5 || argc - 5 > MAXARGS) { fprintf(stderr, "usage\n"); return 2; }
  FILE *f = fopen(argv[1], "rb"); if (!f) { perror("open"); return 2; }
  static char src[1 << 22]; size_t n = fread(src, 1, sizeof src - 1, f); src[n] = 0; fclose(f);
  size_t size = strtoul(argv[4], 0, 0);
  unsigned char *buf = calloc(size + 1, 1);
  const char *hex = argv[3]; size_t hl = strlen(hex);
  for (size_t i = 0; i + 1 < hl && i / 2 < size; i += 2) { unsigned v; sscanf(hex + i, "%2x", &v); buf[i / 2] = (unsigned char)v; }
  CUdevice dev; CUcontext ctx; CUmodule mod; CUfunction fn; CUdeviceptr d;
  CK(cuInit(0)); CK(cuDeviceGet(&dev, 0)); CK(cuCtxCreate(&ctx, NULL, 0, dev));
  static char log[8192]; CUjit_option opts[2] = {CU_JIT_ERROR_LOG_BUFFER, CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES};
  void *vals[2] = {log, (void *)(size_t)sizeof log};
  CUresult r = cuModuleLoadDataEx(&mod, src, 2, opts, vals);
  if (r != CUDA_SUCCESS) { fprintf(stderr, "load failed (%d): %s\n", (int)r, log); return 4; }
  CK(cuModuleGetFunction(&fn, mod, argv[2]));
  CK(cuMemAlloc(&d, size ? size : 1)); CK(cuMemcpyHtoD(d, buf, size));
  static uint64_t v64[MAXARGS]; static uint32_t v32[MAXARGS]; void *args[MAXARGS];
  int nargs = argc - 5;
  for (int i = 0; i < nargs; i++) {
    const char *a = argv[5 + i];
    if (!strncmp(a, "p:", 2)) { v64[i] = (uint64_t)d + strtoull(a + 2, 0, 0); args[i] = &v64[i]; }
    else if (!strncmp(a, "u64:", 4)) { v64[i] = strtoull(a + 4, 0, 0); args[i] = &v64[i]; }
    else if (!strncmp(a, "u32:", 4)) { v32[i] = (uint32_t)strtoul(a + 4, 0, 0); args[i] = &v32[i]; }
    else { fprintf(stderr, "not an argument: %s\n", a); return 2; }
  }
  r = cuLaunchKernel(fn, 1, 1, 1, 1, 1, 1, 0, 0, args, 0);
  if (r != CUDA_SUCCESS) { printf("refused %d\n", (int)r); return 3; }
  CK(cuCtxSynchronize());
  CK(cuMemcpyDtoH(buf, d, size));
  for (size_t i = 0; i < size; i++) printf("%02x%s", buf[i], (i % 16 == 15 || i + 1 == size) ? "\n" : " ");
  cuMemFree(d); cuModuleUnload(mod); cuCtxDestroy(ctx); return 0;
}
