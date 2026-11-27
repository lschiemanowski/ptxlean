// ptxrun FILE.ptx ENTRY HEXBYTES [SIZE [GX GY GZ BX BY BZ [CX CY CZ [SMEM [LAUNCHES]]]]]
// Loads the PTX module, allocates a device buffer of SIZE bytes (default 64) initialised with
// HEXBYTES (rest zero; "@path" reads the hex text from a file), launches ENTRY(buf), and
// prints the buffer afterwards, lowest address first, 16 bytes per line.
// The launch has a grid of GX by GY by GZ CTAs of BX by BY BZ threads (default: one thread),
// cluster dimensions CX by CY by CZ if given and CX is not 0, and SMEM bytes of dynamic
// shared memory. The kernel is launched LAUNCHES times (default 1), one launch after the
// other, without reloading the module. If the driver refuses the launch, prints "refused N"
// with its error code and exits with status 3.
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
  // Exit code 4: the driver does not accept the module. Other failures (no device, no
  // driver, a launch that fails) exit with 1, a refused launch with 3.
  if (r != CUDA_SUCCESS) { fprintf(stderr, "load failed (%d): %s\n", (int)r, log); return 4; }
  CK(cuModuleGetFunction(&fn, mod, argv[2]));
  CK(cuMemAlloc(&d, size)); CK(cuMemcpyHtoD(d, buf, size));
  void *args[1] = {&d};
  unsigned dim[11] = {1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1};
  for (int i = 0; i < 11 && 5 + i < argc; i++) dim[i] = (unsigned)strtoul(argv[5 + i], 0, 0);
  CUlaunchConfig cfg; memset(&cfg, 0, sizeof cfg);
  cfg.gridDimX = dim[0]; cfg.gridDimY = dim[1]; cfg.gridDimZ = dim[2];
  cfg.blockDimX = dim[3]; cfg.blockDimY = dim[4]; cfg.blockDimZ = dim[5];
  cfg.sharedMemBytes = dim[9];
  CUlaunchAttribute at; memset(&at, 0, sizeof at);
  if (dim[6]) {
    at.id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
    at.value.clusterDim.x = dim[6]; at.value.clusterDim.y = dim[7]; at.value.clusterDim.z = dim[8];
    cfg.attrs = &at; cfg.numAttrs = 1;
  }
  for (unsigned i = 0; i < dim[10]; i++) {
    r = cuLaunchKernelEx(&cfg, fn, args, 0);
    if (r != CUDA_SUCCESS) { printf("refused %d\n", (int)r); return 3; }
    CK(cuCtxSynchronize());
  }
  CK(cuMemcpyDtoH(buf, d, size));
  for (size_t i = 0; i < size; i++) printf("%02x%s", buf[i], (i % 16 == 15 || i + 1 == size) ? "\n" : " ");
  cuMemFree(d); cuModuleUnload(mod); cuCtxDestroy(ctx); return 0;
}
