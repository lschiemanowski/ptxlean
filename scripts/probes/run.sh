#!/usr/bin/env bash
# Runs the probes that need the GPU and compares the result with what was observed on an
# RTX 5090 (sm_120, driver 610.57.04, CUDA 13.2): on 2026-11-17 for the first five, on
# 2026-11-21 for the four on initializers and addresses, on 2026-11-24 for those on call
# frames, positions, clusters, global memory and the size of shared memory. Each kernel gets a 64-byte buffer; the output is that
# buffer afterwards, lowest address first. A probe runs with one thread unless the
# dimensions of the launch are given.
#
# At the end, launch.sh checks which launches the driver refuses.
#
# What the expected bytes mean is explained next to each instruction in the .ptx files and
# summarised in docs/design.md, section 12.
set -euo pipefail
cd "$(dirname "$0")"
CUDA="${CUDA_HOME:-/usr/local/cuda}"
bin="$(mktemp -d)/ptxrun"
gcc -O1 -o "$bin" ptxrun.c -I"$CUDA/include" -lcuda

fail=0
# check NAME INIT-HEX EXPECTED-FIRST-BYTES [GX GY GZ BX BY BZ [CX CY CZ [SMEM [LAUNCHES]]]]
# The launch: a grid of GX by GY by GZ CTAs of BX by BY by BZ threads, in clusters of
# CX by CY by CZ CTAs (none if CX is 0), with SMEM bytes of dynamic shared memory, done
# LAUNCHES times.
check() {
  local got; got="$("$bin" "$1.ptx" k "$2" 64 "${@:4}" | tr '\n' ' ' | sed 's/  */ /g')"
  local name="$(basename "$1")${4:+ (${*:4})}"
  if [[ "$got" == "$3"* ]]; then echo "ok    $name"; else echo "FAIL  $name"; echo "  got:      $got"; echo "  expected: $3"; fail=1; fi
}

check byte-order 0102030405060708 \
  "01 02 03 04 05 06 07 08 00 00 00 00 00 00 00 00 04 01 08 01 04 00 00 00 00 00 00 00 00 00 00 00 dd cc bb aa 00 00 00 00 88 77 66 55 44 33 22 11"
check vectors 0102030405060708090a0b0c0d0e0f10 \
  "01 02 03 04 05 06 07 08 09 0a 0b 0c 0d 0e 0f 10 01 05 09 0d 01 05 09 0d 01 10 01 09 01 09 00 00 01 00 00 00 02 00 00 00 03 00 00 00 04 00 00 00 01 11 11 11 11 11 11 11 02 22 22 22 22 22 22 22"
check packed 00000000000000000000000000000000003c0040 \
  "00 00 00 01 00 42 00 47 00 40 00 3c 40 38 00 00 00 3c 00 40 00 40 00 42"
check subbyte 00 \
  "00 03 00 02 10 28 00 00 a4"
check label-scope 00 \
  "03 00 00 00"
# What an initializer stores, and where variables and windows are (docs/design.md, 6.3, 7.2).
check initializers 00 \
  "01 01 01 01 01 01 01 01 01 00 00 00 06 00 00 00 05 00 00 00 01 00 00 00 02 00 00 00 03 00 00 00 00 00 00 00 00 00 00 00"
check address-width 00 \
  "01 00 01 01 01 01"
check shared-extern 00 \
  "01 01 01 01 01"
check param-window 00 \
  "01 01 00 00 00 00 01 01 01 01 01 01"
# Where the variables of a call are, and registers by component (docs/design.md, 7.1).
check frames 00 \
  "01 01 01 01 01 01 00 00 11 11 11 11 22 22 22 22"
# Lanes, warps and clusters from the thread and CTA index (docs/design.md, 7.1): every
# counter is the number of threads. One CTA of 5 by 7 by 3 threads; then 6 by 4 CTAs of 33
# threads in clusters of 3 by 2, with 300 bytes of dynamic shared memory.
check ids 00 \
  "69 00 00 00 69 00 00 00 69 00 00 00 69 00 00 00 69 00 00 00 69 00 00 00 69 00 00 00 00 00 00 00 69 00 00 00 20 00 00 00 00 00 00 00" \
  1 1 1 5 7 3
check ids 00 \
  "18 03 00 00 18 03 00 00 18 03 00 00 18 03 00 00 18 03 00 00 18 03 00 00 18 03 00 00 18 03 00 00 18 03 00 00 20 00 00 00 2c 01 00 00" \
  6 4 1 33 1 1 3 2 1 300
# The shared memory of a cluster is one window in slices (docs/design.md, 7.2): 4 by 2
# CTAs of one thread in clusters of 2 by 2. Every counter is the number of CTAs, but the
# ninth, which is the number of clusters; then the distance between slices.
check cluster-shared 00 \
  "08 00 00 00 08 00 00 00 08 00 00 00 08 00 00 00 08 00 00 00 08 00 00 00 08 00 00 00 08 00 00 00 02 00 00 00 08 00 00 00 00 00 00 01 00 00 00 00" \
  4 2 1 1 1 1 2 2 1
# The same with a `.shared` variable no kernel uses, one byte aligned to 32 MB: the
# assembler drops it, and the slices are still 16 MB apart, which is not a multiple of its
# alignment. So a variable can be without storage (docs/design.md, 7.2).
unused="$(dirname "$bin")/cluster-unused"
sed 's/^\.shared \.align 8 \.u64 s;/&\n.shared .align 33554432 .b8 unused;/' cluster-shared.ptx > "$unused.ptx"
grep -q unused "$unused.ptx" || { echo "FAIL  cluster-unused: the variable was not added"; fail=1; }
check "$unused" 00 \
  "08 00 00 00 08 00 00 00 08 00 00 00 08 00 00 00 08 00 00 00 08 00 00 00 08 00 00 00 08 00 00 00 02 00 00 00 08 00 00 00 00 00 00 01 00 00 00 00" \
  4 2 1 1 1 1 2 2 1
# Global memory belongs to the context: three launches, one after the other, each see what
# the one before left in a `.global` variable (docs/design.md, 7.1).
check global-persist 00 \
  "07 00 00 00 08 00 00 00 09 00 00 00 00 00 00 00" \
  1 1 1 1 1 1 0 0 0 0 3
# What `%total_smem_size` and `%aggr_smem_size` count (docs/design.md, 7.1): with no dynamic
# shared memory, then with 28 and with 300 bytes.
check smem-size 00 \
  "80 00 00 00 00 00 00 00 70 04 00 00 70 00 00 00 00 00 00 00 20 01 00 00 00 04 00 00" \
  1 1 1 1 1 1 0 0 0 0
check smem-size 00 \
  "00 01 00 00 1c 00 00 00 8c 04 00 00 70 00 00 00 00 00 00 00 20 01 00 00 00 04 00 00" \
  1 1 1 1 1 1 0 0 0 28
check smem-size 00 \
  "00 02 00 00 2c 01 00 00 9c 05 00 00 70 00 00 00 00 00 00 00 20 01 00 00 00 04 00 00" \
  1 1 1 1 1 1 0 0 0 300
# The same with a second kernel `j` that alone uses such a variable: launching `k` is as
# before. So what a launch needs is what its own kernel names.
other="$(dirname "$bin")/cluster-other-kernel"
{ sed 's/^\.shared \.align 8 \.u64 s;/&\n.shared .align 33554432 .b8 other;/' cluster-shared.ptx
  printf '.visible .entry j(.param .u64 pbuf)\n{\n  .reg .u32 %%a;\n  mov.u32 %%a, 1;\n  st.shared.u8 [other], %%a;\n  ret;\n}\n'; } > "$other.ptx"
check "$other" 00 \
  "08 00 00 00 08 00 00 00 08 00 00 00 08 00 00 00 08 00 00 00 08 00 00 00 08 00 00 00 08 00 00 00 02 00 00 00 08 00 00 00 00 00 00 01 00 00 00 00" \
  4 2 1 1 1 1 2 2 1
# An `.extern .shared` array with a size has storage of its own (docs/design.md, 7.1).
check shared-extern-sized 00 \
  "78 56 34 12 80 00 00 00 f0 ff ff ff"
# The capacity of shared memory is the device's: 64 KB under `.target sm_120`
# (docs/design.md, 6.3).
check shared-64k 00 \
  "cd ab 34 12 00 00 01 00"
./launch.sh "$bin" || fail=1
exit $fail
