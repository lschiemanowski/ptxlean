#!/usr/bin/env bash
# Runs the probes that need the GPU and compares the result with what was observed on an
# RTX 5090 (sm_120, driver 610.57.04, CUDA 13.2): on 2026-11-17 for the first five, on
# 2026-11-21 for the four on initializers and addresses, on 2026-11-24 for those on call
# frames, positions, clusters, global memory and the size of shared memory, on 2026-11-25 for
# those on operands, on writes to components and on loads into a wider register, on
# 2026-11-26 for those on the width of an address in a state space, on predicate constants, on NaN constants, on a return with two lanes in a function, on constants as arguments, and the two on `fma`. The one on indirect calls is of 2026-11-27, the three on vector loads and the three on vector stores of 2026-11-28. The one on `add.sat.u32` is of 2026-11-29. Each kernel gets a 64-byte buffer; the output is that
# buffer afterwards, lowest address first (a probe that needs more sets SIZE). A probe runs with one thread unless the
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
  local got; got="$("$bin" "$1.ptx" k "$2" "${SIZE:-64}" "${@:4}" | tr '\n' ' ' | sed 's/  */ /g')"
  local name="$(basename "$1")${4:+ (${*:4})}"
  if [[ "$got" == "$3"* ]]; then echo "ok    $name"; else echo "FAIL  $name"; echo "  got:      $got"; echo "  expected: $3"; fail=1; fi
}

# faults NAME MESSAGE: the launch ends with this error.
faults() {
  local got; got="$("$bin" "$1.ptx" k 00 64 2>&1 >/dev/null || true)"
  if [[ "$got" == "$2"* ]]; then echo "ok    $1 ($2)"; else echo "FAIL  $1"; echo "  got:      $got"; echo "  expected: $2"; fail=1; fi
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
# Operands read with a type other than their own (docs/design.md, 8.2): the narrow reads
# of `%ctaid`, `%nctaid` and `%gridid` give the low bits, and an integer constant of type
# `.b128` has its 64 bits in the low half and zero in the high half. 65600 CTAs of one
# thread.
check operands 00 \
  "05 00 40 00 05 00 00 00 01 01 00 00 00 00 00 00 ff ff ff ff ff ff ff ff 00 00 00 00 00 00 00 00 ff ff ff ff ff ff ff ff 00 00 00 00 00 00 00 00 01 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00" \
  65600 1 1 1 1 1
# Two writes to a component of a vector register that the device does not do as the spec
# says (docs/design.md, 8.2): under a guard that is false a component other than `.x`
# gets the value of `.x`, and `add.sat.s32` into a component is not limited.
check component-writes 00 \
  "11 00 00 00 11 00 00 00 33 00 00 00 11 00 00 00 05 00 00 00 55 00 00 00 99 00 00 00 ff ff ff 7f 04 00 00 80 03 00 00 00"
# A signed load of less than 64 bits into a `.b128` register is sign-extended to 64 bits
# only, against Table 28 of the spec (docs/deviations.md, D3).
check wide-load 00 \
  "80 ff ff ff ff ff ff ff 00 00 00 00 00 00 00 00 80 81 82 83 ff ff ff ff 00 00 00 00 00 00 00 00 80 81 82 83 84 85 86 87 ff ff ff ff ff ff ff ff 80 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00"
# An address in a named state space other than global memory is cut to 32 bits
# (docs/design.md, 7.2): the address of a variable plus 2^32 or 2^63 reads the variable.
check space-width 00 \
  "78 56 34 12 78 56 34 12 78 56 34 12 78 56 34 12 78 56 34 12 78 56 34 12"
# A constant where a predicate is read: `mov.pred` and `selp` take every constant that is
# not zero as true, as the spec says; the third source of `setp` is cut to 32 bits first
# (docs/deviations.md, D4).
check pred-const 00 \
  "00 01 01 01 01 00 01 00 00 01 00 00 00 00 00 00 00 01 01 01 01 01 01 01 01 01 01 01 00 00 00 00 00 01 01 01 01 01 01 01 01 01 01 01"
# A double NaN constant as an `.f32` operand keeps its sign and the upper 23 bits of its
# payload, and becomes quiet (docs/design.md, section 12).
check nan-const 00 \
  "00 00 c0 7f 00 00 c0 ff 00 00 c0 7f 00 00 e0 7f 01 00 c0 7f 00 00 c0 7f ff ff ff 7f 00 00 c0 ff 55 55 d5 7f ff ff ff 7f 01 01 01 01 01 01 01 01 01 01"
# A thread that returns from a function does not wait for the other threads of its warp
# (docs/deviations.md, D5): lane 1, still in the function, sees what lane 0 wrote after
# its return.
check divergent-ret 00 \
  "00 00 00 00 01 00 00 00" \
  1 1 1 32 1 1
# A constant as argument arrives converted to the type of the parameter, as
# `Const.toBits?` converts it. The last two calls are ones the core rejects.
SIZE=192 check call-const 00 \
  "00 00 20 40 00 00 00 00 00 00 20 40 00 00 00 00 00 00 20 40 00 00 00 00 01 00 c0 7f 00 00 00 00 cd cc cc 3d 00 00 00 00 00 00 80 7f 00 00 00 00 00 00 00 00 00 00 04 40 01 00 00 00 00 00 f8 7f 89 67 45 23 00 00 00 00 ff ff ff ff 00 00 00 00 f9 ff ff ff 00 00 00 00 00 00 00 80 00 00 00 00 ff ff ff ff ff ff ff ff 07 00 00 00 00 00 00 00 00 00 00 00 00 00 04 40 00 00 20 40 00 00 00 00 ff ff ff ff 00 00 00 00 00 00 20 40 00 00 00 00 fe ff ff ff ff ff ff ff 89 67 45 23 00 00 00 00 fb ff ff ff 00 00 00 00 00 00 c0 3f 00 00 00 00 00 00 00 00 00 00 00 00 00 00 20 40 00 00 00 00"
# `fma`: the single-precision NaN it returns, when `.ftz` flushes a result, and what
# `.sat` does with a NaN and with negative results (docs/design.md, section 12). The
# buffer starts with the operands, which the kernel loads.
SIZE=1168 check fma 0100c07f0000803f0000803f0000803f0200c07f0000803f0000803f0000803f0300c07f0100c07f0200c07f0300c07f1100c0ff0200c07f0000803f0100807f0000803f0000803f0000803f0000803f0300807f0000807f000000000000803f0000807f0000803f000080ff000000000000807f0300c07fffffff1f0000002000000000ffffff1f0000002000000000ffffff9f0000002000000000ffffff1fffffff1f00000000ffffff1fffffff1f00000000ffffff1f0000002000000000ffffff1f0000002000000000ffffff9f0000002000000000ffffff1fffffff1f00000000ffffff1fffffff1f00000000ffffff1f0000002000000000ffffff1f0000002000000000ffffff9f0000002000000000ffffff1fffffff1f00000000ffffff1fffffff1f00000000ffffff1f0000002000000000ffffff1f0000002000000000ffffff9f0000002000000000ffffff1fffffff1f00000000ffffff1fffffff1f00000000000080000000803f00000000010000800000803f000000800000803f00000000010000000000803f00000000010000800000803f00008000ffff7f800000803f0000c000000080800000803f0000c000000080800000803f000080000000c08001000020feffff1f00000000010000a0feffff1f0000000001000020feffff1f0000000001000020feffff1f00000000010000a0feffff1f0000000001000020feffff1f0000000001000020feffff1f00000000010000a0feffff1f0000000001000020feffff1f0000000001000020feffff1f00000000010000a0feffff1f0000000001000020feffff1f00000000000000800000803f00000080000000400000803f00000000000080bf0000803f000000000100c07f0000803f000000000000003f0000803f00000000000080ff0000803f000000000000807f0000803f000000000000c03f0000803f00000000010000000000803f00000000010000000000803f00000000ffff7f3f0000803f000000000000807f0000000000000000010000800000803f00000000ffffff1f00000020000000000100803f0100803f020080bf0100803f0100803f020080bf0000803f0000803f000080bf0000803f0000803f000080bfffff7f7f0000004000000000ffff7f7f0000004000000000cdcccc3d00002041000080bf010000000000003f00000000010000000000003f00000000 \
  "01 00 c0 7f 00 00 80 3f 00 00 80 3f 00 00 80 3f 02 00 c0 7f 00 00 80 3f 00 00 80 3f 00 00 80 3f 03 00 c0 7f 01 00 c0 7f 02 00 c0 7f 03 00 c0 7f 11 00 c0 ff 02 00 c0 7f 00 00 80 3f 01 00 80 7f 00 00 80 3f 00 00 80 3f 00 00 80 3f 00 00 80 3f 03 00 80 7f 00 00 80 7f 00 00 00 00 00 00 80 3f 00 00 80 7f 00 00 80 3f 00 00 80 ff 00 00 00 00 00 00 80 7f 03 00 c0 7f ff ff ff 1f 00 00 00 20 00 00 00 00 ff ff ff 1f 00 00 00 20 00 00 00 00 ff ff ff 9f 00 00 00 20 00 00 00 00 ff ff ff 1f ff ff ff 1f 00 00 00 00 ff ff ff 1f ff ff ff 1f 00 00 00 00 ff ff ff 1f 00 00 00 20 00 00 00 00 ff ff ff 1f 00 00 00 20 00 00 00 00 ff ff ff 9f 00 00 00 20 00 00 00 00 ff ff ff 1f ff ff ff 1f 00 00 00 00 ff ff ff 1f ff ff ff 1f 00 00 00 00 ff ff ff 1f 00 00 00 20 00 00 00 00 ff ff ff 1f 00 00 00 20 00 00 00 00 ff ff ff 9f 00 00 00 20 00 00 00 00 ff ff ff 1f ff ff ff 1f 00 00 00 00 ff ff ff 1f ff ff ff 1f 00 00 00 00 ff ff ff 1f 00 00 00 20 00 00 00 00 ff ff ff 1f 00 00 00 20 00 00 00 00 ff ff ff 9f 00 00 00 20 00 00 00 00 ff ff ff 1f ff ff ff 1f 00 00 00 00 ff ff ff 1f ff ff ff 1f 00 00 00 00 00 00 80 00 00 00 80 3f 00 00 00 00 01 00 00 80 00 00 80 3f 00 00 00 80 00 00 80 3f 00 00 00 00 01 00 00 00 00 00 80 3f 00 00 00 00 01 00 00 80 00 00 80 3f 00 00 80 00 ff ff 7f 80 00 00 80 3f 00 00 c0 00 00 00 80 80 00 00 80 3f 00 00 c0 00 00 00 80 80 00 00 80 3f 00 00 80 00 00 00 c0 80 01 00 00 20 fe ff ff 1f 00 00 00 00 01 00 00 a0 fe ff ff 1f 00 00 00 00 01 00 00 20 fe ff ff 1f 00 00 00 00 01 00 00 20 fe ff ff 1f 00 00 00 00 01 00 00 a0 fe ff ff 1f 00 00 00 00 01 00 00 20 fe ff ff 1f 00 00 00 00 01 00 00 20 fe ff ff 1f 00 00 00 00 01 00 00 a0 fe ff ff 1f 00 00 00 00 01 00 00 20 fe ff ff 1f 00 00 00 00 01 00 00 20 fe ff ff 1f 00 00 00 00 01 00 00 a0 fe ff ff 1f 00 00 00 00 01 00 00 20 fe ff ff 1f 00 00 00 00 00 00 00 80 00 00 80 3f 00 00 00 80 00 00 00 40 00 00 80 3f 00 00 00 00 00 00 80 bf 00 00 80 3f 00 00 00 00 01 00 c0 7f 00 00 80 3f 00 00 00 00 00 00 00 3f 00 00 80 3f 00 00 00 00 00 00 80 ff 00 00 80 3f 00 00 00 00 00 00 80 7f 00 00 80 3f 00 00 00 00 00 00 c0 3f 00 00 80 3f 00 00 00 00 01 00 00 00 00 00 80 3f 00 00 00 00 01 00 00 00 00 00 80 3f 00 00 00 00 ff ff 7f 3f 00 00 80 3f 00 00 00 00 00 00 80 7f 00 00 00 00 00 00 00 00 01 00 00 80 00 00 80 3f 00 00 00 00 ff ff ff 1f 00 00 00 20 00 00 00 00 01 00 80 3f 01 00 80 3f 02 00 80 bf 01 00 80 3f 01 00 80 3f 02 00 80 bf 00 00 80 3f 00 00 80 3f 00 00 80 bf 00 00 80 3f 00 00 80 3f 00 00 80 bf ff ff 7f 7f 00 00 00 40 00 00 00 00 ff ff 7f 7f 00 00 00 40 00 00 00 00 cd cc cc 3d 00 00 20 41 00 00 80 bf 01 00 00 00 00 00 00 3f 00 00 00 00 01 00 00 00 00 00 00 3f 00 00 00 00 ff ff ff 7f ff ff ff 7f ff ff ff 7f ff ff ff 7f ff ff ff 7f ff ff ff 7f ff ff ff 7f ff ff ff 7f ff ff ff 7f ff ff ff 7f 00 00 00 00 00 00 80 00 00 00 00 80 00 00 00 00 ff ff 7f 00 00 00 00 00 ff ff 7f 00 00 00 00 80 00 00 00 00 ff ff 7f 00 00 00 00 00 ff ff 7f 00 00 00 00 80 00 00 00 00 ff ff 7f 00 00 00 00 00 00 00 80 00 00 00 00 80 00 00 00 00 00 00 80 00 00 00 80 00 00 00 00 80 00 00 00 00 00 00 00 00 00 00 80 00 00 00 00 00 00 00 40 00 00 00 00 80 00 00 80 00 00 00 80 80 00 00 80 00 00 00 00 00 00 00 00 80 ff ff 7f 00 00 00 00 00 00 00 80 80 ff ff 7f 00 00 00 80 00 00 00 00 80 00 00 80 00 00 00 00 00 00 00 80 3f 00 00 00 00 00 00 00 00 00 00 00 3f 00 00 00 00 00 00 80 3f 00 00 80 3f 01 00 00 00 00 00 00 00 ff ff 7f 3f 00 00 00 00 00 00 00 00 00 00 00 00 00 00 80 28 00 00 80 28 00 00 00 80 00 00 00 00 00 00 80 7f ff ff 7f 7f 00 00 80 32 00 00 00 00 01 00 00 00"
# Which NaN an `fma` returns: one rule in single precision; in double precision one at
# run time and another where the assembler evaluates the instruction (docs/design.md,
# section 12). The buffer starts with the operands.
SIZE=480 check fma-nan 0a0000000000f87f000000000000f03f000000000000f03f000000000000f03f0b0000000000f87f000000000000f03f000000000000f03f000000000000f03f0c0000000000f87f0a0000000000f87f0b0000000000f87f0c0000000000f87f000000000000f03f0b0000000000f87f0c0000000000f87f0a0000000000f87f000000000000f03f0c0000000000f87f0a0000000000f07f000000000000f03f0c0000000000f87f0a0000000000f87f000000000000f03f0c0000000000f8ff000000000000f07f0000000000000000000000000000f03f0a0000000000f8ff000000000000f03f000000000000f03f0a00c07f0000803f0000803f0000803f0b00c07f0c00c0ff0000807f000000000000803f0a0080ff0000803f0000803f \
  "0a 00 00 00 00 00 f8 7f 00 00 00 00 00 00 f0 3f 00 00 00 00 00 00 f0 3f 00 00 00 00 00 00 f0 3f 0b 00 00 00 00 00 f8 7f 00 00 00 00 00 00 f0 3f 00 00 00 00 00 00 f0 3f 00 00 00 00 00 00 f0 3f 0c 00 00 00 00 00 f8 7f 0a 00 00 00 00 00 f8 7f 0b 00 00 00 00 00 f8 7f 0c 00 00 00 00 00 f8 7f 00 00 00 00 00 00 f0 3f 0b 00 00 00 00 00 f8 7f 0c 00 00 00 00 00 f8 7f 0a 00 00 00 00 00 f8 7f 00 00 00 00 00 00 f0 3f 0c 00 00 00 00 00 f8 7f 0a 00 00 00 00 00 f0 7f 00 00 00 00 00 00 f0 3f 0c 00 00 00 00 00 f8 7f 0a 00 00 00 00 00 f8 7f 00 00 00 00 00 00 f0 3f 0c 00 00 00 00 00 f8 ff 00 00 00 00 00 00 f0 7f 00 00 00 00 00 00 00 00 00 00 00 00 00 00 f0 3f 0a 00 00 00 00 00 f8 ff 00 00 00 00 00 00 f0 3f 00 00 00 00 00 00 f0 3f 0a 00 c0 7f 00 00 80 3f 00 00 80 3f 00 00 80 3f 0b 00 c0 7f 0c 00 c0 ff 00 00 80 7f 00 00 00 00 00 00 80 3f 0a 00 80 ff 00 00 80 3f 00 00 80 3f 0a 00 00 00 00 00 f8 7f 0b 00 00 00 00 00 f8 7f 0c 00 00 00 00 00 f8 7f 0b 00 00 00 00 00 f8 7f 0b 00 00 00 00 00 f8 7f 0c 00 00 00 00 00 f8 7f 0c 00 00 00 00 00 f8 7f 0c 00 00 00 00 00 f8 ff 00 00 00 00 00 00 f8 ff 0a 00 00 00 00 00 f8 ff 0a 00 00 00 00 00 f8 7f 0b 00 00 00 00 00 f8 7f 0c 00 00 00 00 00 f8 7f 0b 00 00 00 00 00 f8 7f 0c 00 00 00 00 00 f8 7f 0c 00 00 00 00 00 f8 7f 0a 00 00 00 00 00 f8 7f 0a 00 00 00 00 00 f8 7f 00 00 00 00 00 00 f8 ff 0a 00 00 00 00 00 f8 ff ff ff ff 7f ff ff ff 7f ff ff ff 7f ff ff ff 7f ff ff ff 7f ff ff ff 7f ff ff ff 7f ff ff ff 7f"
# `st.param` from a register wider than the type stores a floating-point constant the
# assembler knows as a number converted to the type, and not its low bits
# (docs/deviations.md, D6).
check param-store 00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000840 \
  "03 00 00 00 03 00 00 00 fd ff ff ff 00 00 40 40 03 00 00 00 01 00 00 00 01 00 00 00 01 00 00 00 00 00 40 40"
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
# An indirect call calls the function whose address the register holds, with a list of
# targets, a call table or a prototype; the address `mov` gives for a function is the one
# a call table holds (docs/design.md, 8.5).
check indirect-call 00 \
  "0d 00 00 00 05 00 00 00 0d 00 00 00 05 00 00 00 05 00 00 00 01 00 00 00"
# A vector load extends each element on its own, reads the address before it writes a
# register of it, and writes nothing under a false guard (docs/design.md, 12).
check vector-load 00 \
  "80 00 00 00 81 00 00 00 82 00 00 00 83 00 00 00 80 ff ff ff 81 ff ff ff 82 ff ff ff 83 ff ff ff 80 81 ff ff 82 83 ff ff 80 81 82 83 84 85 86 87 88 89 8a 8b 8c 8d 8e 8f 11 11 11 11 22 22 22 22"
# A vector load into a list of .b128 registers does not put the elements where the spec
# says (docs/deviations.md, D7).
check vector-load-b128 00 \
  "80 81 82 83 84 85 86 87 80 81 82 83 84 85 86 87 00 00 00 00 00 00 00 00 80 81 82 83 84 85 86 87 80 81 82 83 00 00 00 00 80 81 82 83 00 00 00 00 00 00 00 00 00 00 00 00 80 81 82 83 00 00 00 00"
# A vector load at an address that is not a multiple of the size of the whole vector
# faults.
faults vector-misaligned "error 716"
# A vector store keeps the low bits of each element, takes constants, components, 128-bit
# registers and a register twice in a list, and stores nothing under a false guard.
check vector-store 00 \
  "44 88 cc 00 dd cc 34 12 88 77 66 55 dd cc bb aa 44 33 22 11 88 77 66 55 cc bb aa 99 00 ff ee dd dd cc bb aa dd cc bb aa 00 00 00 00 00 00 00 00 80 81 82 83 84 85 86 87 11 11 11 11 11 11 11 11"
faults vector-store-misaligned "error 716"
# A vector store of an integer or floating-point type from wider registers of a bit type
# converts the value, where the scalar store keeps the low bits (docs/deviations.md, D8).
SIZE=48 check vector-store-narrow 00 \
  "00 00 00 47 00 00 40 40 00 80 00 00 03 00 00 00 00 80 00 00 03 00 00 00 ff ff ff ff 2c 01 2c 01 00 00 00 40 00 00"
# add.sat.u32 limits the unsigned sum; with a component as destination it does not (D2).
SIZE=32 check add-sat-u32 00 \
  "ff ff ff ff 0c 00 00 00 ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff 10 00 00 00 05 00 00 00"
# An add of a constant before an add.sat with a constant is merged into it (D10).
SIZE=32 check add-sat-merge 00 \
  "ff ff ff 7f ff ff ff 7f 9e 55 cf 96 9e 55 cf 96 9e 55 cf 96 2d 56 cf 96 fa ff ff 7f"
# add of two operands the assembler knows, at a tie: rounded the other way (D13).
SIZE=32 check add-const-tie 00 \
  "e8 b0 77 7f e7 b0 77 7f e7 b0 77 7f e7 b0 77 7f e8 b0 77 7f"
# What the assembler does to mul and add without a rounding modifier besides fusing them:
# a saturating sum replaced by a constant, also for a NaN (D11), and two multiplications
# by constants combined if one is a power of two (D12).
SIZE=32 check unrounded 00 \
  "00 00 80 3f 00 00 00 00 00 00 00 00 ff ff 7f 7f 00 00 80 7f 03 00 00 00 04 00 00 00 02 00 10 41"
# mul.ftz without a rounding modifier of a subnormal number and an infinity: a NaN at run
# time, the infinity where the assembler knows the operands (D9).
SIZE=32 check mul-ftz-const 00 \
  "ff ff ff 7f 00 00 80 7f 00 00 80 7f ff ff ff 7f 00 00 80 ff 00 00 00 00 00 00 00 00"
./launch.sh "$bin" || fail=1
exit $fail
