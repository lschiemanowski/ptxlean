#!/usr/bin/env bash
# Runs the layout probes, and one on label scope, on the local GPU and compares the result
# with what was observed on 2026-11-17 on an RTX 5090 (sm_120, driver 610.57.04, CUDA 13.2). Each kernel gets a 64-byte
# buffer; the output is that buffer afterwards, lowest address first.
#
# What the expected bytes mean is explained next to each instruction in the .ptx files and
# summarised in docs/design.md, section 12.
set -euo pipefail
cd "$(dirname "$0")"
CUDA="${CUDA_HOME:-/usr/local/cuda}"
bin="$(mktemp -d)/ptxrun"
gcc -O1 -o "$bin" ptxrun.c -I"$CUDA/include" -lcuda

fail=0
check() {  # check NAME INIT-HEX EXPECTED-FIRST-BYTES
  local got; got="$("$bin" "$1.ptx" k "$2" | tr '\n' ' ' | sed 's/  */ /g')"
  if [[ "$got" == "$3"* ]]; then echo "ok    $1"; else echo "FAIL  $1"; echo "  got:      $got"; echo "  expected: $3"; fail=1; fi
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
exit $fail
