#!/usr/bin/env bash
# Decimal floating-point literals at the edges of the double range: whether ptxas accepts
# them and which bits it stores, compared with what was observed on 2026-11-18 with CUDA
# 13.2. No GPU is needed; python3 writes the literals out exactly and objdump reads the
# stored bits. These are the cases behind `PTX.ConstExpr.evalFloat`; each has a matching
# example in `Tests/Core/Syntax.lean`.
#
# The rule they show: a literal is rejected when its conversion to a double is out of
# range in the sense of the C library. That is when the nearest double is infinite, and
# when the number is below the smallest normal double and is not a double itself. A
# subnormal number written exactly is accepted.
set -uo pipefail
PTXAS="${CUDA_HOME:-/usr/local/cuda}/bin/ptxas"
dir="$(mktemp -d)"
fail=0

# literal NAME FRACTION ok BITS | literal NAME FRACTION err
# FRACTION is a Python expression for a Fraction; BITS the expected double in hexadecimal.
literal() {
  local name="$1" want="$3" bits="${4:-}" text got stored
  text="$(python3 - "$2" <<'PY'
import sys
from fractions import Fraction
q = Fraction(eval(sys.argv[1], {"F": Fraction}))
# Exact decimal expansion: the denominator divides a power of ten.
places = 0
while (q * 10 ** places).denominator != 1:
    places += 1
digits = str((q * 10 ** places).numerator).rjust(places + 1, "0")
print(digits[: len(digits) - places] + "." + (digits[len(digits) - places :] or "0"))
PY
)"
  printf '.version 9.2\n.target sm_120\n.address_size 64\n.global .f64 x = %s;\n' "$text" > "$dir/$name.ptx"
  if "$PTXAS" -c -arch=sm_120 -o "$dir/$name.o" "$dir/$name.ptx" >/dev/null 2>&1; then got=ok; else got=err; fi
  if [[ "$got" != "$want" ]]; then echo "FAIL  $name: expected $want, got $got"; fail=1; return; fi
  if [[ "$got" == ok ]]; then
    # The eight bytes of x, stored with the lowest first.
    stored="$(objdump -s -j .nv.global.init "$dir/$name.o" | awk '/^ 0000/ {print $2 $3}' |
      sed -E 's/(..)(..)(..)(..)(..)(..)(..)(..)/\8\7\6\5\4\3\2\1/')"
    if [[ "$stored" != "$bits" ]]; then echo "FAIL  $name: expected bits $bits, got $stored"; fail=1; return; fi
  fi
  echo "ok    $name"
}

## The top of the range

literal largest-double                 'F(2**1024 - 2**971)'            ok 7fefffffffffffff
# Halfway between the largest double and 2^1024 the nearest double is infinite.
literal halfway-to-infinity            'F(2**1024 - 2**970)'            err
literal just-below-halfway-to-infinity 'F(2**1024 - 2**970) - F(1, 2)'  ok 7fefffffffffffff
literal ten-to-the-400                 'F(10**400)'                     err

## The bottom of the range

literal three-smallest-subnormals      'F(3, 2**1074)'                  ok 0000000000000003
literal largest-subnormal              'F(2**52 - 1, 2**1074)'          ok 000fffffffffffff
literal half-smallest-subnormal        'F(1, 2**1075)'                  err
literal decimal-near-smallest-subnormal 'F(49, 10**325)'                err
literal ten-to-the-minus-400           'F(1, 10**400)'                  err
# 2^-1022 - 2^-1075 is not a double and is below the smallest normal number even when
# rounded without a lower limit on the exponent. One step closer, the literal rounds to
# 2^-1022 and is accepted.
literal below-smallest-normal          'F(2**53 - 1, 2**1075)'          err
literal rounds-to-smallest-normal      'F(2**54 - 1, 2**1076)'          ok 0010000000000000

rm -rf "$dir"
exit $fail
