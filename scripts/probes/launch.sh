#!/usr/bin/env bash
# Asks the driver which launches it refuses, and compares the answers with what was
# observed on an RTX 5090 (sm_120, driver 610.57.04, CUDA 13.2) on 2026-11-24. These are
# the cases behind `PTX.Launch.admissible`; each has a matching example in
# `Tests/Core/Machine.lean`.
#
# A launch is a kernel with some directives, a grid of GX by GY by GZ CTAs of BX by BY by
# BZ threads, and cluster dimensions if given. The module is for the target `sm_120`
# unless TARGET says otherwise.
#
#   launch.sh [PTXRUN]    PTXRUN: the compiled ptxrun.c; built here if not given
set -uo pipefail
cd "$(dirname "$0")"
CUDA="${CUDA_HOME:-/usr/local/cuda}"
dir="$(mktemp -d)"
bin="${1:-}"
if [[ -z "$bin" ]]; then bin="$dir/ptxrun"; gcc -O1 -o "$bin" ptxrun.c -I"$CUDA/include" -lcuda; fi
fail=0

# launch NAME ok|refused DIRECTIVES GX GY GZ BX BY BZ [CX CY CZ]
launch() {
  local name="$1" want="$2" file="$dir/$1.ptx"
  printf '.version 9.2\n.target %s\n.address_size 64\n.visible .entry k(.param .u64 pbuf) %s\n{\n  ret;\n}\n' "${TARGET:-sm_120}" "$3" > "$file"
  local out got; out="$("$bin" "$file" k 00 64 "${@:4}" 2>&1)"
  case $? in
    0) got=ok ;;
    3) got=refused ;;
    *) got="error: $out" ;;
  esac
  if [[ "$got" == "$want" ]]; then echo "ok    launch $name"; else echo "FAIL  launch $name"; echo "  got:      $got"; echo "  expected: $want"; fail=1; fi
}

# A block has at most 1024 threads in all, and is at most 64 deep (10.2). The bound on the
# number of threads is not in the PTX spec.
launch block-1024            ok      ""  1 1 1  1024 1 1
launch block-1025            refused ""  1 1 1  1025 1 1
launch block-33x32           refused ""  1 1 1  33 32 1
launch block-deep            refused ""  1 1 1  16 1 65

# The grid is a whole number of clusters in each dimension (2.2.2).
launch cluster-2x2           ok      ""  4 2 1  4 1 1  2 2 1
launch cluster-ragged-grid   refused ""  5 2 1  4 1 1  2 2 1
launch cluster-ragged        refused ""  4 2 1  4 1 1  3 1 1

# .maxntid bounds the number of threads, not each dimension; .reqntid fixes the
# dimensions (11.4).
launch maxntid-product       ok      ".maxntid 4, 2"  1 1 1  8 1 1
launch maxntid-over          refused ".maxntid 4, 2"  1 1 1  9 1 1
launch reqntid               ok      ".reqntid 4, 2"  1 1 1  4 2 1
launch reqntid-other         refused ".reqntid 4, 2"  1 1 1  8 1 1

# .reqnctapercluster gives the cluster dimensions if the host gives none, and they must
# agree if it gives some; .maxclusterrank bounds the CTAs of a cluster; .explicitcluster
# asks for cluster dimensions (11.8).
launch reqcluster-default    ok      ".reqnctapercluster 2, 1, 1"  4 2 1  4 1 1
launch reqcluster-same       ok      ".reqnctapercluster 2, 1, 1"  4 2 1  4 1 1  2 1 1
launch reqcluster-other      refused ".reqnctapercluster 2, 1, 1"  4 2 1  4 1 1  2 2 1
launch reqcluster-ragged     refused ".reqnctapercluster 2, 1, 1"  3 2 1  4 1 1
launch maxclusterrank        ok      ".maxclusterrank 2"  4 2 1  4 1 1  2 1 1
launch maxclusterrank-over   refused ".maxclusterrank 2"  4 2 1  4 1 1  2 2 1
launch explicitcluster       ok      ".explicitcluster"   4 2 1  4 1 1  2 1 1
launch explicitcluster-none  refused ".explicitcluster"   4 2 1  4 1 1

# The target of the module does not decide whether there are clusters: they exist from
# sm_90 on (2.2.2), but a module for sm_80 is launched in clusters on this device.
TARGET=sm_80 launch cluster-sm80 ok  ""  4 1 1  4 1 1  2 1 1

# Not in the model: the device also bounds the size of a cluster. On the RTX 5090 a
# cluster of 8 CTAs can be launched and one of 16 cannot.
launch cluster-8             ok      ""  8 1 1  4 1 1  8 1 1
launch cluster-16            refused ""  16 1 1  4 1 1  16 1 1
exit $fail
