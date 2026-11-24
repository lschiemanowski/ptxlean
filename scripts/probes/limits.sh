#!/usr/bin/env bash
# Asks ptxas how much `.shared` memory a kernel may use, and compares the answers with what
# was observed on 2026-11-24 with CUDA 13.2. No GPU is needed.
#
# These are observations, not rules of the core. The core has no capacity for shared
# memory: how much fits depends on the target ptxas is told to compile for, not on the
# `.target` line alone, and ptxas counts only the variables a kernel uses. The driver
# compiles a module for `sm_120` with the capacity of `sm_120a` (`shared-64k.ptx` in
# run.sh). See docs/design.md, 6.3 and 7.2.
#
# What ptxas does:
#   - 48 KB per kernel; 227 KB on sm_90a and sm_100a, 99 KB on sm_120a. The spec gives
#     228 KB and 100 KB (5.1.7); the difference is the 1 KB reserved for system software.
#   - It counts, for each kernel, the variables the kernel uses, with the padding their
#     alignment needs. A variable no kernel uses is dropped, whatever its size or alignment.
#
#   limits.sh        compare with the expected verdicts
#   limits.sh -v     also print the assembler's first message for rejected cases
set -uo pipefail
PTXAS="${CUDA_HOME:-/usr/local/cuda}/bin/ptxas"
dir="$(mktemp -d)"
verbose="${1:-}"
fail=0

# probe NAME ok|err   -- module body on stdin, header added here; SM= in front of the call
#                        changes the target, in the header and for ptxas.
probe() {
  local name="$1" want="$2" sm="${SM:-120}" got msg
  { printf '.version 9.2\n.target sm_%s\n.address_size 64\n' "$sm"; cat; } > "$dir/$name.ptx"
  if msg="$("$PTXAS" -arch="sm_$sm" -o "$dir/$name.o" "$dir/$name.ptx" 2>&1)"; then got=ok; else got=err; fi
  msg="$(grep -oE '(error|fatal) *: .*' <<<"$msg" | head -1)"
  if [[ "$got" != "$want" ]]; then echo "FAIL  $name: expected $want, got $got   $msg"; fail=1; return; fi
  if [[ -n "$verbose" && "$got" == err ]]; then echo "ok    $name   ($msg)"; else echo "ok    $name"; fi
}

# 48 KB per CTA.
probe shared-capacity ok <<'P'
.shared .b8 s[49152];
.visible .entry k() { .reg .u32 %a; mov.u32 %a, 1; st.shared.u8 [s], %a; ret; }
P
probe shared-capacity-over err <<'P'
.shared .b8 s[49153];
.visible .entry k() { .reg .u32 %a; mov.u32 %a, 1; st.shared.u8 [s], %a; ret; }
P
probe shared-capacity-in-body err <<'P'
.visible .entry k() { .shared .b8 s[49153]; .reg .u32 %a; mov.u32 %a, 1; st.shared.u8 [s], %a; ret; }
P
probe shared-capacity-two-variables err <<'P'
.shared .b8 a[30000];
.shared .b8 b[30000];
.visible .entry k() { .reg .u32 %a; mov.u32 %a, 1; st.shared.u8 [a], %a; st.shared.u8 [b], %a; ret; }
P
# A variable no kernel uses is dropped.
probe shared-capacity-unused ok <<'P'
.shared .b8 s[49153];
.visible .entry k() { ret; }
P
# Each kernel is counted by itself.
probe shared-capacity-two-kernels ok <<'P'
.shared .b8 a[30000];
.shared .b8 b[30000];
.visible .entry k() { .reg .u32 %a; mov.u32 %a, 1; st.shared.u8 [a], %a; ret; }
.visible .entry j() { .reg .u32 %a; mov.u32 %a, 1; st.shared.u8 [b], %a; ret; }
P
# A target with the features of its family has the same capacity.
SM=100f probe shared-capacity-100f-over err <<'P'
.shared .b8 s[49153];
.visible .entry k() { .reg .u32 %a; mov.u32 %a, 1; st.shared.u8 [s], %a; ret; }
P
# The architecture-specific targets have more: the spec says 228 KB and 100 KB, ptxas
# allows 227 KB and 99 KB.
SM=90a probe shared-capacity-90a ok <<'P'
.shared .b8 s[232448];
.visible .entry k() { .reg .u32 %a; mov.u32 %a, 1; st.shared.u8 [s], %a; ret; }
P
SM=90a probe shared-capacity-90a-over err <<'P'
.shared .b8 s[232449];
.visible .entry k() { .reg .u32 %a; mov.u32 %a, 1; st.shared.u8 [s], %a; ret; }
P
SM=100a probe shared-capacity-100a-over err <<'P'
.shared .b8 s[232449];
.visible .entry k() { .reg .u32 %a; mov.u32 %a, 1; st.shared.u8 [s], %a; ret; }
P
SM=120a probe shared-capacity-120a ok <<'P'
.shared .b8 s[101376];
.visible .entry k() { .reg .u32 %a; mov.u32 %a, 1; st.shared.u8 [s], %a; ret; }
P
SM=120a probe shared-capacity-120a-over err <<'P'
.shared .b8 s[101377];
.visible .entry k() { .reg .u32 %a; mov.u32 %a, 1; st.shared.u8 [s], %a; ret; }
P

# Alignment: an unused variable aligned to 32 MB is dropped like any other; a used one
# counts with its padding.
probe aligned-unused ok <<'P'
.shared .align 33554432 .b8 s;
.visible .entry k() { ret; }
P
probe aligned-used err <<'P'
.shared .b8 a;
.shared .align 33554432 .b8 s;
.visible .entry k() { .reg .u32 %a; mov.u32 %a, 1; st.shared.u8 [a], %a; st.shared.u8 [s], %a; ret; }
P
# The target ptxas compiles for decides, not the `.target` line: 64 KB under `.target sm_120`
# is accepted when the option names sm_120a.
printf '.version 9.2\n.target sm_120\n.address_size 64\n.shared .b8 s[65536];\n.visible .entry k() { .reg .u32 %%a; mov.u32 %%a, 1; st.shared.u8 [s], %%a; ret; }\n' > "$dir/option.ptx"
if "$PTXAS" -arch=sm_120a -o "$dir/option.o" "$dir/option.ptx" 2>/dev/null; then echo "ok    option-decides"; else echo "FAIL  option-decides"; fail=1; fi

rm -rf "$dir"
exit $fail
