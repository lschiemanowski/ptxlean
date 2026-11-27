#!/usr/bin/env bash
# Asks ptxas which operands an instruction takes, for the rules of `Sem.read` and
# `Sem.write` (`PTXLean/Core/Effect/Operand.lean`) and of `Const.toBits?`, and compares the
# answers with what was observed on 2026-11-25 with CUDA 13.2. No GPU is needed; the values
# these operands give are checked on the GPU by `operands.ptx` in run.sh.
#
# What ptxas does:
#   - A `mov` reads a component of `%tid`, `%ntid`, `%ctaid` and `%nctaid` also with a
#     16-bit type, and `%gridid` also with a 16-bit or 32-bit type, as the spec says for
#     old code (10.1 to 10.4, 10.10). No other special register and no ordinary register
#     is read with a narrower type.
#   - A special register is an operand only of `mov` and `cvt`. The spec does not say
#     this; it is for the decoders of the instructions.
#   - An integer constant is an operand of type `.b128`; a floating-point constant is not.
#   - A `st.param` that passes an argument to a function may not stand under a guard.
#
# Each case has an example in `Tests/Core/Effect.lean` where the core decides it.
#
#   operands.sh        compare with the expected verdicts
#   operands.sh -v     also print the assembler's first message for rejected cases
set -uo pipefail
PTXAS="${CUDA_HOME:-/usr/local/cuda}/bin/ptxas"
dir="$(mktemp -d)"
verbose="${1:-}"
fail=0

# probe NAME ok|err INSTRUCTION  -- the instruction goes into a kernel with these registers
probe() {
  local name="$1" want="$2" got msg
  cat > "$dir/$name.ptx" <<P
.version 9.2
.target sm_120
.address_size 64
.global .align 16 .b8 g[64];
.visible .entry k() {
  .reg .u8 %b; .reg .u16 %h; .reg .b16 %bh; .reg .s16 %sh; .reg .u32 %r; .reg .s32 %s;
  .reg .u64 %d; .reg .b128 %q; .reg .pred %p; .reg .v4 .u32 %v; .reg .v2 .u16 %hv;
  $3
  ret;
}
P
  if msg="$("$PTXAS" -arch=sm_120 -o /dev/null "$dir/$name.ptx" 2>&1)"; then got=ok; else got=err; fi
  msg="$(grep -oE '(error|fatal) *: .*' <<<"$msg" | head -1)"
  if [[ "$got" != "$want" ]]; then echo "FAIL  $name: expected $want, got $got   $msg"; fail=1; return; fi
  if [[ -n "$verbose" && "$got" == err ]]; then echo "ok    $name   ($msg)"; else echo "ok    $name"; fi
}

## The narrow reads of special registers that are kept for old code

probe tid-16            ok  'mov.u16 %h, %tid.x;'
probe ntid-16           ok  'mov.u16 %h, %ntid.y;'
probe ctaid-16          ok  'mov.u16 %h, %ctaid.z;'
probe nctaid-16         ok  'mov.u16 %h, %nctaid.w;'
probe tid-16-bits       ok  'mov.b16 %bh, %tid.x;'
probe tid-16-signed     ok  'mov.s16 %sh, %tid.x;'
probe gridid-32         ok  'mov.u32 %r, %gridid;'
probe gridid-32-signed  ok  'mov.s32 %s, %gridid;'
probe gridid-16         ok  'mov.u16 %h, %gridid;'
probe tid-8             err 'mov.u8 %b, %tid.x;'
probe tid-64            err 'mov.u64 %d, %tid.x;'
probe tid-vector-16     err 'mov.v2.u16 %hv, %tid;'
probe clusterid-16      err 'mov.u16 %h, %clusterid.x;'
probe laneid-16         err 'mov.u16 %h, %laneid;'
probe clock64-32        err 'mov.u32 %r, %clock64;'
# The spec has this one as an example (10.26).
probe pm64-32           err 'mov.u32 %r, %pm0_64;'
probe register-narrower err 'mov.u16 %h, %r;'
# `cvt` reads any wider source, by the relaxed rule (9.4.1).
probe cvt-tid-16        ok  'cvt.u32.u16 %r, %tid.x;'
probe cvt-gridid-32     ok  'cvt.u32.u32 %r, %gridid;'
probe cvt-laneid-16     ok  'cvt.u16.u16 %h, %laneid;'

## A special register is an operand of `mov` and `cvt` only

probe sreg-in-mov       ok  'mov.u32 %r, %laneid;'
probe sreg-vector       ok  'mov.v4.u32 %v, %tid;'
probe sreg-in-add       err 'add.u32 %r, %r, %laneid;'
probe sreg-in-setp      err 'setp.eq.u32 %p, %r, %laneid;'
probe sreg-in-st        err 'st.global.u32 [g], %laneid;'

## Constants of 128 bits

probe b128-constant          ok  'mov.b128 %q, 1;'
probe b128-negative          ok  'mov.b128 %q, -1;'
probe b128-unsigned          ok  'mov.b128 %q, 0xffffffffffffffffU;'
probe b128-constant-in-store ok  'st.global.b128 [g], -1;'
probe b128-float             err 'mov.b128 %q, 1.0;'

## A guard is not allowed on every instruction

# raw NAME ok|err  -- a whole module body on stdin, header added here; compiled with -c.
raw() {
  local name="$1" want="$2" got msg
  { printf '.version 9.2\n.target sm_120\n.address_size 64\n'; cat; } > "$dir/$name.ptx"
  if msg="$("$PTXAS" -c -arch=sm_120 -o /dev/null "$dir/$name.ptx" 2>&1)"; then got=ok; else got=err; fi
  msg="$(grep -oE '(error|fatal) *: .*' <<<"$msg" | head -1)"
  if [[ "$got" != "$want" ]]; then echo "FAIL  $name: expected $want, got $got   $msg"; fail=1; return; fi
  if [[ -n "$verbose" && "$got" == err ]]; then echo "ok    $name   ($msg)"; else echo "ok    $name"; fi
}

# A store that passes an argument to a function may not stand under a guard (7.1). So a
# decoder has to know whether an instruction is guarded (`LInstr.guarded`).
raw param-store ok <<'P'
.func f(.param .b32 a) { ret; }
.entry k() { .reg .b32 %x; .reg .pred %p; .param .b32 arg; mov.b32 %x, 1;
  setp.eq.b32 %p, %x, %x; st.param.b32 [arg], %x; call f, (arg); ret; }
P
raw param-store-guarded err <<'P'
.func f(.param .b32 a) { ret; }
.entry k() { .reg .b32 %x; .reg .pred %p; .param .b32 arg; mov.b32 %x, 1;
  setp.eq.b32 %p, %x, %x; @%p st.param.b32 [arg], %x; call f, (arg); ret; }
P

rm -rf "$dir"
exit $fail
