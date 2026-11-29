#!/usr/bin/env bash
# Asks ptxas which forms of the instructions it accepts, and compares the answers with what
# was observed on 2026-11-25 with CUDA 13.2. No GPU is needed. These are the cases behind
# the decoders in `PTXLean/Instructions/`, one section for each instruction; each case has
# an example under the same name in the file of its instruction in `Tests/Instructions/`.
#
# A decoder gives one of three answers: accepted, invalid, or valid PTX that is not defined
# (`unsupported`). Where ptxas rejects, the decoder says invalid. Where ptxas accepts, the
# decoder accepts, unless the case is marked:
#   PART    the form is valid PTX that is not defined yet;
#   DEVICE  the form is valid PTX, but the device does not do what the spec says
#           (docs/deviations.md), so it is not defined;
#   STRICTER  ptxas accepts what the syntax of the spec does not have; the decoder says
#           invalid;
#   COARSE  ptxas rejects the case for a reason the decoder does not see (whether a
#           `.param` variable is a parameter of a kernel); the decoder says not defined.
#
#   instructions.sh        compare with the expected verdicts
#   instructions.sh -v     also print the assembler's first message for rejected cases
set -uo pipefail
PTXAS="${CUDA_HOME:-/usr/local/cuda}/bin/ptxas"
dir="$(mktemp -d)"
verbose="${1:-}"
fail=0

# The device functions of the probes on `call`.
helpers='
.func (.reg .u32 %res) inc (.reg .u32 %a, .reg .u32 %b) { add.u32 %res, %a, %b; ret; }
.func (.param .u32 res) pinc (.param .u32 a) { .reg .u32 %x; ld.param.u32 %x, [a]; st.param.u32 [res], %x; ret; }
.func (.reg .f32 %res) finc (.reg .f32 %a) { mov.f32 %res, %a; ret; }
.func (.param .align 8 .b8 res[8]) arr (.param .align 8 .b8 a[12]) { ret; }
.func (.param .u32 res) uarr (.param .u32 a[2]) { ret; }
.func nop () { ret; }
.func noret (.reg .u32 %a) { ret; }
.func noret64 (.reg .u64 %a) { ret; }
.func (.reg .u64 %res) wide (.reg .u64 %a) { mov.u64 %res, %a; ret; }
.func (.reg .v2 .u32 %res) vec (.reg .v2 .u32 %a) { ret; }'

# probef NAME ok|err STATEMENTS  -- the statements go into a device function
# `.func (.param .u32 res) f (.param .u32 a)` with the registers %x (.u32) and %p (.pred)
probef() {
  local name="$1" want="$2" got msg
  cat > "$dir/$name.ptx" <<P
.version 9.2
.target sm_120
.address_size 64
.func (.param .u32 res) f (.param .u32 a) {
  .reg .u32 %x; .reg .pred %p;
  $3
  ret;
}
.visible .entry k() { ret; }
P
  if msg="$("$PTXAS" -arch=sm_120 -o /dev/null "$dir/$name.ptx" 2>&1)"; then got=ok; else got=err; fi
  msg="$(grep -oE '(error|fatal) *: .*' <<<"$msg" | head -1)"
  if [[ "$got" != "$want" ]]; then echo "FAIL  $name: expected $want, got $got   $msg"; fail=1; return; fi
  if [[ -n "$verbose" && "$got" == err ]]; then echo "ok    $name   ($msg)"; else echo "ok    $name"; fi
}

# probem NAME ok|err FUNCTIONS STATEMENTS  -- a module of its own: the functions, and a
# kernel with the statements and the registers %r, %r2 (.u32), %d (.u64), %f (.f32),
# %fd (.f64), %br (.b32), %h (.u16), %p (.pred)
probem() {
  local name="$1" want="$2" got msg
  cat > "$dir/$name.ptx" <<P
.version 9.2
.target sm_120
.address_size 64
$3
.visible .entry k() {
  .reg .u32 %r, %r2; .reg .u64 %d; .reg .f32 %f; .reg .f64 %fd; .reg .b32 %br; .reg .u16 %h;
  .reg .pred %p;
  $4
  ret;
}
P
  if msg="$("$PTXAS" -arch=sm_120 -o /dev/null "$dir/$name.ptx" 2>&1)"; then got=ok; else got=err; fi
  msg="$(grep -oE '(error|fatal) *: .*' <<<"$msg" | head -1)"
  if [[ "$got" != "$want" ]]; then echo "FAIL  $name: expected $want, got $got   $msg"; fail=1; return; fi
  if [[ -n "$verbose" && "$got" == err ]]; then echo "ok    $name   ($msg)"; else echo "ok    $name"; fi
}

# probe NAME ok|err INSTRUCTION  -- the instruction goes into a kernel with these registers
probe() {
  local name="$1" want="$2" got msg
  cat > "$dir/$name.ptx" <<P
.version 9.2
.target sm_120
.address_size 64
.global .align 16 .b8 g[64];
.const .align 16 .b8 c[64] = {1, 2, 3};
.shared .align 16 .b8 s[64];
$helpers
.visible .entry k(.param .u64 pbuf, .param .u32 n) {
  .local .align 16 .b8 l[64];
  .param .u32 pa, pr1; .param .f32 pf; .param .s32 ps; .param .align 8 .b8 big[12];
  .param .align 8 .b8 bigr[8]; .param .align 4 .b8 mis[12]; .param .b8 small8[8];
  .param .u32 ua[2]; .param .align 4 .u32 ua4[2]; .param .align 8 .u32 ua8[2];
  .reg .u8 %b; .reg .u16 %h; .reg .u32 %r, %r2; .reg .u64 %d; .reg .b128 %q;
  .reg .s16 %sh; .reg .s32 %s; .reg .b16 %bh; .reg .b32 %br; .reg .b64 %bd; .reg .f16 %fh;
  .reg .f32 %f; .reg .f64 %fd; .reg .pred %p, %p2; .reg .v4 .u32 %v; .reg .v2 .u32 %w; .reg .v2 .b32 %vb;
  $3
  ret;
}
P
  if msg="$("$PTXAS" -arch=sm_120 -o /dev/null "$dir/$name.ptx" 2>&1)"; then got=ok; else got=err; fi
  msg="$(grep -oE '(error|fatal) *: .*' <<<"$msg" | head -1)"
  if [[ "$got" != "$want" ]]; then echo "FAIL  $name: expected $want, got $got   $msg"; fail=1; return; fi
  if [[ -n "$verbose" && "$got" == err ]]; then echo "ok    $name   ($msg)"; else echo "ok    $name"; fi
}

## add: types and `.sat`

probe add-u32                 ok  'add.u32 %r, %r, %r2;'
probe add-s64                 ok  'add.s64 %d, %d, 1;'
probe add-u8                  err 'add.u8 %b, %b, %b;'
probe add-bits-type           err 'add.b32 %br, %br, %br;'
probe add-pred                err 'add.pred %p, %p, %p2;'
probe add-sat-s32             ok  'add.sat.s32 %s, %s, 1;'
probe add-s32-sat             ok  'add.s32.sat %s, %s, 1;'
probe add-sat-s16             err 'add.sat.s16 %sh, %sh, 1;'
probe add-sat-s64             err 'add.sat.s64 %d, %d, 1;'
# PART: from PTX 9.2 on sm_107f and sm_120f; here the target is sm_120.
probe add-sat-u32             err 'add.sat.u32 %r, %r, 1;'
# PART
probe add-f32                 ok  'add.f32 %f, %f, %f;'
probe add-rounded             ok  'add.rn.f32 %f, %f, %f;'
probe add-cc                  ok  'add.cc.u32 %r, %r, %r2;'
probe add-packed              ok  'add.u16x2 %br, %br, %br;'

## add: operands

probe add-bits-register       ok  'add.u32 %br, %br, %r;'
probe add-signed-unsigned     ok  'add.s32 %r, %r, %s;'
probe add-constants           ok  'add.u32 %r, 1, 2;'
probe add-negative-constant   ok  'add.u16 %h, %h, -1;'
probe add-constant-too-big    ok  'add.u16 %h, %h, 70000;'
probe add-component-source    ok  'add.u32 %r, %v.x, %v.y;'
probe add-component-destination ok 'add.u32 %v.x, %r, %r2;'
probe add-wider-source        err 'add.u32 %r, %d, %r;'
probe add-wider-destination   err 'add.u32 %d, %r, %r;'
probe add-float-constant      err 'add.u32 %r, %r, 1.0;'
probe add-bucket              err 'add.u32 _, %r, %r;'
probe add-special-register    err 'add.u32 %r, %r, %laneid;'

## mov: types

probe mov-u32                 ok  'mov.u32 %r, %r2;'
probe mov-b8                  err 'mov.b8 %b, 1;'
probe mov-f16                 err 'mov.f16 %fh, %fh;'
probe mov-pred-constant       ok  'mov.pred %p, 2;'
probe mov-pred-register       ok  'mov.pred %p, %p2;'
probe mov-f32-decimal         ok  'mov.f32 %f, 1.5;'
probe mov-f32-bits            ok  'mov.f32 %f, 0f3f800000;'
probe mov-f32-integer         err 'mov.f32 %f, 1;'
probe mov-f64-decimal         ok  'mov.f64 %fd, 1.5;'
probe mov-bits-decimal        err 'mov.b32 %br, 1.5;'
# PART
probe mov-b128                ok  'mov.b128 %q, %q;'

## mov: operands

probe mov-bits-type-float-register    ok  'mov.b32 %f, %r;'
probe mov-integer-type-float-register err 'mov.u32 %r, %f;'
probe mov-component-source    ok  'mov.u32 %r, %v.x;'
probe mov-component-destination ok 'mov.u32 %v.x, %r;'
probe mov-special-register    ok  'mov.u32 %r, %laneid;'
probe mov-special-predicate   ok  'mov.pred %p, %is_explicit_cluster;'
probe mov-legacy              ok  'mov.u16 %h, %tid.x;'
probe mov-bucket              err 'mov.u32 _, %r;'
# PART
probe mov-address             ok  'mov.u64 %d, g;'
probe mov-vector              ok  'mov.v4.u32 %v, %tid;'
probe mov-pack                ok  'mov.b64 %d, %w;'

## mov and add: guards, and writes to a component of a vector register

probe guard                   ok  '@%p mov.u32 %r, 1;'
probe guard-negated           ok  '@!%p add.u32 %r, %r, 1;'
probe guard-special-register  ok  '@%is_explicit_cluster mov.u32 %r, 1;'
probe guard-not-a-predicate   err '@%r mov.u32 %r, 1;'
# DEVICE
probe guard-component-mov     ok  '@%p mov.u32 %v.y, 1;'
probe guard-component-add     ok  '@%p add.u32 %v.y, %r, 1;'
probe sat-component           ok  'add.sat.s32 %v.y, %s, 1;'

## ret

# PART: what the promise of `.uni` means is not settled.
probe ret-uni                 ok  'ret.uni;'

## add: more forms, valid and malformed

probe add-rounded-integer                err 'add.rn.u32 %r, %r, %r2;'
probe add-ftz-integer                    err 'add.ftz.u32 %r, %r, %r2;'
# PART (9.7.5.1)
probe add-mixed-precision                ok  'add.f32.f16 %f, %fh, %f;'
# PART
probe add-mixed-precision-rounded        ok  'add.rn.f32.f16 %f, %fh, %f;'
probe add-two-types                      err 'add.f32.f32 %f, %f, %f;'
probe add-cc-u16                         err 'add.cc.u16 %h, %h, %h;'
probe add-cc-sat                         err 'add.cc.sat.s32 %s, %s, %s;'
probe add-cc-float                       err 'add.cc.f32 %f, %f, %f;'
# PART
probe add-f16                            ok  'add.f16 %fh, %fh, %fh;'
# PART
probe add-f32-modifiers                  ok  'add.rz.ftz.sat.f32 %f, %f, %f;'
probe add-f64-ftz                        err 'add.ftz.f64 %fd, %fd, %fd;'
probe add-f64-sat                        err 'add.sat.f64 %fd, %fd, %fd;'
probe add-two-rounding-modes             err 'add.rn.rz.f32 %f, %f, %f;'
# STRICTER: the syntax of the spec has `.sat` once (9.7.1.1)
probe add-sat-twice                      ok  'add.sat.sat.s32 %s, %s, %s;'
probe add-two-operands                   err 'add.u32 %r, %r;'
probe add-four-operands                  err 'add.u32 %r, %r, %r, %r;'
probe add-address-operand                err 'add.u32 %r, [%r], %r;'
probe add-vector-operand                 err 'add.u32 %r, {%r, %r2}, %r;'
probe add-no-type                        err 'add %r, %r, %r;'

# PART
probe add-f32x2                      ok  'add.rn.f32x2 %bd, %bd, %bd;'

## mov: more forms, valid and malformed

probe mov-f32-special-register           err 'mov.f32 %f, %envreg0;'
probe mov-f64-special-register           err 'mov.f64 %fd, %gridid;'
probe mov-bits-special-register-to-float ok  'mov.b32 %f, %envreg0;'
probe mov-f32-bits-register              ok  'mov.f32 %f, %br;'
probe mov-address-operand                err 'mov.u32 %r, [%r];'
# PART
probe mov-pack-braces                    ok  'mov.b64 %d, {%r, %r2};'
# PART
probe mov-unpack-braces                  ok  'mov.b64 {%r, %r2}, %d;'
probe mov-vector-of-scalars              err 'mov.v4.u32 %r, %r2;'
probe mov-two-types                      err 'mov.u32.u32 %r, %r2;'
probe mov-one-operand                    err 'mov.u32 %r;'
probe mov-three-operands                 err 'mov.u32 %r, %r2, %r;'
probe mov-rounded                        err 'mov.rn.f32 %f, %f;'
probe mov-no-type                        err 'mov %r, %r2;'
probe mov-b128-other-register            err 'mov.b128 %d, %d;'
# PART
probe mov-address-offset                 ok  'mov.u64 %d, g+4;'
probe mov-function-address               ok  'mov.u64 %d, k;'
probe mov-function-address-b64           ok  'mov.b64 %bd, inc;'
# PART: ptxas takes a function name with every type
probe mov-function-address-u32           ok  'mov.u32 %r, k;'
# PART
probe mov-function-address-f64           ok  'mov.f64 %fd, k;'
# PART
probe mov-function-address-pred          ok  'mov.pred %p, k;'
probe mov-function-offset                err 'mov.u64 %d, inc+4;'

## ld

probe ld-global-variable             ok  'ld.global.u32 %r, [g];'
probe ld-variable-offset             ok  'ld.global.u32 %r, [g+4];'
probe ld-register                    ok  'ld.global.u32 %r, [%d];'
probe ld-register-offset             ok  'ld.global.u32 %r, [%d+8];'
probe ld-negative-offset             ok  'ld.global.u32 %r, [%d+(-8)];'
probe ld-generic-register            ok  'ld.u32 %r, [%d];'
probe ld-generic-global              ok  'ld.u32 %r, [g];'
probe ld-generic-shared              ok  'ld.u32 %r, [s];'
probe ld-generic-local               ok  'ld.u32 %r, [l];'
probe ld-generic-const               err 'ld.u32 %r, [c];'
probe ld-generic-param               err 'ld.u64 %d, [pbuf];'
probe ld-const                       ok  'ld.const.u32 %r, [c];'
probe ld-shared                      ok  'ld.shared.u32 %r, [s];'
probe ld-shared-cta                  ok  'ld.shared::cta.u32 %r, [s];'
probe ld-local                       ok  'ld.local.u32 %r, [l];'
probe ld-param                       ok  'ld.param.u64 %d, [pbuf];'
probe ld-param-entry                 ok  'ld.param::entry.u64 %d, [pbuf];'
# COARSE
probe ld-param-func-of-kernel        err 'ld.param::func.u64 %d, [pbuf];'
# PART
probe ld-param-register              ok  'ld.param.u64 %d, [%d];'
probe ld-space-mismatch              err 'ld.global.u32 %r, [s];'
probe ld-space-mismatch-shared       err 'ld.shared.u32 %r, [g];'
probe ld-space-mismatch-param        err 'ld.global.u32 %r, [pbuf];'
probe ld-address-bits-register       ok  'ld.global.u32 %r, [%bd];'
probe ld-address-float-register      err 'ld.global.u32 %r, [%fd];'
# PART
probe ld-address-32-bit              err 'ld.global.u32 %r, [%r2];'
# PART
probe ld-address-16-bit              ok  'ld.global.u32 %r, [%h];'
# PART
probe ld-constant-address            ok  'ld.local.u32 %r, [16];'
# PART
probe ld-array-element               ok  'ld.global.u32 %r, g[4];'
probe ld-no-brackets                 err 'ld.global.u32 %r, g;'
probe ld-wider-destination           ok  'ld.global.u32 %d, [g];'
probe ld-narrower-destination        err 'ld.global.u64 %r, [g];'
probe ld-signed-byte                 ok  'ld.global.s8 %s, [g];'
probe ld-float                       ok  'ld.global.f32 %f, [g];'
probe ld-float-bits-register         ok  'ld.global.f32 %br, [g];'
probe ld-float-wider-bits-register   ok  'ld.global.f32 %bd, [g];'
probe ld-float-integer-register      err 'ld.global.f32 %r, [g];'
probe ld-b128                        ok  'ld.global.b128 %q, [g];'
probe ld-pred                        err 'ld.global.pred %p, [g];'
probe ld-f16                         err 'ld.global.f16 %h, [g];'
probe ld-bucket                      err 'ld.global.u32 _, [g];'
# DEVICE: ptxas crashes on the next one, so no load into a component is defined.
probe ld-component-destination       ok  'ld.global.u32 %v.x, [g];'
# The crash needs the component to be used afterwards.
probe ld-shared-component            err 'ld.shared.u32 %v.y, [s]; st.global.u32 [g], %v.y;'
# DEVICE: sign-extended to 64 bits only (wide-load.ptx in run.sh)
probe ld-signed-into-b128            ok  'ld.global.s8 %q, [g];'
probe ld-s64-into-b128               ok  'ld.global.s64 %q, [g];'
probe ld-unsigned-into-b128          ok  'ld.global.u8 %q, [g];'
probe ld-guard                       ok  '@%p ld.global.u32 %r, [g];'
# DEVICE
probe ld-guard-component             ok  '@%p ld.global.u32 %v.y, [g];'
probe ld-vector                      ok  'ld.global.v4.u32 %v, [g];'
probe ld-weak                        ok  'ld.weak.global.u32 %r, [g];'
# PART
probe ld-volatile                    ok  'ld.volatile.global.u32 %r, [g];'
# PART
probe ld-relaxed                     ok  'ld.relaxed.gpu.global.u32 %r, [g];'
# PART
probe ld-cache-operator              ok  'ld.global.ca.u32 %r, [g];'
# PART
probe ld-cache-hint                  ok  'ld.global.L1::evict_last.u32 %r, [g];'
# PART
probe ld-cluster                     ok  'ld.shared::cluster.u32 %r, [s];'
probe ld-weak-volatile               err 'ld.weak.volatile.global.u32 %r, [g];'
probe ld-weak-twice                  err 'ld.weak.weak.global.u32 %r, [g];'
probe ld-two-spaces                  err 'ld.global.shared.u32 %r, [g];'
probe ld-scope-alone                 err 'ld.cta.global.u32 %r, [g];'
probe ld-two-types                   err 'ld.global.u32.u32 %r, [g];'
probe ld-no-type                     err 'ld.global %r, [g];'
probe ld-one-operand                 err 'ld.global.u32 %r;'
probe ld-operands-swapped            err 'ld.global.u32 [g], %r;'
probe ld-third-operand               err 'ld.global.u32 %r, [g], 0;'

probe ld-vector-braces               ok  'ld.global.v2.u32 {%r, %r2}, [g];'
probe ld-braces-without-vector       err 'ld.global.u32 {%r, %r2}, [g];'
probe ld-vector-into-scalar          err 'ld.global.v2.u32 %r, [g];'
probe ld-vector-v2-register            ok  'ld.global.v2.u32 %w, [g];'
probe ld-vector-size-mismatch          err 'ld.global.v2.u32 %v, [g];'
probe ld-vector-narrow-type            ok  'ld.global.v4.u8 %v, [g];'
probe ld-vector-signed-type            ok  'ld.global.v4.s8 %v, [g];'
probe ld-vector-bits-register          ok  'ld.global.v2.u32 %vb, [g];'
# STRICTER: a scalar load refuses `.f32` for a `.u32` register
probe ld-vector-float-type             ok  'ld.global.v4.f32 %v, [g];'
probe ld-vector-wide-type              err 'ld.global.v4.u64 %v, [l];'
probe ld-vector-too-wide               err 'ld.global.v2.b128 {%q, %q}, [g];'
# PART: a load of 256 bits
probe ld-vector-256                    ok  'ld.global.v4.u64 {%d, %d, %d, %d}, [g];'
probe ld-vector-256-scalar             err 'ld.global.v4.u64 %d, [g];'
probe ld-vector-256-register           err 'ld.global.v8.u32 %v, [g];'
probe ld-vector-256-short              err 'ld.global.v4.u64 {%d, %bd}, [g];'
# PART: a load of 256 bits; the bit bucket stands for an element that is not read
probe ld-vector-256-bucket             ok  'ld.global.v4.u64 {%d, _, %bd, %d}, [g];'
probe ld-vector-256-buckets            err 'ld.global.v4.u64 {_, _, _, _}, [g];'
probe ld-vector-256-narrow             err 'ld.global.v4.u64 {%r, %r2, %r, %r2}, [g];'
probe ld-vector-256-float              err 'ld.global.v4.u64 {%fd, %fd, %fd, %fd}, [g];'
probe ld-vector-256-constant           err 'ld.global.v4.u64 {%d, 1, %bd, %d}, [g];'
# PART: a load of 256 bits
probe ld-vector-v8                     ok  'ld.global.v8.u32 {%r, %r2, %r, %r2, %r, %r2, %r, %r2}, [g];'
# STRICTER: `.v8` goes with a type of 32 bits
probe ld-vector-v8-narrow              ok  'ld.global.v8.u8 {%r, %r2, %r, %r2, %r, %r2, %r, %r2}, [g];'
probe ld-vector-list-short             err 'ld.global.v4.u32 {%r, %r2}, [g];'
probe ld-vector-list-one               err 'ld.global.v2.u32 {%r}, [g];'
# the same register twice: undefined behaviour when it is executed
probe ld-vector-list-twice             ok  'ld.global.v2.u32 {%r, %r}, [g];'
probe ld-vector-list-mixed             ok  'ld.global.v2.u32 {%r, %s}, [g];'
probe ld-vector-list-float             err 'ld.global.v2.u32 {%r, %f}, [g];'
probe ld-vector-list-wider             ok  'ld.global.v2.u8 {%r, %r2}, [g];'
probe ld-vector-list-narrower          err 'ld.global.v2.u32 {%h, %h}, [g];'
probe ld-vector-list-widths            err 'ld.global.v2.u8 {%r, %h}, [g];'
# STRICTER: the spec has the bit bucket for the loads of 256 bits only
probe ld-vector-list-bucket            ok  'ld.global.v2.u32 {%r, _}, [g];'
# PART
probe ld-vector-list-component         ok  'ld.global.v2.u32 {%r, %v.y}, [g];'
probe ld-vector-list-pred              err 'ld.global.v2.u32 {%p, %p2}, [g];'
probe ld-vector-list-constant          err 'ld.global.v2.u32 {%r, 1}, [g];'
# STRICTER: a scalar load refuses `.f32` for a `.u32` register
probe ld-vector-list-float-type        ok  'ld.global.v2.f32 {%r, %r2}, [g];'
# DEVICE: a 128-bit register in a list (D7)
probe ld-vector-list-signed-into-b128  ok  'ld.global.v2.s32 {%q, %q}, [g];'
# DEVICE: D7
probe ld-vector-list-b128          ok  'ld.global.v2.u64 {%q, %q}, [g];'
probe ld-vector-list-int-float     err 'ld.global.v2.b32 {%r, %f}, [g];'
probe ld-vector-list-bits-float    ok  'ld.global.v2.b32 {%br, %f}, [g];'
# STRICTER: ptxas compares each register with the next one only; .u32 and .f32 are in
# one list here
probe ld-vector-list-chain         ok  'ld.global.v4.b32 {%r, %br, %f, %f}, [g];'
probe ld-vector-guard                  ok  '@%p ld.global.v2.u32 {%r, %r2}, [g];'
probe ld-vector-guard-register         ok  '@%p ld.global.v4.u32 %v, [g];'
probe ld-vector-generic                ok  'ld.v2.u32 {%r, %r2}, [%d];'
probe ld-vector-address-among          ok  'ld.v2.u64 {%d, %bd}, [%d];'
probe ld-vector-local                  ok  'ld.local.v4.u32 %v, [l];'
probe ld-vector-shared                 ok  'ld.shared.v4.u32 %v, [s];'
probe ld-vector-const                  ok  'ld.const.v4.u32 %v, [c];'
probe ld-vector-param                  ok  'ld.param.v2.u32 {%r, %r2}, [pbuf];'
# PART
probe ld-vector-relaxed                ok  'ld.relaxed.gpu.global.v2.u32 {%r, %r2}, [g];'
probe ld-release                     err 'ld.release.gpu.global.u32 %r, [g];'
probe ld-relaxed-without-scope       err 'ld.relaxed.global.u32 %r, [g];'
probe ld-volatile-scope              err 'ld.volatile.cta.global.u32 %r, [g];'
# PART
probe ld-volatile-local              ok  'ld.volatile.local.u32 %r, [l];'
probe ld-relaxed-local               err 'ld.relaxed.gpu.local.u32 %r, [l];'
# PART
probe ld-mmio                        ok  'ld.mmio.relaxed.sys.global.u32 %r, [g];'
probe ld-mmio-scope                  err 'ld.mmio.relaxed.gpu.global.u32 %r, [g];'
probe ld-mmio-alone                  err 'ld.mmio.global.u32 %r, [g];'
probe ld-relaxed-cache-operator      err 'ld.relaxed.gpu.global.ca.u32 %r, [g];'
probe ld-store-cache-operator        err 'ld.global.wb.u32 %r, [g];'
probe ld-two-cache-operators         err 'ld.global.ca.cg.u32 %r, [g];'
# PART
probe ld-nc                          ok  'ld.global.nc.u32 %r, [g];'
probe ld-nc-shared                   err 'ld.shared.nc.u32 %r, [s];'
# PART
probe ld-prefetch-size               ok  'ld.global.L2::64B.u32 %r, [g];'
# STRICTER
probe ld-offset-too-big              ok  'ld.global.u32 %r, [%d+4294967296];'
# STRICTER
probe ld-offset-2-31                 ok  'ld.global.u32 %r, [%d+2147483648];'
# STRICTER
probe ld-variable-offset-too-big     ok  'ld.global.u32 %r, [g+4294967296];'
probe ld-offset-largest              ok  'ld.global.u32 %r, [%d+2147483647];'
probe ld-param-entry-local           err 'ld.param::entry.u32 %r, [l];'

## st

probe st-global                      ok  'st.global.u32 [g], %r;'
probe st-constant                    ok  'st.global.u32 [g], 5;'
probe st-negative-constant           ok  'st.global.u32 [g], -1;'
probe st-float-constant              ok  'st.global.f32 [g], 1.5;'
probe st-integer-constant-float-type err 'st.global.f32 [g], 1;'
probe st-wider-source                ok  'st.global.u32 [g], %d;'
probe st-narrower-source             err 'st.global.u64 [g], %r;'
probe st-byte                        ok  'st.global.u8 [g], %r;'
probe st-float                       ok  'st.global.f32 [g], %f;'
probe st-float-bits-register         ok  'st.global.f32 [g], %br;'
probe st-float-integer-register      err 'st.global.f32 [g], %r;'
probe st-integer-float-register      err 'st.global.u32 [g], %f;'
probe st-component-source            ok  'st.global.u32 [g], %v.x;'
probe st-b128                        ok  'st.global.b128 [g], %q;'
probe st-const                       err 'st.const.u32 [c], %r;'
probe st-generic-const               err 'st.u32 [c], %r;'
probe st-shared                      ok  'st.shared.u32 [s], %r;'
probe st-local                       ok  'st.local.u32 [l], %r;'
probe st-generic-local               ok  'st.u32 [l], %r;'
probe st-generic-register            ok  'st.u32 [%d], %r;'
probe st-register-offset             ok  'st.global.u32 [%d+4], %r;'
probe st-generic-param               err 'st.u32 [pbuf], %r;'
probe st-param-of-kernel             err 'st.param.u32 [n], %r;'
probe st-space-mismatch              err 'st.global.u32 [s], %r;'
probe st-special-register            err 'st.global.u32 [g], %laneid;'
probe st-pred                        err 'st.global.pred [g], %p;'
probe st-bucket                      err 'st.global.u32 [g], _;'
probe st-guard                       ok  '@%p st.global.u32 [g], %r;'
# PART
probe st-release                     ok  'st.release.cta.shared.u32 [s], %r;'
# PART
probe st-cache-operator              ok  'st.global.wb.u32 [g], %r;'
probe st-vector                      ok  'st.global.v4.u32 [g], %v;'
probe st-operands-swapped            err 'st.global.u32 %r, [g];'
probe st-one-operand                 err 'st.global.u32 [g];'

probe st-vector-braces               ok  'st.global.v2.u32 [g], {%r, %r2};'
probe st-vector-v2-register            ok  'st.global.v2.u32 [g], %w;'
probe st-vector-size-mismatch          err 'st.global.v2.u32 [g], %v;'
probe st-vector-scalar-source          err 'st.global.v2.u32 [g], %r;'
probe st-vector-narrow-type            ok  'st.global.v4.u8 [g], %v;'
probe st-vector-bits-register          ok  'st.global.v2.u32 [g], %vb;'
# STRICTER: a scalar store refuses `.f32` for a `.u32` register
probe st-vector-float-type             ok  'st.global.v4.f32 [g], %v;'
probe st-vector-wide-type              err 'st.global.v4.u64 [g], %v;'
probe st-vector-too-wide               err 'st.global.v2.b128 [g], {%q, %q};'
# PART: a store of 256 bits
probe st-vector-256                    ok  'st.global.v4.u64 [g], {%d, %bd, %d, %bd};'
# PART: a store of 256 bits; the bit bucket stands for an element that is not written
probe st-vector-256-bucket             ok  'st.global.v4.u64 [g], {%d, _, %bd, %d};'
probe st-vector-256-scalar             err 'st.global.v4.u64 [g], %d;'
probe st-vector-256-buckets            err 'st.global.v4.u64 [g], {_, _, _, _};'
probe st-vector-256-local              err 'st.local.v4.u64 [l], {%d, %bd, %d, %bd};'
# PART: a store of 256 bits
probe st-vector-v8                     ok  'st.global.v8.u32 [g], {%r, %r2, %r, %r2, %r, %r2, %r, %r2};'
# STRICTER: `.v8` goes with a type of 32 bits
probe st-vector-v8-narrow              ok  'st.global.v8.u8 [g], {%r, %r2, %r, %r2, %r, %r2, %r, %r2};'
probe st-vector-list-short             err 'st.global.v4.u32 [g], {%r, %r2};'
probe st-vector-list-twice             ok  'st.global.v2.u32 [g], {%r, %r};'
probe st-vector-list-constant          ok  'st.global.v2.u32 [g], {%r, 7};'
probe st-vector-list-constants         ok  'st.global.v2.u32 [g], {1, 2};'
probe st-vector-list-float-constant-int-type err 'st.global.v2.u32 [g], {%r, 1.5};'
probe st-vector-list-mixed             ok  'st.global.v2.u32 [g], {%r, %s};'
probe st-vector-list-int-float         err 'st.global.v2.b32 [g], {%r, %f};'
probe st-vector-list-bits-float        ok  'st.global.v2.b32 [g], {%br, %f};'
# STRICTER: every two registers go together; ptxas compares each with the next one only
probe st-vector-list-chain             ok  'st.global.v4.b32 [g], {%r, %br, %f, %f};'
probe st-vector-list-wider             ok  'st.global.v2.u8 [g], {%r, %r2};'
probe st-vector-list-narrower          err 'st.global.v2.u32 [g], {%h, %h};'
probe st-vector-list-widths            err 'st.global.v2.u8 [g], {%r, %h};'
probe st-vector-list-component         ok  'st.global.v2.u32 [g], {%r, %v.y};'
# DEVICE: D8
probe st-vector-list-b128              ok  'st.global.v2.u64 [g], {%q, %q};'
probe st-vector-list-pred              err 'st.global.v2.u32 [g], {%p, %p2};'
probe st-vector-list-bucket            err 'st.global.v2.u32 [g], {%r, _};'
# PART: a special register in a list
probe st-vector-list-special           ok  'st.global.v2.u32 [g], {%r, %laneid};'
# STRICTER: a scalar store refuses `.f32` for a `.u32` register
probe st-vector-list-float-type        ok  'st.global.v2.f32 [g], {%r, %r2};'
probe st-vector-list-component-constant  err 'st.global.v2.u32 [g], {%v.y, 5};'
probe st-vector-list-int-constant-float  err 'st.global.v2.b32 [g], {%f, 5};'
probe st-vector-list-bits-float-constant ok  'st.global.v2.b32 [g], {%br, 0f3f800000};'
probe st-vector-list-int-float-constants err 'st.global.v2.b32 [g], {5, 0f3f800000};'
# DEVICE: D8
probe st-vector-float-wider              ok  'st.global.v2.f32 [g], {%bd, %bd};'
probe st-vector-bits-wider               ok  'st.global.v2.b32 [g], {%bd, %bd};'
# DEVICE: D8
probe st-vector-int-from-wider-bits  ok  'st.global.v2.u8 [g], {%br, %br};'
# DEVICE: D8
probe st-vector-int-from-bits-vector ok  'st.global.v2.u8 [g], %vb;'
probe st-vector-bits-from-wider-float ok 'st.global.v2.b16 [g], {%f, %f};'
probe st-vector-guard                  ok  '@%p st.global.v2.u32 [g], {%r, %r2};'
probe st-vector-generic                ok  'st.v2.u32 [%d], {%r, %r2};'
probe st-vector-local                  ok  'st.local.v4.u32 [l], %v;'
probe st-vector-shared                 ok  'st.shared.v4.u32 [s], %v;'
probe st-vector-const                  err 'st.const.v4.u32 [c], %v;'
# PART
probe st-vector-relaxed                ok  'st.relaxed.gpu.global.v2.u32 [g], {%r, %r2};'
probe st-acquire                     err 'st.acquire.gpu.global.u32 [g], %r;'
probe st-load-cache-operator         err 'st.global.ca.u32 [g], %r;'
probe st-prefetch-size               err 'st.global.L2::64B.u32 [g], %r;'

## ret: malformed

probe ret-operand                        err 'ret %r;'
probe ret-type                           err 'ret.u32;'

# STRICTER: the spec has `!` only on the third source of `set` and `setp`
probe mov-not-pred                   ok  'mov.pred %p, !%p2;'
probe mov-not-u32                    err 'mov.u32 %r, !%r2;'

## setp: comparisons and types

probe setp-eq-u32                  ok  'setp.eq.u32 %p, %r, %r;'
probe setp-eq-s32                  ok  'setp.eq.s32 %p, %s, %s;'
probe setp-eq-b32                  ok  'setp.eq.b32 %p, %br, %br;'
probe setp-eq-f32                  ok  'setp.eq.f32 %p, %f, %f;'
probe setp-eq-f64                  ok  'setp.eq.f64 %p, %fd, %fd;'
probe setp-ne-u32                  ok  'setp.ne.u32 %p, %r, %r;'
probe setp-ne-s32                  ok  'setp.ne.s32 %p, %s, %s;'
probe setp-ne-b32                  ok  'setp.ne.b32 %p, %br, %br;'
probe setp-ne-f32                  ok  'setp.ne.f32 %p, %f, %f;'
probe setp-ne-f64                  ok  'setp.ne.f64 %p, %fd, %fd;'
probe setp-lt-u32                  ok  'setp.lt.u32 %p, %r, %r;'
probe setp-lt-s32                  ok  'setp.lt.s32 %p, %s, %s;'
probe setp-lt-b32                  err 'setp.lt.b32 %p, %br, %br;'
probe setp-lt-f32                  ok  'setp.lt.f32 %p, %f, %f;'
probe setp-lt-f64                  ok  'setp.lt.f64 %p, %fd, %fd;'
probe setp-le-u32                  ok  'setp.le.u32 %p, %r, %r;'
probe setp-le-s32                  ok  'setp.le.s32 %p, %s, %s;'
probe setp-le-b32                  err 'setp.le.b32 %p, %br, %br;'
probe setp-le-f32                  ok  'setp.le.f32 %p, %f, %f;'
probe setp-le-f64                  ok  'setp.le.f64 %p, %fd, %fd;'
probe setp-gt-u32                  ok  'setp.gt.u32 %p, %r, %r;'
probe setp-gt-s32                  ok  'setp.gt.s32 %p, %s, %s;'
probe setp-gt-b32                  err 'setp.gt.b32 %p, %br, %br;'
probe setp-gt-f32                  ok  'setp.gt.f32 %p, %f, %f;'
probe setp-gt-f64                  ok  'setp.gt.f64 %p, %fd, %fd;'
probe setp-ge-u32                  ok  'setp.ge.u32 %p, %r, %r;'
probe setp-ge-s32                  ok  'setp.ge.s32 %p, %s, %s;'
probe setp-ge-b32                  err 'setp.ge.b32 %p, %br, %br;'
probe setp-ge-f32                  ok  'setp.ge.f32 %p, %f, %f;'
probe setp-ge-f64                  ok  'setp.ge.f64 %p, %fd, %fd;'
probe setp-lo-u32                  ok  'setp.lo.u32 %p, %r, %r;'
probe setp-lo-s32                  err 'setp.lo.s32 %p, %s, %s;'
probe setp-lo-b32                  err 'setp.lo.b32 %p, %br, %br;'
probe setp-lo-f32                  err 'setp.lo.f32 %p, %f, %f;'
probe setp-lo-f64                  err 'setp.lo.f64 %p, %fd, %fd;'
probe setp-ls-u32                  ok  'setp.ls.u32 %p, %r, %r;'
probe setp-ls-s32                  err 'setp.ls.s32 %p, %s, %s;'
probe setp-ls-b32                  err 'setp.ls.b32 %p, %br, %br;'
probe setp-ls-f32                  err 'setp.ls.f32 %p, %f, %f;'
probe setp-ls-f64                  err 'setp.ls.f64 %p, %fd, %fd;'
probe setp-hi-u32                  ok  'setp.hi.u32 %p, %r, %r;'
probe setp-hi-s32                  err 'setp.hi.s32 %p, %s, %s;'
probe setp-hi-b32                  err 'setp.hi.b32 %p, %br, %br;'
probe setp-hi-f32                  err 'setp.hi.f32 %p, %f, %f;'
probe setp-hi-f64                  err 'setp.hi.f64 %p, %fd, %fd;'
probe setp-hs-u32                  ok  'setp.hs.u32 %p, %r, %r;'
probe setp-hs-s32                  err 'setp.hs.s32 %p, %s, %s;'
probe setp-hs-b32                  err 'setp.hs.b32 %p, %br, %br;'
probe setp-hs-f32                  err 'setp.hs.f32 %p, %f, %f;'
probe setp-hs-f64                  err 'setp.hs.f64 %p, %fd, %fd;'
probe setp-equ-u32                 err 'setp.equ.u32 %p, %r, %r;'
probe setp-equ-s32                 err 'setp.equ.s32 %p, %s, %s;'
probe setp-equ-b32                 err 'setp.equ.b32 %p, %br, %br;'
probe setp-equ-f32                 ok  'setp.equ.f32 %p, %f, %f;'
probe setp-equ-f64                 ok  'setp.equ.f64 %p, %fd, %fd;'
probe setp-neu-u32                 err 'setp.neu.u32 %p, %r, %r;'
probe setp-neu-s32                 err 'setp.neu.s32 %p, %s, %s;'
probe setp-neu-b32                 err 'setp.neu.b32 %p, %br, %br;'
probe setp-neu-f32                 ok  'setp.neu.f32 %p, %f, %f;'
probe setp-neu-f64                 ok  'setp.neu.f64 %p, %fd, %fd;'
probe setp-ltu-u32                 err 'setp.ltu.u32 %p, %r, %r;'
probe setp-ltu-s32                 err 'setp.ltu.s32 %p, %s, %s;'
probe setp-ltu-b32                 err 'setp.ltu.b32 %p, %br, %br;'
probe setp-ltu-f32                 ok  'setp.ltu.f32 %p, %f, %f;'
probe setp-ltu-f64                 ok  'setp.ltu.f64 %p, %fd, %fd;'
probe setp-leu-u32                 err 'setp.leu.u32 %p, %r, %r;'
probe setp-leu-s32                 err 'setp.leu.s32 %p, %s, %s;'
probe setp-leu-b32                 err 'setp.leu.b32 %p, %br, %br;'
probe setp-leu-f32                 ok  'setp.leu.f32 %p, %f, %f;'
probe setp-leu-f64                 ok  'setp.leu.f64 %p, %fd, %fd;'
probe setp-gtu-u32                 err 'setp.gtu.u32 %p, %r, %r;'
probe setp-gtu-s32                 err 'setp.gtu.s32 %p, %s, %s;'
probe setp-gtu-b32                 err 'setp.gtu.b32 %p, %br, %br;'
probe setp-gtu-f32                 ok  'setp.gtu.f32 %p, %f, %f;'
probe setp-gtu-f64                 ok  'setp.gtu.f64 %p, %fd, %fd;'
probe setp-geu-u32                 err 'setp.geu.u32 %p, %r, %r;'
probe setp-geu-s32                 err 'setp.geu.s32 %p, %s, %s;'
probe setp-geu-b32                 err 'setp.geu.b32 %p, %br, %br;'
probe setp-geu-f32                 ok  'setp.geu.f32 %p, %f, %f;'
probe setp-geu-f64                 ok  'setp.geu.f64 %p, %fd, %fd;'
probe setp-num-u32                 err 'setp.num.u32 %p, %r, %r;'
probe setp-num-s32                 err 'setp.num.s32 %p, %s, %s;'
probe setp-num-b32                 err 'setp.num.b32 %p, %br, %br;'
probe setp-num-f32                 ok  'setp.num.f32 %p, %f, %f;'
probe setp-num-f64                 ok  'setp.num.f64 %p, %fd, %fd;'
probe setp-nan-u32                 err 'setp.nan.u32 %p, %r, %r;'
probe setp-nan-s32                 err 'setp.nan.s32 %p, %s, %s;'
probe setp-nan-b32                 err 'setp.nan.b32 %p, %br, %br;'
probe setp-nan-f32                 ok  'setp.nan.f32 %p, %f, %f;'
probe setp-nan-f64                 ok  'setp.nan.f64 %p, %fd, %fd;'
probe setp-u16                     ok  'setp.eq.u16 %p, %h, %h;'
probe setp-s16                     ok  'setp.lt.s16 %p, %sh, %sh;'
probe setp-b16                     ok  'setp.eq.b16 %p, %bh, %bh;'
probe setp-u64                     ok  'setp.lt.u64 %p, %d, %d;'
probe setp-b64                     ok  'setp.ne.b64 %p, %bd, %bd;'
probe setp-u8                      err 'setp.eq.u8 %p, %b, %b;'
probe setp-pred                    err 'setp.eq.pred %p, %p2, %p2;'
probe setp-b128                    err 'setp.eq.b128 %p, %q, %q;'
# PART: half precision (9.7.8.2)
probe setp-f16                     ok  'setp.eq.f16 %p, %fh, %fh;'
# PART
probe setp-bf16                    ok  'setp.lt.bf16 %p, %bh, %bh;'
# PART
probe setp-f16x2                   ok  'setp.lt.f16x2 %p|%p2, %br, %br;'

## setp: modifiers

probe setp-no-cmp                  err 'setp.u32 %p, %r, %r2;'
probe setp-no-type                 err 'setp.eq %p, %r, %r2;'
probe setp-two-types               err 'setp.lt.u32.u32 %p, %r, %r2;'
# modifiers come in any order
probe setp-type-first              ok  'setp.u32.eq %p, %r, %r2;'
probe setp-two-cmp                 err 'setp.eq.ne.u32 %p, %r, %r2;'
probe setp-ftz-f32                 ok  'setp.lt.ftz.f32 %p, %f, %f;'
probe setp-ftz-first               ok  'setp.ftz.lt.f32 %p, %f, %f;'
probe setp-ftz-last                ok  'setp.lt.f32.ftz %p, %f, %f;'
probe setp-ftz-f64                 err 'setp.lt.ftz.f64 %p, %fd, %fd;'
probe setp-ftz-u32                 err 'setp.lt.ftz.u32 %p, %r, %r;'
probe setp-ftz-twice               err 'setp.lt.ftz.ftz.f32 %p, %f, %f;'
# PART
probe setp-ftz-f16                 ok  'setp.lt.ftz.f16 %p, %fh, %fh;'
probe setp-rn                      err 'setp.lt.rn.f32 %p, %f, %f;'

## setp: destinations

probe setp-pair                    ok  'setp.lt.u32 %p|%p2, %r, %r2;'
# PART: which of the two results the register holds is not said
probe setp-pair-same               ok  'setp.lt.u32 %p|%p, %r, %r2;'
probe setp-bucket                  ok  'setp.lt.u32 _, %r, %r2;'
probe setp-bucket-first            ok  'setp.lt.u32 _|%p2, %r, %r2;'
probe setp-bucket-second           ok  'setp.lt.u32 %p|_, %r, %r2;'
probe setp-bucket-both             err 'setp.lt.u32 _|_, %r, %r2;'
# DEVICE: ptxas crashes (segmentation fault) on the next two, so they are not defined
probe setp-guarded-bucket          err '@%p2 setp.lt.u32 _, %r, %r2;'
probe setp-guarded-bucket-first    err '@%p2 setp.lt.u32 _|%p, %r, %r2;'
probe setp-guarded-bucket-second   ok  '@%p2 setp.lt.u32 %p|_, %r, %r2;'
probe setp-dst-u32                 err 'setp.lt.u32 %r, %r, %r2;'
probe setp-dst-b32                 err 'setp.lt.u32 %br, %r, %r2;'
probe setp-dst-comp                err 'setp.lt.u32 %v.x, %r, %r2;'
probe setp-dst-sreg                err 'setp.lt.u32 %is_explicit_cluster, %r, %r2;'

## setp: the Boolean operator and the third source

probe setp-and                     ok  'setp.lt.and.u32 %p, %r, %r2, %p2;'
probe setp-or                      ok  'setp.lt.or.u32 %p, %r, %r2, %p2;'
probe setp-xor                     ok  'setp.lt.xor.u32 %p, %r, %r2, %p2;'
# the third source may be one of the destinations
probe setp-or-pair                 ok  'setp.lt.or.u32 %p|%p2, %r, %r2, %p2;'
probe setp-and-not                 ok  'setp.lt.and.u32 %p, %r, %r2, !%p2;'
probe setp-bool-first              ok  'setp.and.lt.u32 %p, %r, %r2, %p2;'
probe setp-bool-after-type         ok  'setp.lt.u32.and %p, %r, %r2, %p2;'
probe setp-ftz-and                 ok  'setp.lt.and.ftz.f32 %p, %f, %f, %p2;'
probe setp-bool-no-c               err 'setp.lt.and.u32 %p, %r, %r2;'
probe setp-c-no-bool               err 'setp.lt.u32 %p, %r, %r2, %p2;'
probe setp-two-bool                err 'setp.lt.and.or.u32 %p, %r, %r2, %p2;'
probe setp-c-not-pred              err 'setp.lt.and.u32 %p, %r, %r2, %r;'
probe setp-c-const                 ok  'setp.lt.and.u32 %p, %r, %r2, 1;'
probe setp-c-sreg                  err 'setp.lt.and.u32 %p, %r, %r2, %is_explicit_cluster;'
probe setp-c-bucket                err 'setp.lt.and.u32 %p, %r, %r2, _;'
# rejected in linking: `!` goes with a predicate register only
probe setp-c-not-u32               err 'setp.lt.and.u32 %p, %r, %r2, !%r;'
probe setp-not-a                   err 'setp.lt.u32 %p, !%r, %r2;'

## setp: sources

probe setp-const                   ok  'setp.lt.u32 %p, %r, 5;'
probe setp-consts                  ok  'setp.lt.u32 %p, 3, 5;'
probe setp-neg-const               ok  'setp.lt.s32 %p, %s, -5;'
probe setp-float-const             ok  'setp.lt.f32 %p, %f, 1.5;'
probe setp-int-const-f32           err 'setp.lt.f32 %p, %f, 1;'
probe setp-float-const-u32         err 'setp.lt.u32 %p, %r, 1.5;'
probe setp-hexfloat                ok  'setp.lt.f32 %p, %f, 0f3f800000;'
probe setp-double-const-f32        ok  'setp.lt.f32 %p, %f, 0d3ff0000000000000;'
# STRICTER: ptxas zero-extends the 32 bits to a double (Const.toBits?)
probe setp-single-const-f64        ok  'setp.lt.f64 %p, %fd, 0f3f800000;'
probe setp-signed-unsigned         ok  'setp.lt.s32 %p, %r, %s;'
probe setp-bits-reg                ok  'setp.lt.u32 %p, %br, %r;'
probe setp-f32-bits-reg            ok  'setp.lt.f32 %p, %br, %f;'
probe setp-f32-int-reg             err 'setp.lt.f32 %p, %r, %f;'
probe setp-wide-reg                err 'setp.lt.u32 %p, %d, %r;'
probe setp-narrow-reg              err 'setp.lt.u32 %p, %h, %r;'
probe setp-comp-src                ok  'setp.lt.u32 %p, %v.x, %v.y;'
probe setp-sreg                    err 'setp.lt.u32 %p, %tid.x, %r;'
probe setp-vector                  err 'setp.lt.u32 %p, %w, %w;'
probe setp-var                     err 'setp.lt.u64 %p, %d, g;'
probe setp-two-operands            err 'setp.lt.u32 %p, %r;'
probe setp-guarded                 ok  '@%p2 setp.lt.u32 %p, %r, %r2;'

## setp: a constant as third source

probe setp-c-const-32              ok  'setp.lt.and.u32 %p, %r, %r2, 0xffffffff;'
probe setp-c-const-zero            ok  'setp.lt.and.u32 %p, %r, %r2, 0;'
probe setp-c-const-low-bits        ok  'setp.lt.and.u32 %p, %r, %r2, 0x100000001;'
probe setp-c-const-negative        ok  'setp.lt.and.u32 %p, %r, %r2, -1;'
# DEVICE: true by the spec, false on the device (pred-const.ptx in run.sh)
probe setp-c-const-high-only       ok  'setp.lt.and.u32 %p, %r, %r2, 0x100000000;'
# DEVICE
probe setp-c-const-high-negative   ok  'setp.lt.and.u32 %p, %r, %r2, -0x100000000;'
probe setp-c-const-float           err 'setp.lt.and.u32 %p, %r, %r2, 1.5;'

## setp and mov: a double NaN where a single is expected

probe setp-nan-double-const        ok  'setp.nan.f32 %p, %f, 0d7ff8000000000000;'
probe mov-nan-double-const         ok  'mov.f32 %f, 0d7ff8000000000000;'

## setp: the half-precision forms

# PART
probe setp-half-lt                 ok  'setp.lt.f16 %p, %bh, %fh;'
# PART
probe setp-half-nan-bf16x2         ok  'setp.nan.bf16x2 %p|%p2, %br, %br;'
# PART
probe setp-half-and                ok  'setp.eq.and.f16 %p, %fh, %fh, !%p2;'
# PART
probe setp-half-ftz-f16x2          ok  'setp.lt.ftz.f16x2 %p|%p2, %br, %br;'
probe setp-half-lo                 err 'setp.lo.f16 %p, %bh, %bh;'
probe setp-half-hs-bf16x2          err 'setp.hs.bf16x2 %p|%p2, %br, %br;'
probe setp-half-ftz-bf16           err 'setp.lt.ftz.bf16 %p, %bh, %bh;'
probe setp-half-ftz-bf16x2         err 'setp.lt.ftz.bf16x2 %p|%p2, %br, %br;'
probe setp-half-f16-u32            err 'setp.eq.f16 %p, %r, %r;'
probe setp-half-f16-u16            err 'setp.eq.f16 %p, %h, %h;'
probe setp-half-f16x2-f32          err 'setp.eq.f16x2 %p|%p2, %f, %f;'
probe setp-half-f16x2-b16          err 'setp.eq.f16x2 %p|%p2, %bh, %bh;'
probe setp-half-bf16-f16           err 'setp.eq.bf16 %p, %fh, %fh;'
probe setp-half-const              err 'setp.eq.f16 %p, %fh, 1.0;'
probe setp-half-f16-pair           err 'setp.eq.f16 %p|%p2, %fh, %fh;'
probe setp-half-bf16-pair          err 'setp.eq.bf16 %p|%p2, %bh, %bh;'
# STRICTER: the spec writes p|q for the types with two lanes
probe setp-half-f16x2-single       ok  'setp.eq.f16x2 %p, %br, %br;'
probe setp-half-dst-u32            err 'setp.eq.f16 %r, %fh, %fh;'
probe setp-half-two-operands       err 'setp.eq.f16 %p, %fh;'

## call: forms

probe call-reg                     ok  'call (%r), inc, (%r, %r2);'
# without a guard .uni promises nothing
probe call-uni                     ok  'call.uni (%r), inc, (%r, %r2);'
probe call-guarded                 ok  '@%p call (%r), inc, (%r, %r2);'
# PART
probe call-guarded-uni             ok  '@%p call.uni (%r), inc, (%r, %r2);'
# STRICTER
probe call-uni-twice               ok  'call.uni.uni (%r), inc, (%r, %r2);'
probe call-type                    err 'call.u32 (%r), inc, (%r, %r2);'
probe call-no-args                 ok  'call nop;'
probe call-empty-parens            ok  'call nop, ();'
probe call-empty-ret-parens        ok  'call (), nop, ();'
probe call-no-ret                  ok  'call noret, (%r);'
probe call-no-parens               err 'call %r, inc, (%r, %r2);'
probe call-three-lists             err 'call (%r), inc, (%r, %r2), (%r);'
probe call-label                   err 'L: call L;'
probe call-register-target         err 'call %d;'
# rejected in linking
probe call-unknown                 err 'call zzz;'
probe call-indirect-targets        ok  'T: .calltargets inc; call (%r), %d, (%r, %r2), T;'
probe call-indirect-b64            ok  'T: .calltargets inc; call (%r), %bd, (%r, %r2), T;'
# PART: a 32-bit address register under 64-bit addressing
probe call-indirect-u32-register   ok  'T: .calltargets inc; call (%r), %r2, (%r, %r2), T;'
probe call-indirect-float-register err 'T: .calltargets inc; call (%r), %fd, (%r, %r2), T;'
probe call-indirect-pred-register  err 'T: .calltargets inc; call (%r), %p, (%r, %r2), T;'
probe call-indirect-no-list        err 'call (%r), %d, (%r, %r2);'
probe call-indirect-function-with-list err 'T: .calltargets inc; call (%r), inc, (%r, %r2), T;'
probe call-indirect-mixed-list     err 'T: .calltargets inc, wide; call (%r), %d, (%r, %r2), T;'
probe call-indirect-args-mismatch  err 'T: .calltargets inc; call (%r), %d, (%r), T;'
probe call-indirect-type-mismatch  err 'T: .calltargets inc; call (%d), %d, (%r, %r2), T;'
probe call-indirect-no-args        ok  'T: .calltargets nop; call %d, T;'
probe call-indirect-empty-args     ok  'T: .calltargets nop; call %d, (), T;'
# PART: .uni promises that every thread has the same target
probe call-indirect-uni            ok  'T: .calltargets inc; call.uni (%r), %d, (%r, %r2), T;'
probe call-indirect-guarded        ok  'T: .calltargets inc; @%p call (%r), %d, (%r, %r2), T;'
# PART
probe call-indirect-guarded-uni    ok  'T: .calltargets inc; @%p call.uni (%r), %d, (%r, %r2), T;'
probe call-indirect-prototype      ok  'P: .callprototype (.param .u32 _) _ (.param .u32 _, .param .u32 _); call (%r), %d, (%r, %r2), P;'
probe call-indirect-prototype-reg  ok  'P: .callprototype (.reg .u32 _) _ (.reg .u32 _, .reg .u32 _); call (%r), %d, (%r, %r2), P;'
probe call-indirect-prototype-args-mismatch err 'P: .callprototype (.param .u32 _) _ (.param .u32 _, .param .u32 _); call (%r), %d, (%r), P;'
probe call-indirect-prototype-type-mismatch err 'P: .callprototype (.param .u32 _) _ (.param .u32 _, .param .u32 _); call (%d), %d, (%r, %r2), P;'
probe call-indirect-table          ok  '.global .u64 tb[2] = { inc, inc }; call (%r), %d, (%r, %r2), tb;'
probe call-indirect-table-const    ok  '.const .u64 tb[2] = { inc, inc }; call (%r), %d, (%r, %r2), tb;'
probe call-indirect-table-short    ok  '.global .u64 tb[2] = { inc }; call (%r), %d, (%r, %r2), tb;'
probe call-indirect-table-plain    err '.global .u64 tb[2] = { 1, 2 }; call (%r), %d, (%r, %r2), tb;'
probe call-indirect-table-mixed    err '.global .u64 tb[2] = { inc, 7 }; call (%r), %d, (%r, %r2), tb;'
probe call-indirect-table-args-mismatch err '.global .u64 tb[2] = { inc, inc }; call (%r), %d, (%r), tb;'
probe call-indirect-table-mixed-functions err '.global .u64 tb[2] = { inc, wide }; call (%r), %d, (%r, %r2), tb;'
probe call-indirect-table-one      ok  '.global .u64 tb[1] = { nop }; call %d, tb;'
probe call-indirect-table-unsized  ok  '.global .u64 tb[] = { nop, nop }; call %d, tb;'
probe call-indirect-table-scalar   err '.global .u64 tb = nop; call %d, tb;'
probe call-indirect-table-2d       err '.global .u64 tb[2][2] = { {nop, nop}, {nop, nop} }; call %d, tb;'
# STRICTER: "all functions must have the same type signature" (11.4.2); ptxas checks only
# the operands against each function, and the constant fits both
probe call-indirect-list-signatures ok 'T: .calltargets noret, noret64; call %d, (1), T;'
# STRICTER
probe call-indirect-list-signatures-unused ok 'T: .calltargets noret, noret64;'
probe call-indirect-list-constant  ok  'T: .calltargets noret, noret; call %d, (1), T;'
# STRICTER: the functions of flist have one type signature (9.7.14.5)
probe call-indirect-table-signatures ok '.global .u64 tb[2] = { noret, noret64 }; call %d, (1), tb;'
probe call-indirect-prototype-constant ok 'P: .callprototype _ (.reg .u64 _); call %d, (1), P;'

## call: what can be an argument or take a return value

probe call-const                   ok  'call (%r), inc, (%r, 4);'
# STRICTER: the spec has no bit bucket for a return value
probe call-ret-bucket              ok  'call (_), inc, (%r, %r2);'
probe call-arg-bucket              err 'call (%r), inc, (_, %r2);'
probe call-arg-component           err 'call (%r), inc, (%v.x, %r2);'
probe call-ret-component           err 'call (%v.x), inc, (%r, %r2);'
probe call-arg-special-register    err 'call (%r), inc, (%laneid, %r2);'
# ptxas crashes
probe call-const-ret               err 'call (5), inc, (%r, %r2);'
probe call-arg-global              err 'call (%r), inc, (g, %r2);'
probe call-arg-local               err 'call (%r), inc, (l, %r2);'
probe call-arg-offset              err 'call (%r), inc, (pa+4, %r2);'

## call: the call matches the function

probe call-too-few                 err 'call (%r), inc, (%r);'
probe call-too-many                err 'call (%r), inc, (%r, %r, %r);'
probe call-ret-missing             err 'call inc, (%r, %r2);'
probe call-ret-extra               err 'call (%r), noret, (%r);'
probe call-two-rets                err 'call (%r, %r2), inc, (%r, %r2);'
# compatible types (5.2.1)
probe call-arg-signed              ok  'call (%r), inc, (%s, %r2);'
probe call-arg-bits                ok  'call (%r), inc, (%br, %r2);'
probe call-arg-float               err 'call (%r), inc, (%f, %r2);'
probe call-arg-wide                err 'call (%r), inc, (%d, %r2);'
probe call-arg-narrow              err 'call (%r), inc, (%h, %r2);'
probe call-ret-signed              ok  'call (%s), inc, (%r, %r2);'
probe call-ret-float               err 'call (%f), inc, (%r, %r2);'
probe call-ret-wide                err 'call (%d), inc, (%r, %r2);'
probe call-bits-for-f32            ok  'call (%f), finc, (%br);'
probe call-vector                  ok  'call (%w), vec, (%w);'
probe call-vector-size             err 'call (%w), vec, (%v);'
probe call-wide                    ok  'call (%d), wide, (%d);'
probe call-wide-const              ok  'call (%d), wide, (0x123456789);'
probe call-const-negative          ok  'call (%r), inc, (%r, -1);'
# a constant is cut to the type
probe call-const-too-big           ok  'call (%r), inc, (0x123456789, %r2);'
probe call-const-float-for-u32     err 'call (%r), inc, (%r, 1.5);'
probe call-const-float             ok  'call (%f), finc, (2.5);'
probe call-const-int-for-f32       err 'call (%f), finc, (2);'
probe call-const-hexfloat          ok  'call (%f), finc, (0f3f800000);'
# a kernel is not called
probe call-kernel                  err 'call k, (%d, %r);'
# a parameter of the caller is not passed on as it is
probe call-arg-kernel-param        err 'call (%r), inc, (n, %r2);'

## call: `.param` variables as arguments and results

probe call-param-arg               ok  'st.param.u32 [pa], %r; call (%r), inc, (pa, %r2);'
probe call-param-ret               ok  'call (pr1), inc, (%r, %r2); ld.param.u32 %r, [pr1];'
probe call-reg-for-param           ok  'call (%r), pinc, (%r);'
probe call-param-for-param         ok  'st.param.u32 [pa], %r; call (pr1), pinc, (pa); ld.param.u32 %r, [pr1];'
probe call-const-for-param         ok  'call (pr1), pinc, (7); ld.param.u32 %r, [pr1];'
probe call-param-wrong-type        err 'st.param.f32 [pf], %f; call (pr1), pinc, (pf);'
probe call-param-signed            ok  'st.param.s32 [ps], %s; call (%r), inc, (ps, %r2);'
probe call-array                   ok  'call (bigr), arr, (big);'
probe call-array-misaligned        err 'call (bigr), arr, (mis);'
probe call-array-small             err 'call (bigr), arr, (small8);'
probe call-array-reg               err 'call (bigr), arr, (%d);'
probe call-array-for-scalar        err 'call (pr1), pinc, (ua);'
probe call-u32-array               ok  'call (pr1), uarr, (ua);'
# the alignment written is the default one
probe call-u32-array-align         ok  'call (pr1), uarr, (ua4);'
probe call-u32-array-align8        err 'call (pr1), uarr, (ua8);'
probe call-scalar-for-array        err 'call (pr1), uarr, (pa);'
# one variable as argument and for the result
probe call-same-var                ok  'call (pa), pinc, (pa);'

## call: where the stores and loads of `.param` variables stand (7.1)

probe call-st-twice                ok  'st.param.u32 [pa], %r; st.param.u32 [pa], %r2; call (pr1), pinc, (pa);'
probe call-ld-twice                ok  'call (pr1), pinc, (pa); ld.param.u32 %r, [pr1]; ld.param.u32 %r2, [pr1];'
probe call-st-bytes                ok  'st.param.u8 [big+3], %b; call (bigr), arr, (big); ld.param.u8 %r, [bigr+2];'
# a vector store passes an argument like a scalar one
probe call-st-vector               ok  'st.param.v2.u32 [big], {%r, %r2}; call (bigr), arr, (big);'
# a vector load collects a result like a scalar one
probe call-ld-vector               ok  'call (bigr), arr, (big); ld.param.v2.u32 {%r, %r2}, [bigr];'
# DEVICE: the low bits by the spec; the device converts a known float constant (param-store.ptx)
probe call-st-wider-register       ok  'st.param.u32 [pa], %d; call (pr1), pinc, (pa);'
probe call-guarded-with-param      ok  'st.param.u32 [pa], %r; @%p call (pr1), pinc, (pa); ld.param.u32 %r, [pr1];'
probe call-st-guarded              err '@%p st.param.u32 [pa], %r; call (pr1), pinc, (pa);'
probe call-ld-guarded              err 'call (pr1), pinc, (pa); @%p ld.param.u32 %r, [pr1];'
# accepted; when executed, the store runs over the end of the variable, which is undefined
probe call-st-too-wide             ok  'st.param.u64 [pa], %d; call (pr1), pinc, (pa);'
# STRICTER: an instruction between the store and the call
probe call-st-apart                ok  'st.param.u32 [pa], %r; add.u32 %r, %r, 1; call (pr1), pinc, (pa); ld.param.u32 %r, [pr1];'
# STRICTER: an instruction between the call and the load
probe call-ld-apart                ok  'st.param.u32 [pa], %r; call (pr1), pinc, (pa); add.u32 %r2, %r2, 1; ld.param.u32 %r, [pr1];'
# STRICTER: a branch goes to the call
probe call-st-label-between        ok  'st.param.u32 [pa], %r; L: call (pr1), pinc, (pa); ld.param.u32 %r, [pr1]; bra L;'
# a label no branch goes to changes nothing
probe call-label-not-a-target      ok  'st.param.u32 [pa], %r; L: call (pr1), pinc, (pa); ld.param.u32 %r, [pr1];'
# STRICTER
probe call-st-without-call         ok  'st.param.u32 [pa], %r;'
# STRICTER: a store to a variable that receives a result
probe call-st-to-result            ok  'st.param.u32 [pr1], %r; call (pr1), pinc, (pa);'
# ptxas crashes
probe call-ld-from-argument        err 'st.param.u32 [pa], %r; call (pr1), pinc, (pa); ld.param.u32 %r, [pa];'
# ptxas crashes
probe call-ld-before               err 'ld.param.u32 %r, [pr1]; call (pr1), pinc, (pa);'

## call: the parameters of a function, in its body

probef callee-st-result             ok  'st.param.u32 [res], %x;'
# the rule against guards is for the call site
probef callee-st-result-guarded     ok  '@%p st.param.u32 [res], %x;'
probef callee-ld-input-guarded      ok  '@%p ld.param.u32 %x, [a];'
# a parameter is not written
probef callee-st-input              err 'st.param.u32 [a], %x;'
# a return value is not read
probef callee-ld-result             err 'st.param.u32 [res], %x; ld.param.u32 %x, [res];'

## call: the alignment of a value in parameter memory

probem call-aligned-both                  ok  '.func f (.param .align 8 .u32 a) { ret; }' '.param .align 8 .u32 x; call f, (x);'
probem call-aligned-formal                err '.func f (.param .align 8 .u32 a) { ret; }' '.param .u32 x; call f, (x);'
# a register has the alignment of its type
probem call-aligned-formal-register       err '.func f (.param .align 8 .u32 a) { ret; }' 'call f, (%r);'
# a constant has no alignment
probem call-aligned-formal-const          ok  '.func f (.param .align 8 .u32 a) { ret; }' 'call f, (5);'
probem call-aligned-argument              err '.func f (.param .u32 a) { ret; }' '.param .align 8 .u32 x; call f, (x);'
probem call-aligned-argument-register-formal err '.func f (.reg .u32 %a) { ret; }' '.param .align 8 .u32 x; call f, (x);'
# the alignment written is the default one
probem call-aligned-default               ok  '.func f (.param .align 4 .u32 a) { ret; }' '.param .u32 x; call f, (x);'

## call: arrays

# the same size, other dimensions
probem call-array-dimensions              err '.func f (.param .u32 a[4]) { ret; }' '.param .u32 x[2][2]; call f, (x);'
# an array of one element is not a value
probem call-array-one-element             err '.func f (.param .u32 a[1]) { ret; }' '.param .u32 x; call f, (x);'
probem call-array-signed                  err '.func f (.param .u32 a[2]) { ret; }' '.param .s32 x[2]; call f, (x);'
# STRICTER: "matching type" (7.1); ptxas takes an array of a bit type
probem call-array-bits                    ok  '.func f (.param .u32 a[2]) { ret; }' '.param .b32 x[2]; call f, (x);'
# STRICTER
probem call-array-bytes-for-words         ok  '.func f (.param .align 4 .b8 a[8]) { ret; }' '.param .u32 x[2]; call f, (x);'
# accepted; the kernel has no semantics yet for a parameter without a size
probem call-array-unsized                 ok  '.func f (.param .u32 a[]) { ret; }' '.param .u32 x[4]; call f, (x);'

## call: values of less than 32 bits

# ptxas: "passing predicate, 8-bit and 16-bit parameters to device functions is not supported"
probem call-param-u8                      err '.func f (.param .u8 a) { ret; }' 'call f, (300);'
probem call-param-u16-var                 err '.func f (.param .u16 a) { ret; }' '.param .u16 x; call f, (x);'

## call: vectors and constants

# STRICTER: a constant is not a vector
probem call-vector-const                  ok  '.func f (.reg .v2 .u32 %a) { ret; }' 'call f, (5);'
# ptxas crashes
probem call-scalar-for-vector             err '.func f (.reg .v2 .u32 %a) { ret; }' 'call f, (%d);'
# STRICTER: the device passes 0 (call-const.ptx in run.sh)
probem call-const-float-for-b32           ok  '.func f (.reg .b32 %a) { ret; }' 'call f, (2.5);'
# STRICTER: the device passes the 32 bits, zero-extended
probem call-const-single-for-f64          ok  '.func f (.reg .f64 %a) { ret; }' 'call f, (0f40200000);'
probem call-const-double-for-f32          ok  '.func f (.reg .f32 %a) { ret; }' 'call f, (0d4004000000000000);'
probem call-const-for-b64                 ok  '.func f (.reg .b64 %a) { ret; }' 'call f, (7);'

## Register parameters of less than 32 bits (7.1)

# STRICTER: ptxas accepts the declaration and fails when the function is called
probem sig-reg-u16-defined                ok  '.func f (.reg .u16 %a) { ret; }' ''
probem sig-reg-u16-called                 err '.func f (.reg .u16 %a) { ret; }' 'call f, (%h);'
probem sig-reg-pred-called                err '.func f (.reg .pred %a) { ret; }' 'call f, (%p);'
# STRICTER
probem sig-ret-u16-defined                ok  '.func (.reg .u16 %res) f () { ret; }' ''

## fma: rounding, modifiers and types

probe fma-rn-f32                   ok  'fma.rn.f32 %f, %f, %f, %f;'
probe fma-rn-f64                   ok  'fma.rn.f64 %fd, %fd, %fd, %fd;'
probe fma-rz-f32                   ok  'fma.rz.f32 %f, %f, %f, %f;'
probe fma-rz-f64                   ok  'fma.rz.f64 %fd, %fd, %fd, %fd;'
probe fma-rm-f32                   ok  'fma.rm.f32 %f, %f, %f, %f;'
probe fma-rm-f64                   ok  'fma.rm.f64 %fd, %fd, %fd, %fd;'
probe fma-rp-f32                   ok  'fma.rp.f32 %f, %f, %f, %f;'
probe fma-rp-f64                   ok  'fma.rp.f64 %fd, %fd, %fd, %fd;'
# there is no default rounding mode
probe fma-no-rounding              err 'fma.f32 %f, %f, %f, %f;'
probe fma-two-roundings            err 'fma.rn.rz.f32 %f, %f, %f, %f;'
probe fma-rn-twice                 err 'fma.rn.rn.f32 %f, %f, %f, %f;'
probe fma-rna                      err 'fma.rna.f32 %f, %f, %f, %f;'
probe fma-ftz                      ok  'fma.rn.ftz.f32 %f, %f, %f, %f;'
probe fma-sat                      ok  'fma.rn.sat.f32 %f, %f, %f, %f;'
probe fma-ftz-sat                  ok  'fma.rn.ftz.sat.f32 %f, %f, %f, %f;'
# modifiers come in any order
probe fma-order                    ok  'fma.f32.ftz.rn %f, %f, %f, %f;'
probe fma-ftz-twice                err 'fma.rn.ftz.ftz.f32 %f, %f, %f, %f;'
# STRICTER
probe fma-sat-twice                ok  'fma.rn.sat.sat.f32 %f, %f, %f, %f;'
probe fma-ftz-f64                  err 'fma.rn.ftz.f64 %fd, %fd, %fd, %fd;'
probe fma-sat-f64                  err 'fma.rn.sat.f64 %fd, %fd, %fd, %fd;'
# PART
probe fma-f32x2                    ok  'fma.rn.f32x2 %bd, %bd, %bd, %bd;'
# PART: half precision (9.7.4.4)
probe fma-f16                      ok  'fma.rn.f16 %fh, %fh, %fh, %fh;'
# PART
probe fma-bf16                     ok  'fma.rn.bf16 %bh, %bh, %bh, %bh;'
# PART: mixed precision (9.7.5.3)
probe fma-mixed                    ok  'fma.rn.f32.f16 %f, %fh, %fh, %f;'
probe fma-u32                      err 'fma.rn.u32 %r, %r, %r, %r;'
probe fma-bits-type                err 'fma.rn.b32 %br, %br, %br, %br;'
probe fma-no-type                  err 'fma.rn %f, %f, %f, %f;'
probe fma-two-types                err 'fma.rn.f32.f32 %f, %f, %f, %f;'

## fma: operands

# a .b32 register goes with .f32
probe fma-bits-registers           ok  'fma.rn.f32 %br, %br, %f, %br;'
probe fma-b64-registers            ok  'fma.rn.f64 %bd, %bd, %fd, %bd;'
probe fma-u32-source               err 'fma.rn.f32 %f, %r, %f, %f;'
probe fma-u32-destination          err 'fma.rn.f32 %r, %f, %f, %f;'
probe fma-f64-source-in-f32        err 'fma.rn.f32 %f, %fd, %f, %f;'
probe fma-constants                ok  'fma.rn.f32 %f, %f, 2.5, 0f3f800000;'
probe fma-all-constants            ok  'fma.rn.f32 %f, 1.5, 2.5, 3.5;'
probe fma-integer-constant         err 'fma.rn.f32 %f, %f, 2, %f;'
probe fma-double-constant          ok  'fma.rn.f32 %f, %f, 0d4004000000000000, %f;'
# STRICTER: ptxas zero-extends the 32 bits
probe fma-single-constant-f64      ok  'fma.rn.f64 %fd, %fd, 0f40200000, %fd;'
probe fma-special-register         err 'fma.rn.f32 %f, %clock, %f, %f;'
probe fma-bucket                   err 'fma.rn.f32 _, %f, %f, %f;'
probe fma-variable                 err 'fma.rn.f32 %f, %f, g, %f;'
probe fma-three-operands           err 'fma.rn.f32 %f, %f, %f;'
probe fma-five-operands            err 'fma.rn.f32 %f, %f, %f, %f, %f;'
probe fma-guarded                  ok  '@%p fma.rn.f32 %f, %f, %f, %f;'
probe fma-component-source         ok  'fma.rn.f32 %f, %vb.x, %vb.y, %f;'
# PART: not compared with the device (docs/deviations.md, D1 and D2)
probe fma-component-destination    ok  'fma.rn.f32 %vb.x, %f, %f, %f;'

## fma: the other families (half precision, packed, mixed precision)

# half precision has .rn only
probe fma-half-rz                  err 'fma.rz.f16 %fh, %fh, %fh, %fh;'
# PART
probe fma-half-ftz-sat             ok  'fma.rn.ftz.sat.f16 %fh, %bh, %fh, %fh;'
# PART
probe fma-half-relu                ok  'fma.rn.relu.f16 %fh, %fh, %fh, %fh;'
probe fma-half-relu-sat            err 'fma.rn.sat.relu.f16 %fh, %fh, %fh, %fh;'
# PART
probe fma-half-oob                 ok  'fma.rn.oob.relu.f16 %fh, %fh, %fh, %fh;'
probe fma-half-u16-register        err 'fma.rn.f16 %fh, %h, %fh, %fh;'
probe fma-half-constant            err 'fma.rn.f16 %fh, %fh, 1.0, %fh;'
# PART
probe fma-f16x2                    ok  'fma.rn.f16x2 %br, %br, %br, %br;'
probe fma-f16x2-f32-register       err 'fma.rn.f16x2 %br, %f, %br, %br;'
probe fma-bf16-ftz                 err 'fma.rn.ftz.bf16 %bh, %bh, %bh, %bh;'
probe fma-bf16-sat                 err 'fma.rn.sat.bf16 %bh, %bh, %bh, %bh;'
# PART
probe fma-bf16-relu                ok  'fma.rn.relu.bf16 %bh, %bh, %bh, %bh;'
probe fma-bf16-f16-register        err 'fma.rn.bf16 %bh, %fh, %bh, %bh;'
# STRICTER: the spec has .rn only
probe fma-bf16-rz                  ok  'fma.rz.bf16 %bh, %bh, %bh, %bh;'
# PART
probe fma-f32x2-ftz                ok  'fma.rz.ftz.f32x2 %bd, %bd, %bd, %bd;'
probe fma-f32x2-sat                err 'fma.rn.sat.f32x2 %bd, %bd, %bd, %bd;'
probe fma-f32x2-f64-register       err 'fma.rn.f32x2 %bd, %fd, %bd, %bd;'
probe fma-f32x2-constant           err 'fma.rn.f32x2 %bd, %bd, 1.0, %bd;'
probe fma-relu-f32                 err 'fma.rn.relu.f32 %f, %f, %f, %f;'
probe fma-oob-f32                  err 'fma.rn.oob.f32 %f, %f, %f, %f;'
# PART
probe fma-mixed-sat                ok  'fma.rn.sat.f32.f16 %f, %fh, %fh, %f;'
# PART
probe fma-mixed-bf16               ok  'fma.rz.f32.bf16 %f, %bh, %bh, %f;'
# PART
probe fma-mixed-constant           ok  'fma.rn.f32.f16 %f, %fh, %fh, 1.0;'
probe fma-mixed-ftz                err 'fma.rn.ftz.f32.f16 %f, %fh, %fh, %f;'
# the text of the spec makes the rounding mode optional here; ptxas requires it
probe fma-mixed-no-rounding        err 'fma.f32.f16 %f, %fh, %fh, %f;'
probe fma-mixed-operands           err 'fma.rn.f32.f16 %f, %f, %fh, %f;'
probe fma-mixed-f64                err 'fma.rn.f64.f16 %fd, %fh, %fh, %fd;'
# PART: in the spec (9.7.5.3); the ptxas of CUDA 13.2 does not know it
probe fma-mixed-packed             err 'fma.rn.f32x2.f16x2.f32x2.f32x2 %bd, %br, %bd, %bd;'

## bra

probe bra                          ok  'bra L; L:'
# without a guard `.uni` promises nothing
probe bra-uni                      ok  'bra.uni L; L:'
probe bra-guarded                  ok  '@%p bra L; L:'
probe bra-guarded-not              ok  '@!%p bra L; L:'
# PART: the promise is about the other threads of the warp
probe bra-guarded-uni              ok  '@%p bra.uni L; L:'
probe bra-back                     ok  'L: bra L;'
# a label with no instruction after it
probe bra-end-label                ok  'bra L; mov.u32 %r, 1; ret; L:'
# STRICTER
probe bra-uni-twice                ok  'bra.uni.uni L; L:'
probe bra-reg                      err 'bra %r;'
probe bra-func                     err 'bra k;'
probe bra-variable                 err 'bra g;'
probe bra-const                    err 'bra 4;'
probe bra-brackets                 err 'bra [L]; L:'
probe bra-two                      err 'bra L, L; L:'
probe bra-none                     err 'bra;'
probe bra-type                     err 'bra.u32 L; L:'
# rejected in linking
probe bra-unknown-label            err 'bra Lx;'

## Opcodes

# PART: an opcode of PTX that no file defines yet
probe opcode-not-defined                 ok  'sub.u32 %r, %r, %r2;'
probe opcode-unknown                     err 'frobnicate.u32 %r, %r;'

rm -rf "$dir"
exit $fail
