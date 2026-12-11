#!/usr/bin/env bash
# Asks ptxas which forms of the instructions it accepts, and compares the answers with what
# was observed on 2026-11-25 with CUDA 13.2. No GPU is needed. These are the cases behind
# the decoders in `PTXLean/Instructions/`, one section for each instruction; each case has
# an example under the same name in the file of its instruction in `Tests/Instructions/`.
#
# A decoder gives one of three answers: accepted, invalid, or valid PTX that is not defined
# (`unsupported`). Where ptxas rejects, the decoder says invalid. Where ptxas accepts, the
# decoder accepts, unless the case is marked:
#   PART    the form is valid PTX that is not defined yet (a few of these this ptxas
#           rejects, because it does not know a form of a later PTX version or because its
#           target has no 32-bit addressing; the comment says so);
#   DEVICE  the form is valid PTX, but the device does not do what the spec says
#           (docs/deviations.md), so it is not defined;
#   STRICTER  ptxas accepts what the syntax of the spec does not have; the decoder says
#           invalid;
#   TARGET  ptxas rejects the case for the target of the probe; the decoder accepts it
#           and names a feature, which the feature table decides for a target;
#   NEWER   ptxas rejects the case because it does not know a form of a later PTX version
#           that the spec has; the decoder accepts it and names a feature, which the feature
#           table gives the version of;
#   COARSE  ptxas rejects the case for a reason the decoder does not see (whether a
#           `.param` variable is a parameter, whether a variable is an array, whether the
#           instruction is in a kernel); the decoder says not defined.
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
# %fd (.f64), %br (.b32), %h (.u16), %p (.pred); TEXMODE=texmode_independent adds that
# option to the target
probem() {
  local name="$1" want="$2" got msg
  cat > "$dir/$name.ptx" <<P
.version 9.2
.target sm_120${TEXMODE:+, $TEXMODE}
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

# probet NAME ok|err TARGET INSTRUCTION  -- a module for an old target, which the kernel
# of `probe` does not fit (`.b128` needs sm_70): PTX 7.0, and a kernel with the registers
# %bh (.b16), %br (.b32) and %fh (.f16). ptxas does not assemble for a target below sm_75,
# but it checks a module that names one; it is told to assemble for sm_120.
probet() {
  local name="$1" want="$2" got msg
  cat > "$dir/$name.ptx" <<P
.version 7.0
.target $3
.address_size 64
.visible .entry k() {
  .reg .b16 %bh; .reg .b32 %br; .reg .f16 %fh;
  $4
  ret;
}
P
  if msg="$("$PTXAS" -arch=sm_120 -o /dev/null "$dir/$name.ptx" 2>&1)"; then got=ok; else got=err; fi
  msg="$(grep -oE '(error|fatal) *: .*' <<<"$msg" | head -1)"
  if [[ "$got" != "$want" ]]; then echo "FAIL  $name: expected $want, got $got   $msg"; fail=1; return; fi
  if [[ -n "$verbose" && "$got" == err ]]; then echo "ok    $name   ($msg)"; else echo "ok    $name"; fi
}

# probev NAME ok|err VERSION TARGET INSTRUCTION  -- a module of that PTX version and
# target, without `.address_size` before PTX 2.3, which does not have it; a kernel with the
# registers %f (.f32), %p (.pred), and %fd (.f64) if the instruction names it. ptxas is told
# to assemble for sm_120, and takes a module that names sm_10 to sm_13.
probev() {
  local name="$1" want="$2" got msg asz=".address_size 64" fd=""
  case "$3" in 1.*|2.[0-2]) asz="" ;; esac
  [[ "$5" == *%fd* ]] && fd=".reg .f64 %fd;"
  cat > "$dir/$name.ptx" <<P
.version $3
.target $4
$asz
.entry k() {
  .reg .f32 %f; .reg .pred %p; $fd
  $5
  ret;
}
P
  if msg="$("$PTXAS" -arch=sm_120 -o /dev/null "$dir/$name.ptx" 2>&1)"; then got=ok; else got=err; fi
  msg="$(grep -oE '(error|fatal) *: .*' <<<"$msg" | head -1)"
  if [[ "$got" != "$want" ]]; then echo "FAIL  $name: expected $want, got $got   $msg"; fail=1; return; fi
  if [[ -n "$verbose" && "$got" == err ]]; then echo "ok    $name   ($msg)"; else echo "ok    $name"; fi
}

# probe NAME ok|err INSTRUCTION  -- the instruction goes into a kernel with these registers;
# the target is sm_120, or the one TARGET names; EXTRA adds declarations
probe() {
  local name="$1" want="$2" got msg
  cat > "$dir/$name.ptx" <<P
.version 9.2
.target ${TARGET:-sm_120}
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
  .reg .v2 .b64 %vd; .reg .v2 .b16 %vh; .reg .f16x2 %hx; .reg .v4 .f32 %vf;
  ${EXTRA:-}
  $3
  ret;
}
P
  if msg="$("$PTXAS" -arch="${TARGET:-sm_120}" -o /dev/null "$dir/$name.ptx" 2>&1)"; then got=ok; else got=err; fi
  msg="$(grep -oE '(error|fatal) *: .*' <<<"$msg" | head -1)"
  if [[ "$got" != "$want" ]]; then echo "FAIL  $name: expected $want, got $got   $msg"; fail=1; return; fi
  if [[ -n "$verbose" && "$got" == err ]]; then echo "ok    $name   ($msg)"; else echo "ok    $name"; fi
}

# probeh NAME ok|err INSTRUCTION  -- probe, with two more registers: %vfh `.v2 .f16` and
# %vhx `.v2 .f16x2` (the half-precision cases; Tests/Instructions/AddHalf.lean declares them)
probeh() { EXTRA='.reg .v2 .f16 %vfh; .reg .v2 .f16x2 %vhx;' probe "$@"; }

## add: types and `.sat`

probe add-u32                 ok  'add.u32 %r, %r, %r2;'
probe add-s64                 ok  'add.s64 %d, %d, 1;'
probe add-u8                  err 'add.u8 %b, %b, %b;'
probe add-bits-type           err 'add.b32 %br, %br, %br;'
probe add-pred                err 'add.pred %p, %p, %p2;'
probe add-sat-s32             ok  'add.sat.s32 %s, %s, 1;'
probe add-s32-sat             ok  'add.s32.sat %s, %s, 1;'
# DEVICE: D14: two constants as sources of `add.sat.s32`
probe add-sat-constants       ok  'add.sat.s32 %s, -2147483648, 1;'
probe add-sat-constant-first  ok  'add.sat.s32 %s, -2147483648, %s;'
probe add-sat-s16             err 'add.sat.s16 %sh, %sh, 1;'
probe add-sat-s64             err 'add.sat.s64 %d, %d, 1;'
# TARGET: from PTX 9.2 on sm_107f and sm_120f and higher in their families; the probes
# are for sm_120, where ptxas rejects it. The decoder accepts it and names a feature.
probe add-sat-u32             err 'add.sat.u32 %r, %r, 1;'
TARGET=sm_120f probe add-sat-u32-family      ok  'add.sat.u32 %r, %r, 1;'
TARGET=sm_120a probe add-sat-u32-arch        ok  'add.sat.u32 %r, %r, 1;'
TARGET=sm_121f probe add-sat-u32-higher      ok  'add.sat.u32 %r, %r, 1;'
TARGET=sm_100f probe add-sat-u32-other-family err 'add.sat.u32 %r, %r, 1;'
TARGET=sm_120f probe add-sat-u32-modifier-last ok 'add.u32.sat %r, %r, %r2;'
TARGET=sm_120f probe add-sat-u16             err 'add.sat.u16 %h, %h, %h;'
TARGET=sm_120f probe add-sat-u64             err 'add.sat.u64 %d, %d, %d;'
# DEVICE: D2
TARGET=sm_120f probe add-sat-u32-component   ok  'add.sat.u32 %v.x, %r, %r2;'
# without a rounding modifier, where the assembler may fuse it
probe add-f32                 ok  'add.f32 %f, %f, %f;'
probe add-rounded             ok  'add.rn.f32 %f, %f, %f;'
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
# STRICTER
probe mov-f64-single-constant ok 'mov.f64 %fd, 0f3f800000;'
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
# without a rounding modifier (9.7.5.1)
probe add-mixed-precision                ok  'add.f32.f16 %f, %fh, %f;'
probe add-mixed-precision-rounded        ok  'add.rn.f32.f16 %f, %fh, %f;'
probe add-two-types                      err 'add.f32.f32 %f, %f, %f;'
probe add-f16                            ok  'add.f16 %fh, %fh, %fh;'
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

probe add-f32x2                      ok  'add.rn.f32x2 %bd, %bd, %bd;'
probe add-f32x2-ftz                  ok  'add.rn.ftz.f32x2 %bd, %bd, %bd;'
probe add-f32x2-unrounded            ok  'add.f32x2 %bd, %bd, %bd;'
probe add-f32x2-sat                  err 'add.rn.sat.f32x2 %bd, %bd, %bd;'
probe add-f32x2-f64-register         err 'add.rn.f32x2 %bd, %fd, %bd;'
probe add-f32x2-constant             err 'add.rn.f32x2 %bd, %bd, 1.0;'
# a component of a `.v2 .b64` register is a `.b64` register like any other
probe add-f32x2-component-source     ok  'add.rn.f32x2 %bd, %vd.x, %vd.y;'
probe add-f32x2-component-destination ok 'add.rn.f32x2 %vd.x, %bd, %bd;'
probe add-f32x2-component-narrow     err 'add.rn.f32x2 %bd, %vb.x, %bd;'
probe add-f32x2-vector               err 'add.rn.f32x2 %bd, %vd, %bd;'

## copysign (9.7.3.2); examples in Tests/Instructions/CopySign.lean

# the forms of the section, and its examples `copysign.f32 x, y, z;` and `copysign.f64 A, B, C;`
probe copysign-f32                           ok  'copysign.f32 %f, %f, %f;'
probe copysign-f64                           ok  'copysign.f64 %fd, %fd, %fd;'
# modifiers: the section has none but the type
probe copysign-ftz                           err 'copysign.ftz.f32 %f, %f, %f;'
probe copysign-ftz-after-type                err 'copysign.f32.ftz %f, %f, %f;'
probe copysign-f64-ftz                       err 'copysign.ftz.f64 %fd, %fd, %fd;'
probe copysign-rounding                      err 'copysign.rn.f32 %f, %f, %f;'
probe copysign-sat                           err 'copysign.sat.f32 %f, %f, %f;'
probe copysign-approx                        err 'copysign.approx.f32 %f, %f, %f;'
probe copysign-abs                           err 'copysign.abs.f32 %f, %f, %f;'
probe copysign-pred-modifier                 err 'copysign.pred.f32 %f, %f, %f;'
probe copysign-no-type                       err 'copysign %f, %f, %f;'
probe copysign-type-twice                    err 'copysign.f32.f32 %f, %f, %f;'
probe copysign-two-types                     err 'copysign.f32.f64 %f, %f, %f;'
# types the section does not have
probe copysign-f16                           err 'copysign.f16 %fh, %fh, %fh;'
probe copysign-bf16                          err 'copysign.bf16 %bh, %bh, %bh;'
probe copysign-f16x2                         err 'copysign.f16x2 %hx, %hx, %hx;'
probe copysign-f32x2                         err 'copysign.f32x2 %d, %d, %d;'
probe copysign-b32                           err 'copysign.b32 %br, %br, %br;'
probe copysign-s32                           err 'copysign.s32 %r, %r, %r;'
# operands: registers
probe copysign-bits-register                 ok  'copysign.f32 %br, %br, %br;'
probe copysign-f64-bits-register             ok  'copysign.f64 %bd, %bd, %bd;'
probe copysign-bits-source                   ok  'copysign.f32 %f, %f, %br;'
probe copysign-f64-bits-source               ok  'copysign.f64 %fd, %bd, %fd;'
probe copysign-integer-register              err 'copysign.f32 %f, %r, %f;'
probe copysign-integer-destination           err 'copysign.f32 %r, %f, %f;'
probe copysign-double-register               err 'copysign.f32 %f, %fd, %f;'
probe copysign-f64-u64-register              err 'copysign.f64 %fd, %d, %fd;'
probe copysign-half-register                 err 'copysign.f32 %f, %f, %fh;'
probe copysign-b16-register                  err 'copysign.f32 %f, %bh, %f;'
probe copysign-f64-b32-register              err 'copysign.f64 %fd, %br, %fd;'
probe copysign-b64-destination               err 'copysign.f32 %bd, %f, %f;'
# operands: constants
probe copysign-constant-a                    ok  'copysign.f32 %f, 0f3f800000, %f;'
probe copysign-constant-b                    ok  'copysign.f32 %f, %f, 0fbf800000;'
probe copysign-decimal-constants             ok  'copysign.f32 %f, 1.5, -2.5;'
probe copysign-double-constant               ok  'copysign.f32 %f, 0d3ff8000000000000, %f;'
probe copysign-f64-decimal-constant          ok  'copysign.f64 %fd, %fd, 1.5;'
probe copysign-f64-double-constant           ok  'copysign.f64 %fd, 0d3ff0000000000000, %fd;'
probe copysign-integer-constant              err 'copysign.f32 %f, %f, 1;'
probe copysign-negative-integer-constant     err 'copysign.f32 %f, -1, %f;'
probe copysign-f64-integer-constant          err 'copysign.f64 %fd, %fd, 1;'
probe copysign-hex-integer-constant          err 'copysign.f32 %f, %f, 0x3f800000;'
probe copysign-warp-size                     err 'copysign.f32 %f, %f, WARP_SZ;'
# operands: components of a vector register
probe copysign-components                    ok  'copysign.f32 %vb.x, %vb.y, %vf.z;'
probe copysign-component-destination         ok  'copysign.f32 %vf.w, %f, %f;'
probe copysign-f64-components                ok  'copysign.f64 %vd.y, %vd.x, %fd;'
probe copysign-vector                        err 'copysign.f32 %vf, %vf, %vf;'
probe copysign-braces                        err 'copysign.f32 {%f}, %f, %f;'
# operands that are none of these
probe copysign-bucket                        err 'copysign.f32 _, %f, %f;'
probe copysign-bucket-source                 err 'copysign.f32 %f, _, %f;'
probe copysign-special-register              err 'copysign.f32 %f, %f, %laneid;'
probe copysign-predicate                     err 'copysign.f32 %f, %p, %f;'
probe copysign-not-predicate                 err 'copysign.f32 %f, !%p, %f;'
probe copysign-variable                      err 'copysign.f32 %f, g, %f;'
probe copysign-variable-offset               err 'copysign.f32 %f, g+4, %f;'
probe copysign-f64-variable                  err 'copysign.f64 %fd, %fd, g;'
probe copysign-f64-variable-offset           err 'copysign.f64 %fd, g+4, %fd;'
probe copysign-address                       err 'copysign.f32 %f, [%d], %f;'
probe copysign-two-operands                  err 'copysign.f32 %f, %f;'
probe copysign-four-operands                 err 'copysign.f32 %f, %f, %f, %f;'
probe copysign-pair-destination              err 'copysign.f32 %f|%p, %f, %f;'
probe copysign-constant-destination          err 'copysign.f32 1.0, %f, %f;'
# guards
probe copysign-guard                         ok  '@%p copysign.f32 %f, %f, %f;'
probe copysign-f64-guard-negated             ok  '@!%p copysign.f64 %fd, %fd, %fd;'
probe copysign-guard-component-source        ok  '@%p copysign.f32 %f, %vf.x, %vb.y;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/copysign.py`).
probe copysign-guard-component               ok  '@%p copysign.f32 %vf.y, %f, %f;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
probe copysign-guard-first-component         ok  '@!%p copysign.f32 %vb.x, %f, %f;'
# DEVICE: D1
probe copysign-f64-guard-component           ok  '@%p copysign.f64 %vd.y, %fd, %fd;'
# the operands are checked before the guard
probe copysign-guard-not-ptx                 err '@%p copysign.f32 %vf.y, %f, %r;'
# STRICTER: a single-precision constant in `copysign.f64`; the device reads its 32 bits extended with zeros (`scripts/probes/copysign.py`)
probe copysign-single-constant-f64           ok  'copysign.f64 %fd, 0f3f800000, %fd;'
# STRICTER: the same as `b`
probe copysign-f64-single-constant-b         ok  'copysign.f64 %fd, %fd, 0fff800001;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe copysign-function                      ok  'copysign.f32 %f, %f, inc;'
# STRICTER: the same with the kernel and `.f64`
probe copysign-kernel                        ok  'copysign.f64 %fd, k, %fd;'

## add, floating point (9.7.3.3); more under add above
# STRICTER: the rounding modifier after the type; the syntax has the modifiers before it, in
# the order .rnd, .ftz, .sat
probe addf-modifier-order          ok  'add.f32.rn %f, %f, %f;'
probe addf-f64                     ok  'add.rm.f64 %fd, %fd, %fd;'
probe addf-f64-sat                 err 'add.rn.sat.f64 %fd, %fd, %fd;'
probe addf-f64-rounded-ftz         err 'add.rn.ftz.f64 %fd, %fd, %fd;'
probe addf-bits-register           ok  'add.rn.f32 %br, %br, %br;'
probe addf-bits-and-float          ok  'add.rn.f32 %f, %br, %f;'
probe addf-integer-register        err 'add.rn.f32 %r, %r, %r;'
probe addf-double-register         err 'add.rn.f32 %f, %fd, %f;'
probe addf-constant                ok  'add.rn.f32 %f, %f, 0f3f800000;'
probe addf-decimal-constant        ok  'add.rn.f32 %f, %f, 1.5;'
probe addf-double-constant         ok  'add.rn.f32 %f, %f, 0d3ff8000000000000;'
probe addf-integer-constant        err 'add.rn.f32 %f, %f, 1;'
probe addf-constants               ok  'add.rn.f32 %f, 1.5, 2.5;'
# STRICTER: a single-precision constant where a double is expected
probe addf-single-constant-f64     ok  'add.rn.f64 %fd, %fd, 0f3f800000;'
probe addf-component-source        ok  'add.rn.f32 %f, %vb.x, %vb.y;'
probe addf-component-destination   ok  'add.rn.f32 %vb.x, %f, %f;'
probe addf-special-register        err 'add.rn.f32 %f, %f, %laneid;'
probe addf-bucket                  err 'add.rn.f32 _, %f, %f;'
probe addf-rounding-twice          err 'add.rn.rn.f32 %f, %f, %f;'
probe addf-ftz-twice               err 'add.rn.ftz.ftz.f32 %f, %f, %f;'
# STRICTER: the syntax of the spec has `.sat` once
probe addf-sat-twice               ok  'add.rn.sat.sat.f32 %f, %f, %f;'
probe addf-cc                      err 'add.rn.cc.f32 %f, %f, %f;'
probe addf-unrounded-ftz           ok  'add.ftz.f32 %f, %f, %f;'
probe addf-unrounded-f64           ok  'add.f64 %fd, %fd, %fd;'
probe addf-guard                   ok  '@%p add.rn.f32 %f, %f, %f;'
probe addf-two-operands            err 'add.rn.f32 %f, %f;'
probe addf-predicate               err 'add.rn.f32 %f, %f, %p;'
probe addf-component-destination-second ok 'add.rz.ftz.f32 %vb.y, %f, %f;'
probe addf-v4-component-destination ok  'add.rp.f32 %vf.w, %vf.z, %f;'
probe addf-f64-component-destination ok 'add.rm.f64 %vd.y, %fd, %fd;'
# DEVICE: under a guard that does not hold the device writes the first component into the
# second (D1)
probe addf-component-destination-guard ok '@%p add.rn.f32 %vb.y, %f, %f;'
# DEVICE: refused with the others (D1)
probe addf-component-destination-guard-first ok '@!%p add.rn.f32 %vb.x, %f, %f;'
# DEVICE: (D1)
probe addf-f64-component-guard     ok  '@%p add.f64 %vd.y, %fd, %fd;'
# DEVICE: `.sat` does not clamp a result written to a component (D2)
probe addf-sat-component           ok  'add.rn.sat.f32 %vb.y, %f, %f;'
# DEVICE: (D2)
probe addf-sat-component-unrounded ok  'add.ftz.sat.f32 %vb.x, %f, %f;'
probe addf-sat-component-source    ok  'add.rn.sat.f32 %f, %vb.x, %vb.y;'
probe addf-f32x2-rz                ok  'add.rz.f32x2 %bd, %bd, %bd;'
probe addf-f32x2-rm-ftz            ok  'add.rm.ftz.f32x2 %bd, %bd, %bd;'
probe addf-f32x2-rp                ok  'add.rp.f32x2 %bd, %bd, %bd;'
# STRICTER
probe addf-f32x2-modifier-order    ok  'add.f32x2.rn %bd, %bd, %bd;'
# STRICTER
probe addf-sat-after-type          ok  'add.rn.f32.sat %f, %f, %f;'
# STRICTER
probe addf-f64-rounding-after-type ok  'add.f64.rz %fd, %fd, %fd;'
# STRICTER: the rounding modifier after .ftz
probe addf-ftz-before-rounding     ok  'add.ftz.rn.f32 %f, %f, %f;'
# STRICTER: the rounding modifier after .sat
probe addf-sat-before-rounding     ok  'add.sat.rz.f32 %f, %f, %f;'
# STRICTER
probe addf-f32x2-ftz-before-rounding ok 'add.ftz.rm.f32x2 %bd, %bd, %bd;'
# STRICTER: .ftz after .sat
probe addf-sat-before-ftz          ok  'add.rn.sat.ftz.f32 %f, %f, %f;'
probe addf-f64-ftz-after-type      err 'add.rn.f64.ftz %fd, %fd, %fd;'
# STRICTER: the order of the syntax reversed
probe addf-reversed                ok  'add.f32.sat.ftz.rn %f, %f, %f;'
# STRICTER
probe addf-f32x2-reversed          ok  'add.f32x2.ftz.rz %bd, %bd, %bd;'
probe addf-f32x2-guard             ok  '@%p add.rn.f32x2 %bd, %bd, %bd;'
# DEVICE: (D1)
probe addf-f32x2-component-guard   ok  '@%p add.rn.f32x2 %vd.y, %bd, %bd;'
probe addf-f32x2-u64-register      err 'add.rn.f32x2 %bd, %bd, %d;'
probe addf-f32x2-f32-register      err 'add.rn.f32x2 %bd, %f, %bd;'
probe addf-f32x2-double-constant   err 'add.rn.f32x2 %bd, %bd, 0d3ff0000000000000;'
probe addf-f32x2-rounding-twice    err 'add.rn.rz.f32x2 %bd, %bd, %bd;'
probe addf-f32x2-ftz-twice         err 'add.rn.ftz.ftz.f32x2 %bd, %bd, %bd;'
probe addf-f32x2-cc                err 'add.rn.cc.f32x2 %bd, %bd, %bd;'
probe addf-f32x2-bucket            err 'add.rn.f32x2 _, %bd, %bd;'
probe addf-f32x2-two-operands      err 'add.rn.f32x2 %bd, %bd;'
# STRICTER: a single-precision constant where a double is expected; the device reads its 32
# bits extended with zeros (scripts/probes/add-float.py)
probe addf-single-constant-f64-unrounded ok 'add.f64 %fd, 0f3f800000, %fd;'
probe addf-f64-double-constant     ok  'add.rz.f64 %fd, %fd, 0d3ff0000000000000;'
probe addf-f64-decimal-constant    ok  'add.f64 %fd, 1.5, %fd;'
probe addf-f64-bits-register       ok  'add.rn.f64 %bd, %bd, %bd;'
# STRICTER: the name of a device function or of the kernel as a source (6.4.4: a function
# name is an operand of call and mov)
probe addf-function                ok  'add.rn.f32 %f, %f, inc;'
# STRICTER
probe addf-kernel                  ok  'add.f64 %fd, k, %fd;'
# STRICTER
probe addf-f32x2-function          ok  'add.rn.f32x2 %bd, %bd, inc;'
# STRICTER: `.pred` as a modifier, which the syntax of 9.7.3.3 does not have
probe addf-pred-modifier           ok  'add.rn.pred.f32 %f, %f, %f;'
# STRICTER
probe addf-f32x2-pred-modifier     ok  'add.f32x2.pred %bd, %bd, %bd;'

## add, mixed precision (9.7.5.1); two more under add above
probe addm-rz                          ok  'add.rz.f32.f16 %f, %fh, %f;'
probe addm-rm                          ok  'add.rm.f32.f16 %f, %fh, %f;'
probe addm-rp                          ok  'add.rp.f32.f16 %f, %fh, %f;'
probe addm-sat                         ok  'add.rn.sat.f32.f16 %f, %fh, %f;'
# without a rounding modifier
probe addm-unrounded-sat               ok  'add.sat.f32.f16 %f, %fh, %f;'
probe addm-bf16                        ok  'add.rn.f32.bf16 %f, %bh, %f;'
# the example of the spec, with `.sat` after the types
probe addm-bf16-sat-last               ok  'add.rz.f32.bf16.sat %f, %bh, %f;'
probe addm-bf16-unrounded              ok  'add.f32.bf16 %f, %bh, %f;'
probe addm-bf16-f16-register           err 'add.rn.f32.bf16 %f, %fh, %f;'
probe addm-f16-bits-register           ok  'add.rn.f32.f16 %f, %bh, %f;'
probe addm-ftz                         err 'add.rn.ftz.f32.f16 %f, %fh, %f;'
probe addm-cc                          err 'add.rn.cc.f32.f16 %f, %fh, %f;'
probe addm-types-swapped               err 'add.rn.f16.f32 %f, %fh, %f;'
probe addm-operands-swapped            err 'add.rn.f32.f16 %f, %f, %fh;'
probe addm-two-halves                  err 'add.rn.f32.f16 %f, %fh, %fh;'
probe addm-two-singles                 err 'add.rn.f32.f16 %f, %f, %f;'
probe addm-u16-register                err 'add.rn.f32.f16 %f, %h, %f;'
probe addm-u32-register                err 'add.rn.f32.f16 %f, %fh, %r;'
probe addm-u32-destination             err 'add.rn.f32.f16 %r, %fh, %f;'
probe addm-double-register             err 'add.rn.f32.f16 %f, %fh, %fd;'
probe addm-bits-registers              ok  'add.rn.f32.f16 %br, %fh, %br;'
probe addm-constant                    ok  'add.rn.f32.f16 %f, %fh, 1.0;'
probe addm-hex-constant                ok  'add.rn.f32.f16 %f, %fh, 0f3f800000;'
probe addm-double-constant             ok  'add.rn.f32.f16 %f, %fh, 0d3ff0000000000000;'
probe addm-integer-constant            err 'add.rn.f32.f16 %f, %fh, 1;'
# the 16-bit operand is not a constant
probe addm-half-constant               err 'add.rn.f32.f16 %f, 1.0, %f;'
probe addm-half-hex-constant           err 'add.rn.f32.f16 %f, 0f3f800000, %f;'
probe addm-component-source            ok  'add.rn.f32.f16 %f, %vh.x, %vb.y;'
probe addm-bf16-component-source       ok  'add.rn.f32.bf16 %f, %vh.x, %f;'
probe addm-component-destination       ok  'add.rn.f32.f16 %vb.x, %fh, %f;'
probe addm-unrounded-component-destination ok 'add.f32.bf16 %vf.z, %bh, %f;'
# DEVICE: a guarded write to a component (D1)
probe addm-guarded-component           ok  '@%p add.rn.f32.f16 %vb.x, %fh, %f;'
# DEVICE: `.sat` with a component as destination does not clamp (D2)
probe addm-sat-component               ok  'add.rn.sat.f32.f16 %vb.y, %fh, %f;'
probeh addm-half-component-source      ok  'add.rn.f32.f16 %f, %vfh.y, %vf.w;'
probe addm-packed-half-register        err 'add.rn.f32.f16 %f, %hx, %f;'
probe addm-negative-constant           ok  'add.rn.f32.f16 %f, %fh, -1.5;'
probe addm-component-wide              err 'add.rn.f32.f16 %f, %vb.x, %f;'
probe addm-vector                      err 'add.rn.f32.f16 %f, %vh, %f;'
probe addm-bucket                      err 'add.rn.f32.f16 _, %fh, %f;'
probe addm-special-register            err 'add.rn.f32.f16 %f, %fh, %laneid;'
probe addm-guard                       ok  '@%p add.rn.f32.f16 %f, %fh, %f;'
probe addm-f64                         err 'add.rn.f64.f16 %fd, %fh, %fd;'
probe addm-f64-f32                     err 'add.rn.f64.f32 %fd, %f, %fd;'
probe addm-integer-type                err 'add.rn.u32.f16 %r, %fh, %r;'
probe addm-rounding-twice              err 'add.rn.rn.f32.f16 %f, %fh, %f;'
# STRICTER: the syntax of the spec has `.sat` once
probe addm-sat-twice                   ok  'add.rn.sat.sat.f32.f16 %f, %fh, %f;'
# STRICTER: the order of the syntax, `{.rnd}{.sat}` and then the types (or `.sat` last, as in
# the example of the spec)
probe addm-modifier-order              ok  'add.f32.sat.f16.rn %f, %fh, %f;'
# STRICTER
probe addm-rounding-after-types        ok  'add.f32.f16.rn %f, %fh, %f;'
# STRICTER
probe addm-sat-before-rounding         ok  'add.sat.rn.f32.f16 %f, %fh, %f;'
# STRICTER
probe addm-sat-between-types           ok  'add.rn.f32.sat.f16 %f, %fh, %f;'
# STRICTER
probe addm-sat-last-rounding-last      ok  'add.sat.f32.f16.rz %f, %fh, %f;'
probe addm-sat-last-unrounded          ok  'add.f32.f16.sat %f, %fh, %f;'
# STRICTER: `.sat` twice, also after the types
probe addm-sat-last-twice              ok  'add.rz.f32.bf16.sat.sat %f, %bh, %f;'
# STRICTER: `.pred` as a modifier
probe addm-pred-modifier               ok  'add.rn.pred.f32.f16 %f, %fh, %f;'
# STRICTER: a function as a source
probe addm-function                    ok  'add.rn.f32.f16 %f, %fh, inc;'
# STRICTER
probe addm-kernel                      ok  'add.rn.f32.f16 %f, %fh, k;'
probe addm-cc-two-integer-types        err 'add.cc.s32.u32 %r, %r, %r;'
probe addm-two-operands                err 'add.rn.f32.f16 %f, %fh;'
probe addm-three-types                 err 'add.rn.f32.f16.f32 %f, %fh, %f;'
probe addm-packed-narrow               err 'add.rn.f32.f16x2 %f, %br, %f;'
probe addm-packed-wide                 err 'add.rn.f32x2.f16x2 %bd, %br, %bd;'
# NEWER: in the spec from PTX 9.4 (9.7.5.1); the ptxas of CUDA 13.2 does not know it
probe addm-packed-up                   err 'add.rn.f32x2.f16x2.f32x2 %bd, %br, %bd;'
# NEWER
probe addm-packed-up-bf16              err 'add.f32x2.bf16x2.f32x2 %bd, %br, %bd;'
# NEWER
probe addm-packed-up-rp                err 'add.rp.f32x2.bf16x2.f32x2 %bd, %br, %bd;'
# NEWER
probe addm-packed-up-component         err 'add.rm.f32x2.f16x2.f32x2 %vd.y, %vb.x, %vd.x;'
# NEWER: a guarded write to a component (D1)
probe addm-packed-up-guarded-component err '@%p add.rm.f32x2.f16x2.f32x2 %vd.y, %br, %bd;'
probe addm-packed-up-guard             err '@%p add.rn.f32x2.f16x2.f32x2 %bd, %br, %bd;'
# PART: the section does not say what `.ftz` does here
probe addm-packed-down                 err 'add.rz.ftz.f16x2.f32x2.f32x2 %br, %bd, %bd;'
# NEWER
probe addm-packed-down-bf16            err 'add.rz.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
probe addm-packed-down-rn              err 'add.rn.ftz.f16x2.f32x2.f32x2 %br, %bd, %bd;'
probe addm-packed-down-no-ftz          err 'add.rz.f16x2.f32x2.f32x2 %br, %bd, %bd;'
probe addm-packed-down-bf16-ftz        err 'add.rz.ftz.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
probe addm-packed-down-bf16-rn         err 'add.rn.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
probe addm-packed-down-bf16-unrounded  err 'add.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
probe addm-packed-down-registers       err 'add.rz.bf16x2.f32x2.f32x2 %bd, %bd, %bd;'
probe addm-packed-up-sat               err 'add.rn.sat.f32x2.f16x2.f32x2 %bd, %br, %bd;'
probe addm-packed-up-ftz               err 'add.rn.ftz.f32x2.f16x2.f32x2 %bd, %br, %bd;'
probe addm-packed-up-registers         err 'add.rn.f32x2.f16x2.f32x2 %bd, %bd, %bd;'
probe addm-packed-up-constant          err 'add.rn.f32x2.f16x2.f32x2 %bd, %br, 0d3ff0000000000000;'
probe addm-packed-up-order             err 'add.f32x2.f16x2.f32x2.rn %bd, %br, %bd;'
probe addm-packed-four-types           err 'add.rn.f32x2.f16x2.f32x2.f32x2 %bd, %br, %bd;'
TARGET=sm_100 probe addm-target        ok  'add.rn.f32.f16 %f, %fh, %f;'
# TARGET: `sm_100` or higher
TARGET=sm_90 probe addm-target-lower   err 'add.rn.f32.f16 %f, %fh, %f;'
# TARGET
TARGET=sm_90 probe addm-target-lower-bf16 err 'add.rn.f32.bf16 %f, %bh, %f;'

## add on the alternate formats (9.7.6.1): from PTX 9.4, which this ptxas does not know
# PART: the example of the spec; in the spec from PTX 9.4; the ptxas of CUDA 13.2 does not know it
probe adda-example                       err 'add.rn.e5m2x4.e4m3x4.satfinite %br, %br, %br;'
# PART
probe adda-plain                         err 'add.rn.e5m2x4.e4m3x4 %br, %br, %br;'
# PART
probe adda-unrounded                     err 'add.e4m3x4.e4m3x4 %br, %br, %br;'
# PART: four numbers of 4 bits in a `.b16` register
probe adda-e2m1x4                        err 'add.rn.e4m3x4.e2m1x4 %br, %bh, %br;'
# PART
probe adda-e2m1p4x4                      err 'add.rn.e4m3x4.e2m1p4x4 %br, %br, %br;'
# PART
probe adda-component                     err 'add.rn.e5m2x4.ue8m0x4 %vb.x, %vb.y, %br;'
probe adda-e2m1x4-wide                   err 'add.rn.e4m3x4.e2m1x4 %br, %br, %br;'
probe adda-narrow                        err 'add.rn.e5m2x4.e4m3x4 %br, %bh, %br;'
probe adda-u32-register                  err 'add.rn.e5m2x4.e4m3x4 %r, %r, %r2;'
probe adda-wide-component                err 'add.rn.e5m2x4.e4m3x4 %br, %vd.x, %br;'
probe adda-rz                            err 'add.rz.e5m2x4.e4m3x4 %br, %br, %br;'
probe adda-sat                           err 'add.rn.sat.e5m2x4.e4m3x4 %br, %br, %br;'
probe adda-result-type                   err 'add.rn.e3m2x4.e4m3x4 %br, %br, %br;'
probe adda-constant                      err 'add.rn.e5m2x4.e4m3x4 %br, %br, 1;'
# `.satfinite` goes with the alternate formats only
probe adda-satfinite-f32                 err 'add.rn.satfinite.f32 %f, %f, %f;'
probe adda-satfinite-u32                 err 'add.satfinite.u32 %r, %r, %r2;'
probe adda-satfinite-mixed               err 'add.rn.satfinite.f32.f16 %f, %fh, %f;'

## add: half precision (9.7.4.1); examples in Tests/Instructions/AddHalf.lean
probe addh-bits-register                 ok  'add.f16 %bh, %bh, %bh;'
probe addh-bits-destination              ok  'add.f16 %bh, %fh, %fh;'
probe addh-rn                            ok  'add.rn.f16 %fh, %fh, %fh;'
probe addh-modifiers                     ok  'add.rn.ftz.sat.f16 %fh, %fh, %fh;'
# `.rn` is the only rounding mode
probe addh-rz                            err 'add.rz.f16 %fh, %fh, %fh;'
probe addh-rm                            err 'add.rm.ftz.f16 %fh, %fh, %fh;'
probe addh-rp-bf16x2                     err 'add.rp.bf16x2 %br, %br, %br;'
probe addh-single-register               err 'add.f16 %fh, %fh, %f;'
probe addh-single-destination            err 'add.f16 %f, %fh, %fh;'
probe addh-u16-register                  err 'add.f16 %fh, %h, %fh;'
probe addh-s16-register                  err 'add.f16 %fh, %sh, %fh;'
probe addh-b32-register                  err 'add.f16 %fh, %br, %fh;'
# no constant of any kind is an operand of the four types
probe addh-constant                      err 'add.f16 %fh, %fh, 1.0;'
probe addh-constant-single               err 'add.f16 %fh, %fh, 0f3f800000;'
probe addh-constant-double               err 'add.f16 %fh, 0d3ff0000000000000, %fh;'
probe addh-constant-hex                  err 'add.f16 %fh, %fh, 0x3c00;'
probe addh-constant-integer              err 'add.f16 %fh, %fh, 1;'
probe addh-component-source              ok  'add.f16 %fh, %vh.x, %vh.y;'
probe addh-component-destination         ok  'add.f16 %vh.x, %fh, %fh;'
probe addh-component-destination-rounded ok  'add.rn.ftz.f16 %vh.y, %fh, %fh;'
# DEVICE: under a guard that does not hold the device writes the first component into the
# second (D1); the first is refused with the others
probe addh-component-destination-guard   ok  '@%p add.f16 %vh.y, %fh, %fh;'
# DEVICE (D1)
probe addh-component-destination-guard-first ok '@!%p add.rn.f16 %vh.x, %fh, %fh;'
# DEVICE: `.sat` does not clamp a result written to a component (D2)
probe addh-sat-component                 ok  'add.sat.f16 %vh.y, %fh, %fh;'
# DEVICE (D2)
probe addh-sat-component-rounded         ok  'add.rn.ftz.sat.f16 %vh.x, %fh, %fh;'
probe addh-sat-component-source          ok  'add.sat.f16 %fh, %vh.x, %vh.y;'
probe addh-wide-component                err 'add.f16 %fh, %vb.x, %fh;'
probe addh-special-register              err 'add.f16 %fh, %fh, %laneid;'
probe addh-bucket                        err 'add.f16 _, %fh, %fh;'
probe addh-cc                            err 'add.cc.f16 %fh, %fh, %fh;'
probe addh-satfinite                     err 'add.rn.satfinite.f16 %fh, %fh, %fh;'
# STRICTER: the syntax of the spec has `.sat` once
probe addh-sat-twice                     ok  'add.sat.sat.f16 %fh, %fh, %fh;'
# STRICTER
probe addh-f16x2-sat-twice               ok  'add.rn.sat.sat.f16x2 %br, %br, %br;'
probe addh-ftz-twice                     err 'add.ftz.ftz.f16x2 %br, %br, %br;'
probe addh-rn-twice                      err 'add.rn.rn.f16x2 %br, %br, %br;'
# STRICTER: the syntax of the spec has `{.rnd}{.ftz}{.sat}` before the type, in that order
probe addh-modifier-order                ok  'add.sat.ftz.f16x2.rn %br, %br, %br;'
# STRICTER
probe addh-rn-after-type                 ok  'add.f16.rn %fh, %fh, %fh;'
# STRICTER
probe addh-sat-after-type                ok  'add.rn.f16x2.sat %br, %br, %br;'
# STRICTER
probe addh-ftz-before-rounding           ok  'add.ftz.rn.f16 %fh, %fh, %fh;'
# STRICTER
probe addh-sat-before-rounding           ok  'add.sat.rn.f16x2 %br, %br, %br;'
# STRICTER
probe addh-sat-before-ftz                ok  'add.sat.ftz.f16 %fh, %fh, %fh;'
# STRICTER
probe addh-reversed                      ok  'add.f16.sat.ftz.rn %fh, %fh, %fh;'
# STRICTER
probe addh-bf16-rn-after-type            ok  'add.bf16.rn %bh, %bh, %bh;'
# STRICTER
probe addh-bf16x2-rn-after-type          ok  'add.bf16x2.rn %br, %br, %br;'
# STRICTER: `.pred` as a modifier, which the syntax does not have
probe addh-pred-modifier                 ok  'add.rn.pred.f16 %fh, %fh, %fh;'
# STRICTER
probe addh-bf16x2-pred-modifier          ok  'add.bf16x2.pred %br, %br, %br;'
# STRICTER: the name of a device function or of the kernel as a source; the spec has a
# function name as an operand of `call` and `mov` only (6.4.4)
probe addh-function                      ok  'add.f16 %fh, %fh, inc;'
# STRICTER
probe addh-kernel                        ok  'add.bf16 %bh, k, %bh;'
# STRICTER
probe addh-f16x2-function                ok  'add.rn.f16x2 %br, inc, %br;'
probe addh-guard                         ok  '@%p add.f16x2 %br, %br, %br;'
probe addh-f16x2                         ok  'add.f16x2 %br, %br, %br;'
probe addh-f16x2-modifiers               ok  'add.rn.ftz.sat.f16x2 %br, %br, %br;'
# STRICTER: the operands of `.f16x2` "have `.b32` type" (9.7.4.1); ptxas takes an `.f16x2`
# register too (review round 1, finding 1; the pilot accepted it)
probe addh-f16x2-register                ok  'add.f16x2 %hx, %hx, %hx;'
# STRICTER
probe addh-f16x2-register-mixed          ok  'add.f16x2 %br, %hx, %br;'
# STRICTER
probe addh-f16x2-register-destination    ok  'add.f16x2 %hx, %br, %br;'
probe addh-f16x2-half-register           err 'add.f16x2 %br, %fh, %br;'
probe addh-f16x2-single-register         err 'add.f16x2 %br, %f, %br;'
probe addh-f16x2-u32-register            err 'add.f16x2 %br, %r, %br;'
probe addh-f16x2-u32-destination         err 'add.f16x2 %r, %br, %br;'
probe addh-f16x2-wide                    err 'add.f16x2 %br, %bd, %br;'
probe addh-f16x2-wide-destination        err 'add.f16x2 %bd, %br, %br;'
probe addh-f16x2-narrow                  err 'add.f16x2 %br, %bh, %br;'
probe addh-f16x2-constant                err 'add.f16x2 %br, %br, 1;'
probe addh-f16x2-constant-single         err 'add.f16x2 %br, %br, 0f3f800000;'
probe addh-f16x2-constant-double         err 'add.f16x2 %br, 0d3ff0000000000000, %br;'
probe addh-f16x2-constant-decimal        err 'add.f16x2 %br, %br, 1.0;'
probe addh-f16x2-constant-hex            err 'add.f16x2 %br, %br, 0x3c003c00;'
probe addh-f16x2-rz                      err 'add.rz.f16x2 %br, %br, %br;'
probe addh-f16x2-bucket                  err 'add.f16x2 _, %br, %br;'
probe addh-f16x2-special-register        err 'add.f16x2 %br, %br, %laneid;'
probe addh-f16x2-cc                      err 'add.cc.f16x2 %br, %br, %br;'
probe addh-f16x2-component               ok  'add.f16x2 %br, %vb.x, %br;'
probe addh-f16x2-integer-component       err 'add.f16x2 %br, %w.x, %br;'
probe addh-f16x2-component-destination   ok  'add.f16x2 %vb.x, %br, %br;'
probe addh-f16x2-ftz-component-destination ok 'add.rn.ftz.f16x2 %vb.y, %br, %br;'
# DEVICE (D1)
probe addh-f16x2-component-guard         ok  '@%p add.f16x2 %vb.y, %br, %br;'
# DEVICE (D2)
probe addh-f16x2-sat-component           ok  'add.sat.f16x2 %vb.x, %br, %br;'
probe addh-f16-packed-register           err 'add.f16 %fh, %hx, %fh;'
probe addh-bf16                          ok  'add.bf16 %bh, %bh, %bh;'
probe addh-bf16-f16-register             err 'add.bf16 %bh, %fh, %bh;'
probe addh-bf16-f16-destination          err 'add.bf16 %fh, %bh, %bh;'
probe addh-bf16-u16-register             err 'add.bf16 %bh, %h, %bh;'
probe addh-bf16-sat                      err 'add.rn.sat.bf16 %bh, %bh, %bh;'
probe addh-bf16-ftz                      err 'add.rn.ftz.bf16 %bh, %bh, %bh;'
probe addh-bf16-rz                       err 'add.rz.bf16 %bh, %bh, %bh;'
probe addh-bf16-constant                 err 'add.bf16 %bh, %bh, 0x3f80;'
probe addh-bf16-constant-single          err 'add.bf16 %bh, %bh, 0f3f800000;'
probe addh-bf16-constant-double          err 'add.bf16 %bh, 0d3ff0000000000000, %bh;'
probe addh-bf16-constant-decimal         err 'add.bf16 %bh, %bh, 1.0;'
probe addh-bf16-constant-integer         err 'add.bf16 %bh, %bh, 1;'
probe addh-bf16-packed-register          err 'add.bf16 %bh, %hx, %bh;'
probe addh-bf16-wide                     err 'add.bf16 %bh, %br, %bh;'
probe addh-bf16-component-destination    ok  'add.bf16 %vh.x, %bh, %bh;'
# DEVICE (D1)
probe addh-bf16-component-guard          ok  '@%p add.bf16 %vh.y, %bh, %bh;'
probe addh-bf16x2                        ok  'add.rn.bf16x2 %br, %br, %br;'
probe addh-bf16x2-wide                   err 'add.bf16x2 %br, %bd, %br;'
probe addh-bf16x2-wide-component         err 'add.bf16x2 %br, %vd.x, %br;'
probe addh-bf16x2-u32-register           err 'add.bf16x2 %br, %r, %br;'
probe addh-bf16x2-sat                    err 'add.sat.bf16x2 %br, %br, %br;'
probe addh-bf16x2-constant               err 'add.bf16x2 %br, %br, 0x3f803f80;'
probe addh-bf16x2-constant-single        err 'add.bf16x2 %br, %br, 0f3f800000;'
probe addh-bf16x2-constant-double        err 'add.bf16x2 %br, 0d3ff0000000000000, %br;'
probe addh-bf16x2-constant-decimal       err 'add.bf16x2 %br, %br, 1.0;'
probe addh-bf16x2-constant-integer       err 'add.bf16x2 %br, %br, 1;'
probe addh-bf16x2-half-register          err 'add.bf16x2 %br, %fh, %br;'
# a `.bf16x2` operand is a `.b32` register only
probe addh-bf16x2-packed-register        err 'add.bf16x2 %br, %hx, %br;'
probe addh-bf16x2-packed-destination     err 'add.bf16x2 %hx, %br, %br;'
probe addh-bf16x2-component-destination  ok  'add.rn.bf16x2 %vb.y, %br, %br;'
# The declared type of each operand against the instruction type, for a register and for
# a component of a `.v2` register of each element type, as the second source and as the
# destination (review round 2, finding 3). The section allows `.f16` and `.b16` for `.f16`,
# `.b32` for `.f16x2`, `.b16` for `.bf16`, `.b32` for `.bf16x2`; there is no `.bf16` or
# `.bf16x2` register type.
probeh addh-m-f16-f16-src                 ok  'add.f16 %fh, %fh, %fh;'
probeh addh-m-f16-f16-dst                 ok  'add.f16 %fh, %fh, %fh;'
probeh addh-m-f16-b16-src                 ok  'add.f16 %fh, %fh, %bh;'
probeh addh-m-f16-b16-dst                 ok  'add.f16 %bh, %fh, %fh;'
probeh addh-m-f16-u16-src                 err 'add.f16 %fh, %fh, %h;'
probeh addh-m-f16-u16-dst                 err 'add.f16 %h, %fh, %fh;'
probeh addh-m-f16-b32-src                 err 'add.f16 %fh, %fh, %br;'
probeh addh-m-f16-b32-dst                 err 'add.f16 %br, %fh, %fh;'
probeh addh-m-f16-f16x2-src               err 'add.f16 %fh, %fh, %hx;'
probeh addh-m-f16-f16x2-dst               err 'add.f16 %hx, %fh, %fh;'
probeh addh-m-f16-b64-src                 err 'add.f16 %fh, %fh, %bd;'
probeh addh-m-f16-b64-dst                 err 'add.f16 %bd, %fh, %fh;'
probeh addh-m-f16-vf16-src                ok  'add.f16 %fh, %fh, %vfh.y;'
probeh addh-m-f16-vf16-dst                ok  'add.f16 %vfh.y, %fh, %fh;'
probeh addh-m-f16-vb16-src                ok  'add.f16 %fh, %fh, %vh.y;'
probeh addh-m-f16-vb16-dst                ok  'add.f16 %vh.y, %fh, %fh;'
probeh addh-m-f16-vb32-src                err 'add.f16 %fh, %fh, %vb.y;'
probeh addh-m-f16-vb32-dst                err 'add.f16 %vb.y, %fh, %fh;'
probeh addh-m-f16-vf16x2-src              err 'add.f16 %fh, %fh, %vhx.y;'
probeh addh-m-f16-vf16x2-dst              err 'add.f16 %vhx.y, %fh, %fh;'
probeh addh-m-f16-vb64-src                err 'add.f16 %fh, %fh, %vd.y;'
probeh addh-m-f16-vb64-dst                err 'add.f16 %vd.y, %fh, %fh;'
probeh addh-m-f16-vu32-src                err 'add.f16 %fh, %fh, %w.y;'
probeh addh-m-f16-vu32-dst                err 'add.f16 %w.y, %fh, %fh;'
probeh addh-m-f16x2-f16-src               err 'add.f16x2 %br, %br, %fh;'
probeh addh-m-f16x2-f16-dst               err 'add.f16x2 %fh, %br, %br;'
probeh addh-m-f16x2-b16-src               err 'add.f16x2 %br, %br, %bh;'
probeh addh-m-f16x2-b16-dst               err 'add.f16x2 %bh, %br, %br;'
probeh addh-m-f16x2-u16-src               err 'add.f16x2 %br, %br, %h;'
probeh addh-m-f16x2-u16-dst               err 'add.f16x2 %h, %br, %br;'
probeh addh-m-f16x2-b32-src               ok  'add.f16x2 %br, %br, %br;'
probeh addh-m-f16x2-b32-dst               ok  'add.f16x2 %br, %br, %br;'
# STRICTER: not a type the section names for the operands
probeh addh-m-f16x2-f16x2-src             ok  'add.f16x2 %br, %br, %hx;'
# STRICTER: not a type the section names for the operands
probeh addh-m-f16x2-f16x2-dst             ok  'add.f16x2 %hx, %br, %br;'
probeh addh-m-f16x2-b64-src               err 'add.f16x2 %br, %br, %bd;'
probeh addh-m-f16x2-b64-dst               err 'add.f16x2 %bd, %br, %br;'
probeh addh-m-f16x2-vf16-src              err 'add.f16x2 %br, %br, %vfh.y;'
probeh addh-m-f16x2-vf16-dst              err 'add.f16x2 %vfh.y, %br, %br;'
probeh addh-m-f16x2-vb16-src              err 'add.f16x2 %br, %br, %vh.y;'
probeh addh-m-f16x2-vb16-dst              err 'add.f16x2 %vh.y, %br, %br;'
probeh addh-m-f16x2-vb32-src              ok  'add.f16x2 %br, %br, %vb.y;'
probeh addh-m-f16x2-vb32-dst              ok  'add.f16x2 %vb.y, %br, %br;'
# STRICTER: not a type the section names for the operands
probeh addh-m-f16x2-vf16x2-src            ok  'add.f16x2 %br, %br, %vhx.y;'
# STRICTER: not a type the section names for the operands
probeh addh-m-f16x2-vf16x2-dst            ok  'add.f16x2 %vhx.y, %br, %br;'
probeh addh-m-f16x2-vb64-src              err 'add.f16x2 %br, %br, %vd.y;'
probeh addh-m-f16x2-vb64-dst              err 'add.f16x2 %vd.y, %br, %br;'
probeh addh-m-f16x2-vu32-src              err 'add.f16x2 %br, %br, %w.y;'
probeh addh-m-f16x2-vu32-dst              err 'add.f16x2 %w.y, %br, %br;'
probeh addh-m-bf16-f16-src                err 'add.bf16 %bh, %bh, %fh;'
probeh addh-m-bf16-f16-dst                err 'add.bf16 %fh, %bh, %bh;'
probeh addh-m-bf16-b16-src                ok  'add.bf16 %bh, %bh, %bh;'
probeh addh-m-bf16-b16-dst                ok  'add.bf16 %bh, %bh, %bh;'
probeh addh-m-bf16-u16-src                err 'add.bf16 %bh, %bh, %h;'
probeh addh-m-bf16-u16-dst                err 'add.bf16 %h, %bh, %bh;'
probeh addh-m-bf16-b32-src                err 'add.bf16 %bh, %bh, %br;'
probeh addh-m-bf16-b32-dst                err 'add.bf16 %br, %bh, %bh;'
probeh addh-m-bf16-f16x2-src              err 'add.bf16 %bh, %bh, %hx;'
probeh addh-m-bf16-f16x2-dst              err 'add.bf16 %hx, %bh, %bh;'
probeh addh-m-bf16-b64-src                err 'add.bf16 %bh, %bh, %bd;'
probeh addh-m-bf16-b64-dst                err 'add.bf16 %bd, %bh, %bh;'
probeh addh-m-bf16-vf16-src               err 'add.bf16 %bh, %bh, %vfh.y;'
probeh addh-m-bf16-vf16-dst               err 'add.bf16 %vfh.y, %bh, %bh;'
probeh addh-m-bf16-vb16-src               ok  'add.bf16 %bh, %bh, %vh.y;'
probeh addh-m-bf16-vb16-dst               ok  'add.bf16 %vh.y, %bh, %bh;'
probeh addh-m-bf16-vb32-src               err 'add.bf16 %bh, %bh, %vb.y;'
probeh addh-m-bf16-vb32-dst               err 'add.bf16 %vb.y, %bh, %bh;'
probeh addh-m-bf16-vf16x2-src             err 'add.bf16 %bh, %bh, %vhx.y;'
probeh addh-m-bf16-vf16x2-dst             err 'add.bf16 %vhx.y, %bh, %bh;'
probeh addh-m-bf16-vb64-src               err 'add.bf16 %bh, %bh, %vd.y;'
probeh addh-m-bf16-vb64-dst               err 'add.bf16 %vd.y, %bh, %bh;'
probeh addh-m-bf16-vu32-src               err 'add.bf16 %bh, %bh, %w.y;'
probeh addh-m-bf16-vu32-dst               err 'add.bf16 %w.y, %bh, %bh;'
probeh addh-m-bf16x2-f16-src              err 'add.bf16x2 %br, %br, %fh;'
probeh addh-m-bf16x2-f16-dst              err 'add.bf16x2 %fh, %br, %br;'
probeh addh-m-bf16x2-b16-src              err 'add.bf16x2 %br, %br, %bh;'
probeh addh-m-bf16x2-b16-dst              err 'add.bf16x2 %bh, %br, %br;'
probeh addh-m-bf16x2-u16-src              err 'add.bf16x2 %br, %br, %h;'
probeh addh-m-bf16x2-u16-dst              err 'add.bf16x2 %h, %br, %br;'
probeh addh-m-bf16x2-b32-src              ok  'add.bf16x2 %br, %br, %br;'
probeh addh-m-bf16x2-b32-dst              ok  'add.bf16x2 %br, %br, %br;'
probeh addh-m-bf16x2-f16x2-src            err 'add.bf16x2 %br, %br, %hx;'
probeh addh-m-bf16x2-f16x2-dst            err 'add.bf16x2 %hx, %br, %br;'
probeh addh-m-bf16x2-b64-src              err 'add.bf16x2 %br, %br, %bd;'
probeh addh-m-bf16x2-b64-dst              err 'add.bf16x2 %bd, %br, %br;'
probeh addh-m-bf16x2-vf16-src             err 'add.bf16x2 %br, %br, %vfh.y;'
probeh addh-m-bf16x2-vf16-dst             err 'add.bf16x2 %vfh.y, %br, %br;'
probeh addh-m-bf16x2-vb16-src             err 'add.bf16x2 %br, %br, %vh.y;'
probeh addh-m-bf16x2-vb16-dst             err 'add.bf16x2 %vh.y, %br, %br;'
probeh addh-m-bf16x2-vb32-src             ok  'add.bf16x2 %br, %br, %vb.y;'
probeh addh-m-bf16x2-vb32-dst             ok  'add.bf16x2 %vb.y, %br, %br;'
probeh addh-m-bf16x2-vf16x2-src           err 'add.bf16x2 %br, %br, %vhx.y;'
probeh addh-m-bf16x2-vf16x2-dst           err 'add.bf16x2 %vhx.y, %br, %br;'
probeh addh-m-bf16x2-vb64-src             err 'add.bf16x2 %br, %br, %vd.y;'
probeh addh-m-bf16x2-vb64-dst             err 'add.bf16x2 %vd.y, %br, %br;'
probeh addh-m-bf16x2-vu32-src             err 'add.bf16x2 %br, %br, %w.y;'
probeh addh-m-bf16x2-vu32-dst             err 'add.bf16x2 %w.y, %br, %br;'
# TARGET: half-precision arithmetic needs sm_53 ("f16 arithemetic and compare
# instructions", as ptxas spells it); an `.f16` register does not
probet addh-f16-target                   err sm_52 'add.f16 %bh, %bh, %bh;'
probet addh-f16x2-target                 err sm_52 'add.f16x2 %br, %br, %br;'
probet addh-f16-target-53                ok  sm_53 'add.f16 %bh, %bh, %bh;'
probet addh-f16x2-target-53              ok  sm_53 'add.f16x2 %br, %br, %br;'
probet addh-f16-register-only            ok  sm_52 'mov.b16 %bh, %fh;'
# TARGET: `add.bf16` and `add.bf16x2` are from PTX 7.8 and need sm_90
TARGET=sm_80 probe addh-bf16-target      err 'add.bf16 %bh, %bh, %bh;'
TARGET=sm_86 probe addh-bf16x2-target    err 'add.bf16x2 %br, %br, %br;'

## sub: half precision (9.7.4.2); examples in Tests/Instructions/SubHalf.lean
probe subh-bits-register                 ok  'sub.f16 %bh, %bh, %bh;'
probe subh-bits-destination              ok  'sub.f16 %bh, %fh, %fh;'
probe subh-rn                            ok  'sub.rn.f16 %fh, %fh, %fh;'
probe subh-modifiers                     ok  'sub.rn.ftz.sat.f16 %fh, %fh, %fh;'
# `.rn` is the only rounding mode
probe subh-rz                            err 'sub.rz.f16 %fh, %fh, %fh;'
probe subh-rm                            err 'sub.rm.ftz.f16 %fh, %fh, %fh;'
probe subh-rp-bf16x2                     err 'sub.rp.bf16x2 %br, %br, %br;'
probe subh-single-register               err 'sub.f16 %fh, %fh, %f;'
probe subh-single-destination            err 'sub.f16 %f, %fh, %fh;'
probe subh-u16-register                  err 'sub.f16 %fh, %h, %fh;'
probe subh-s16-register                  err 'sub.f16 %fh, %sh, %fh;'
probe subh-b32-register                  err 'sub.f16 %fh, %br, %fh;'
# no constant of any kind is an operand of the four types
probe subh-constant                      err 'sub.f16 %fh, %fh, 1.0;'
probe subh-constant-single               err 'sub.f16 %fh, %fh, 0f3f800000;'
probe subh-constant-double               err 'sub.f16 %fh, 0d3ff0000000000000, %fh;'
probe subh-constant-hex                  err 'sub.f16 %fh, %fh, 0x3c00;'
probe subh-constant-integer              err 'sub.f16 %fh, %fh, 1;'
probe subh-component-source              ok  'sub.f16 %fh, %vh.x, %vh.y;'
probe subh-component-destination         ok  'sub.f16 %vh.x, %fh, %fh;'
probe subh-component-destination-rounded ok  'sub.rn.ftz.f16 %vh.y, %fh, %fh;'
# DEVICE: under a guard that does not hold the device writes the first component into the
# second (D1); the first is refused with the others
probe subh-component-destination-guard   ok  '@%p sub.f16 %vh.y, %fh, %fh;'
# DEVICE (D1)
probe subh-component-destination-guard-first ok '@!%p sub.rn.f16 %vh.x, %fh, %fh;'
# DEVICE: `.sat` does not clamp a result written to a component (D2)
probe subh-sat-component                 ok  'sub.sat.f16 %vh.y, %fh, %fh;'
# DEVICE (D2)
probe subh-sat-component-rounded         ok  'sub.rn.ftz.sat.f16 %vh.x, %fh, %fh;'
probe subh-sat-component-source          ok  'sub.sat.f16 %fh, %vh.x, %vh.y;'
probe subh-wide-component                err 'sub.f16 %fh, %vb.x, %fh;'
probe subh-special-register              err 'sub.f16 %fh, %fh, %laneid;'
probe subh-bucket                        err 'sub.f16 _, %fh, %fh;'
probe subh-cc                            err 'sub.cc.f16 %fh, %fh, %fh;'
# a half-precision type with another type: this file's, and not PTX (`SubHalf.claims`)
probe subh-two-types                     err 'sub.f16.s32 %fh, %fh, %fh;'
probe subh-type-twice                    err 'sub.f16.f16 %fh, %fh, %fh;'
probe subh-packed-and-integer            err 'sub.f16x2.u32 %br, %br, %br;'
probe subh-integer-first                 err 'sub.s16.f16 %fh, %fh, %fh;'
# `.f32` with a packed type is not the shape of mixed-precision `sub` (9.7.5.2)
probe subh-single-and-packed             err 'sub.f32.f16x2 %br, %br, %br;'
# the packed forms of mixed-precision `sub` (9.7.5.2, PTX 9.4): not half-precision `sub`'s
# (review round 1, finding 1), but mixed-precision `sub`'s. This ptxas (PTX 9.2) does not
# know them and rejects them, which says nothing of whether they are PTX
# NEWER
probe subh-mixed-packed-f16x2            err 'sub.rn.f32x2.f16x2.f32x2 %bd, %br, %bd;'
# NEWER
probe subh-mixed-packed-bf16x2           err 'sub.f32x2.bf16x2.f32x2 %bd, %br, %bd;'
# PART: refused by mixed-precision `sub`, whose section does not say what `.ftz` does here
probe subh-mixed-packed-down-f16x2       err 'sub.rz.ftz.f16x2.f32x2.f32x2 %br, %bd, %bd;'
# NEWER
probe subh-mixed-packed-down-bf16x2      err 'sub.rz.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
# `.f32` with `.f16` is mixed-precision `sub` (9.7.5.2); ptxas rejects an `.f16` register as
# its destination
probe subh-mixed-shape-operands          err 'sub.f32.f16 %fh, %fh, %fh;'
probe subh-satfinite                     err 'sub.rn.satfinite.f16 %fh, %fh, %fh;'
# STRICTER: the syntax of the spec has `.sat` once
probe subh-sat-twice                     ok  'sub.sat.sat.f16 %fh, %fh, %fh;'
# STRICTER
probe subh-f16x2-sat-twice               ok  'sub.rn.sat.sat.f16x2 %br, %br, %br;'
probe subh-ftz-twice                     err 'sub.ftz.ftz.f16x2 %br, %br, %br;'
probe subh-rn-twice                      err 'sub.rn.rn.f16x2 %br, %br, %br;'
# STRICTER: the syntax of the spec has `{.rnd}{.ftz}{.sat}` before the type, in that order
probe subh-modifier-order                ok  'sub.sat.ftz.f16x2.rn %br, %br, %br;'
# STRICTER
probe subh-rn-after-type                 ok  'sub.f16.rn %fh, %fh, %fh;'
# STRICTER
probe subh-sat-after-type                ok  'sub.rn.f16x2.sat %br, %br, %br;'
# STRICTER
probe subh-ftz-before-rounding           ok  'sub.ftz.rn.f16 %fh, %fh, %fh;'
# STRICTER
probe subh-sat-before-rounding           ok  'sub.sat.rn.f16x2 %br, %br, %br;'
# STRICTER
probe subh-sat-before-ftz                ok  'sub.sat.ftz.f16 %fh, %fh, %fh;'
# STRICTER
probe subh-reversed                      ok  'sub.f16.sat.ftz.rn %fh, %fh, %fh;'
# STRICTER
probe subh-bf16-rn-after-type            ok  'sub.bf16.rn %bh, %bh, %bh;'
# STRICTER
probe subh-bf16x2-rn-after-type          ok  'sub.bf16x2.rn %br, %br, %br;'
# STRICTER: `.pred` as a modifier, which the syntax does not have
probe subh-pred-modifier                 ok  'sub.rn.pred.f16 %fh, %fh, %fh;'
# STRICTER
probe subh-bf16x2-pred-modifier          ok  'sub.bf16x2.pred %br, %br, %br;'
# STRICTER: the name of a device function or of the kernel as a source; the spec has a
# function name as an operand of `call` and `mov` only (6.4.4)
probe subh-function                      ok  'sub.f16 %fh, %fh, inc;'
# STRICTER
probe subh-kernel                        ok  'sub.bf16 %bh, k, %bh;'
# STRICTER
probe subh-f16x2-function                ok  'sub.rn.f16x2 %br, inc, %br;'
probe subh-guard                         ok  '@%p sub.f16x2 %br, %br, %br;'
probe subh-f16x2                         ok  'sub.f16x2 %br, %br, %br;'
probe subh-f16x2-modifiers               ok  'sub.rn.ftz.sat.f16x2 %br, %br, %br;'
# STRICTER: the operands of `.f16x2` "have `.b32` type" (9.7.4.2); ptxas takes an `.f16x2`
# register too (as for `add`, 9.7.4.1, review round 1, finding 1)
probe subh-f16x2-register                ok  'sub.f16x2 %hx, %hx, %hx;'
# STRICTER
probe subh-f16x2-register-mixed          ok  'sub.f16x2 %br, %hx, %br;'
# STRICTER
probe subh-f16x2-register-destination    ok  'sub.f16x2 %hx, %br, %br;'
probe subh-f16x2-half-register           err 'sub.f16x2 %br, %fh, %br;'
probe subh-f16x2-single-register         err 'sub.f16x2 %br, %f, %br;'
probe subh-f16x2-u32-register            err 'sub.f16x2 %br, %r, %br;'
probe subh-f16x2-u32-destination         err 'sub.f16x2 %r, %br, %br;'
probe subh-f16x2-wide                    err 'sub.f16x2 %br, %bd, %br;'
probe subh-f16x2-wide-destination        err 'sub.f16x2 %bd, %br, %br;'
probe subh-f16x2-narrow                  err 'sub.f16x2 %br, %bh, %br;'
probe subh-f16x2-constant                err 'sub.f16x2 %br, %br, 1;'
probe subh-f16x2-constant-single         err 'sub.f16x2 %br, %br, 0f3f800000;'
probe subh-f16x2-constant-double         err 'sub.f16x2 %br, 0d3ff0000000000000, %br;'
probe subh-f16x2-constant-decimal        err 'sub.f16x2 %br, %br, 1.0;'
probe subh-f16x2-constant-hex            err 'sub.f16x2 %br, %br, 0x3c003c00;'
probe subh-f16x2-rz                      err 'sub.rz.f16x2 %br, %br, %br;'
probe subh-f16x2-bucket                  err 'sub.f16x2 _, %br, %br;'
probe subh-f16x2-special-register        err 'sub.f16x2 %br, %br, %laneid;'
probe subh-f16x2-cc                      err 'sub.cc.f16x2 %br, %br, %br;'
probe subh-f16x2-component               ok  'sub.f16x2 %br, %vb.x, %br;'
probe subh-f16x2-integer-component       err 'sub.f16x2 %br, %w.x, %br;'
probe subh-f16x2-component-destination   ok  'sub.f16x2 %vb.x, %br, %br;'
probe subh-f16x2-ftz-component-destination ok 'sub.rn.ftz.f16x2 %vb.y, %br, %br;'
# DEVICE (D1)
probe subh-f16x2-component-guard         ok  '@%p sub.f16x2 %vb.y, %br, %br;'
# DEVICE (D2)
probe subh-f16x2-sat-component           ok  'sub.sat.f16x2 %vb.x, %br, %br;'
probe subh-f16-packed-register           err 'sub.f16 %fh, %hx, %fh;'
probe subh-bf16                          ok  'sub.bf16 %bh, %bh, %bh;'
probe subh-bf16-f16-register             err 'sub.bf16 %bh, %fh, %bh;'
probe subh-bf16-f16-destination          err 'sub.bf16 %fh, %bh, %bh;'
probe subh-bf16-u16-register             err 'sub.bf16 %bh, %h, %bh;'
probe subh-bf16-sat                      err 'sub.rn.sat.bf16 %bh, %bh, %bh;'
probe subh-bf16-ftz                      err 'sub.rn.ftz.bf16 %bh, %bh, %bh;'
probe subh-bf16-rz                       err 'sub.rz.bf16 %bh, %bh, %bh;'
probe subh-bf16-constant                 err 'sub.bf16 %bh, %bh, 0x3f80;'
probe subh-bf16-constant-single          err 'sub.bf16 %bh, %bh, 0f3f800000;'
probe subh-bf16-constant-double          err 'sub.bf16 %bh, 0d3ff0000000000000, %bh;'
probe subh-bf16-constant-decimal         err 'sub.bf16 %bh, %bh, 1.0;'
probe subh-bf16-constant-integer         err 'sub.bf16 %bh, %bh, 1;'
probe subh-bf16-packed-register          err 'sub.bf16 %bh, %hx, %bh;'
probe subh-bf16-wide                     err 'sub.bf16 %bh, %br, %bh;'
probe subh-bf16-component-destination    ok  'sub.bf16 %vh.x, %bh, %bh;'
# DEVICE (D1)
probe subh-bf16-component-guard          ok  '@%p sub.bf16 %vh.y, %bh, %bh;'
probe subh-bf16x2                        ok  'sub.rn.bf16x2 %br, %br, %br;'
probe subh-bf16x2-wide                   err 'sub.bf16x2 %br, %bd, %br;'
probe subh-bf16x2-wide-component         err 'sub.bf16x2 %br, %vd.x, %br;'
probe subh-bf16x2-u32-register           err 'sub.bf16x2 %br, %r, %br;'
probe subh-bf16x2-sat                    err 'sub.sat.bf16x2 %br, %br, %br;'
probe subh-bf16x2-ftz                    err 'sub.rn.ftz.bf16x2 %br, %br, %br;'
probe subh-bf16x2-constant               err 'sub.bf16x2 %br, %br, 0x3f803f80;'
probe subh-bf16x2-constant-single        err 'sub.bf16x2 %br, %br, 0f3f800000;'
probe subh-bf16x2-constant-double        err 'sub.bf16x2 %br, 0d3ff0000000000000, %br;'
probe subh-bf16x2-constant-decimal       err 'sub.bf16x2 %br, %br, 1.0;'
probe subh-bf16x2-constant-integer       err 'sub.bf16x2 %br, %br, 1;'
probe subh-bf16x2-half-register          err 'sub.bf16x2 %br, %fh, %br;'
# a `.bf16x2` operand is a `.b32` register only
probe subh-bf16x2-packed-register        err 'sub.bf16x2 %br, %hx, %br;'
probe subh-bf16x2-packed-destination     err 'sub.bf16x2 %hx, %br, %br;'
probe subh-bf16x2-component-destination  ok  'sub.rn.bf16x2 %vb.y, %br, %br;'
# The declared type of each operand against the instruction type, for a register and for
# a component of a `.v2` register of each element type, as the second source and as the
# destination (as for `add`: 9.7.4.1, review round 2, finding 3). The section allows `.f16`
# and `.b16` for `.f16`, `.b32` for `.f16x2`, `.b16` for `.bf16`, `.b32` for `.bf16x2`; there
# is no `.bf16` or `.bf16x2` register type.
probeh subh-m-f16-f16-src                 ok  'sub.f16 %fh, %fh, %fh;'
probeh subh-m-f16-f16-dst                 ok  'sub.f16 %fh, %fh, %fh;'
probeh subh-m-f16-b16-src                 ok  'sub.f16 %fh, %fh, %bh;'
probeh subh-m-f16-b16-dst                 ok  'sub.f16 %bh, %fh, %fh;'
probeh subh-m-f16-u16-src                 err 'sub.f16 %fh, %fh, %h;'
probeh subh-m-f16-u16-dst                 err 'sub.f16 %h, %fh, %fh;'
probeh subh-m-f16-b32-src                 err 'sub.f16 %fh, %fh, %br;'
probeh subh-m-f16-b32-dst                 err 'sub.f16 %br, %fh, %fh;'
probeh subh-m-f16-f16x2-src               err 'sub.f16 %fh, %fh, %hx;'
probeh subh-m-f16-f16x2-dst               err 'sub.f16 %hx, %fh, %fh;'
probeh subh-m-f16-b64-src                 err 'sub.f16 %fh, %fh, %bd;'
probeh subh-m-f16-b64-dst                 err 'sub.f16 %bd, %fh, %fh;'
probeh subh-m-f16-vf16-src                ok  'sub.f16 %fh, %fh, %vfh.y;'
probeh subh-m-f16-vf16-dst                ok  'sub.f16 %vfh.y, %fh, %fh;'
probeh subh-m-f16-vb16-src                ok  'sub.f16 %fh, %fh, %vh.y;'
probeh subh-m-f16-vb16-dst                ok  'sub.f16 %vh.y, %fh, %fh;'
probeh subh-m-f16-vb32-src                err 'sub.f16 %fh, %fh, %vb.y;'
probeh subh-m-f16-vb32-dst                err 'sub.f16 %vb.y, %fh, %fh;'
probeh subh-m-f16-vf16x2-src              err 'sub.f16 %fh, %fh, %vhx.y;'
probeh subh-m-f16-vf16x2-dst              err 'sub.f16 %vhx.y, %fh, %fh;'
probeh subh-m-f16-vb64-src                err 'sub.f16 %fh, %fh, %vd.y;'
probeh subh-m-f16-vb64-dst                err 'sub.f16 %vd.y, %fh, %fh;'
probeh subh-m-f16-vu32-src                err 'sub.f16 %fh, %fh, %w.y;'
probeh subh-m-f16-vu32-dst                err 'sub.f16 %w.y, %fh, %fh;'
probeh subh-m-f16x2-f16-src               err 'sub.f16x2 %br, %br, %fh;'
probeh subh-m-f16x2-f16-dst               err 'sub.f16x2 %fh, %br, %br;'
probeh subh-m-f16x2-b16-src               err 'sub.f16x2 %br, %br, %bh;'
probeh subh-m-f16x2-b16-dst               err 'sub.f16x2 %bh, %br, %br;'
probeh subh-m-f16x2-u16-src               err 'sub.f16x2 %br, %br, %h;'
probeh subh-m-f16x2-u16-dst               err 'sub.f16x2 %h, %br, %br;'
probeh subh-m-f16x2-b32-src               ok  'sub.f16x2 %br, %br, %br;'
probeh subh-m-f16x2-b32-dst               ok  'sub.f16x2 %br, %br, %br;'
# STRICTER: not a type the section names for the operands
probeh subh-m-f16x2-f16x2-src             ok  'sub.f16x2 %br, %br, %hx;'
# STRICTER: not a type the section names for the operands
probeh subh-m-f16x2-f16x2-dst             ok  'sub.f16x2 %hx, %br, %br;'
probeh subh-m-f16x2-b64-src               err 'sub.f16x2 %br, %br, %bd;'
probeh subh-m-f16x2-b64-dst               err 'sub.f16x2 %bd, %br, %br;'
probeh subh-m-f16x2-vf16-src              err 'sub.f16x2 %br, %br, %vfh.y;'
probeh subh-m-f16x2-vf16-dst              err 'sub.f16x2 %vfh.y, %br, %br;'
probeh subh-m-f16x2-vb16-src              err 'sub.f16x2 %br, %br, %vh.y;'
probeh subh-m-f16x2-vb16-dst              err 'sub.f16x2 %vh.y, %br, %br;'
probeh subh-m-f16x2-vb32-src              ok  'sub.f16x2 %br, %br, %vb.y;'
probeh subh-m-f16x2-vb32-dst              ok  'sub.f16x2 %vb.y, %br, %br;'
# STRICTER: not a type the section names for the operands
probeh subh-m-f16x2-vf16x2-src            ok  'sub.f16x2 %br, %br, %vhx.y;'
# STRICTER: not a type the section names for the operands
probeh subh-m-f16x2-vf16x2-dst            ok  'sub.f16x2 %vhx.y, %br, %br;'
probeh subh-m-f16x2-vb64-src              err 'sub.f16x2 %br, %br, %vd.y;'
probeh subh-m-f16x2-vb64-dst              err 'sub.f16x2 %vd.y, %br, %br;'
probeh subh-m-f16x2-vu32-src              err 'sub.f16x2 %br, %br, %w.y;'
probeh subh-m-f16x2-vu32-dst              err 'sub.f16x2 %w.y, %br, %br;'
probeh subh-m-bf16-f16-src                err 'sub.bf16 %bh, %bh, %fh;'
probeh subh-m-bf16-f16-dst                err 'sub.bf16 %fh, %bh, %bh;'
probeh subh-m-bf16-b16-src                ok  'sub.bf16 %bh, %bh, %bh;'
probeh subh-m-bf16-b16-dst                ok  'sub.bf16 %bh, %bh, %bh;'
probeh subh-m-bf16-u16-src                err 'sub.bf16 %bh, %bh, %h;'
probeh subh-m-bf16-u16-dst                err 'sub.bf16 %h, %bh, %bh;'
probeh subh-m-bf16-b32-src                err 'sub.bf16 %bh, %bh, %br;'
probeh subh-m-bf16-b32-dst                err 'sub.bf16 %br, %bh, %bh;'
probeh subh-m-bf16-f16x2-src              err 'sub.bf16 %bh, %bh, %hx;'
probeh subh-m-bf16-f16x2-dst              err 'sub.bf16 %hx, %bh, %bh;'
probeh subh-m-bf16-b64-src                err 'sub.bf16 %bh, %bh, %bd;'
probeh subh-m-bf16-b64-dst                err 'sub.bf16 %bd, %bh, %bh;'
probeh subh-m-bf16-vf16-src               err 'sub.bf16 %bh, %bh, %vfh.y;'
probeh subh-m-bf16-vf16-dst               err 'sub.bf16 %vfh.y, %bh, %bh;'
probeh subh-m-bf16-vb16-src               ok  'sub.bf16 %bh, %bh, %vh.y;'
probeh subh-m-bf16-vb16-dst               ok  'sub.bf16 %vh.y, %bh, %bh;'
probeh subh-m-bf16-vb32-src               err 'sub.bf16 %bh, %bh, %vb.y;'
probeh subh-m-bf16-vb32-dst               err 'sub.bf16 %vb.y, %bh, %bh;'
probeh subh-m-bf16-vf16x2-src             err 'sub.bf16 %bh, %bh, %vhx.y;'
probeh subh-m-bf16-vf16x2-dst             err 'sub.bf16 %vhx.y, %bh, %bh;'
probeh subh-m-bf16-vb64-src               err 'sub.bf16 %bh, %bh, %vd.y;'
probeh subh-m-bf16-vb64-dst               err 'sub.bf16 %vd.y, %bh, %bh;'
probeh subh-m-bf16-vu32-src               err 'sub.bf16 %bh, %bh, %w.y;'
probeh subh-m-bf16-vu32-dst               err 'sub.bf16 %w.y, %bh, %bh;'
probeh subh-m-bf16x2-f16-src              err 'sub.bf16x2 %br, %br, %fh;'
probeh subh-m-bf16x2-f16-dst              err 'sub.bf16x2 %fh, %br, %br;'
probeh subh-m-bf16x2-b16-src              err 'sub.bf16x2 %br, %br, %bh;'
probeh subh-m-bf16x2-b16-dst              err 'sub.bf16x2 %bh, %br, %br;'
probeh subh-m-bf16x2-u16-src              err 'sub.bf16x2 %br, %br, %h;'
probeh subh-m-bf16x2-u16-dst              err 'sub.bf16x2 %h, %br, %br;'
probeh subh-m-bf16x2-b32-src              ok  'sub.bf16x2 %br, %br, %br;'
probeh subh-m-bf16x2-b32-dst              ok  'sub.bf16x2 %br, %br, %br;'
probeh subh-m-bf16x2-f16x2-src            err 'sub.bf16x2 %br, %br, %hx;'
probeh subh-m-bf16x2-f16x2-dst            err 'sub.bf16x2 %hx, %br, %br;'
probeh subh-m-bf16x2-b64-src              err 'sub.bf16x2 %br, %br, %bd;'
probeh subh-m-bf16x2-b64-dst              err 'sub.bf16x2 %bd, %br, %br;'
probeh subh-m-bf16x2-vf16-src             err 'sub.bf16x2 %br, %br, %vfh.y;'
probeh subh-m-bf16x2-vf16-dst             err 'sub.bf16x2 %vfh.y, %br, %br;'
probeh subh-m-bf16x2-vb16-src             err 'sub.bf16x2 %br, %br, %vh.y;'
probeh subh-m-bf16x2-vb16-dst             err 'sub.bf16x2 %vh.y, %br, %br;'
probeh subh-m-bf16x2-vb32-src             ok  'sub.bf16x2 %br, %br, %vb.y;'
probeh subh-m-bf16x2-vb32-dst             ok  'sub.bf16x2 %vb.y, %br, %br;'
probeh subh-m-bf16x2-vf16x2-src           err 'sub.bf16x2 %br, %br, %vhx.y;'
probeh subh-m-bf16x2-vf16x2-dst           err 'sub.bf16x2 %vhx.y, %br, %br;'
probeh subh-m-bf16x2-vb64-src             err 'sub.bf16x2 %br, %br, %vd.y;'
probeh subh-m-bf16x2-vb64-dst             err 'sub.bf16x2 %vd.y, %br, %br;'
probeh subh-m-bf16x2-vu32-src             err 'sub.bf16x2 %br, %br, %w.y;'
probeh subh-m-bf16x2-vu32-dst             err 'sub.bf16x2 %w.y, %br, %br;'
# TARGET: half-precision arithmetic needs sm_53 ("f16 arithemetic and compare
# instructions", as ptxas spells it); an `.f16` register does not
probet subh-f16-target                   err sm_52 'sub.f16 %bh, %bh, %bh;'
probet subh-f16x2-target                 err sm_52 'sub.f16x2 %br, %br, %br;'
probet subh-f16-target-53                ok  sm_53 'sub.f16 %bh, %bh, %bh;'
probet subh-f16x2-target-53              ok  sm_53 'sub.f16x2 %br, %br, %br;'
probet subh-f16-register-only            ok  sm_52 'mov.b16 %bh, %fh;'
# TARGET: `sub.bf16` and `sub.bf16x2` are from PTX 7.8 and need sm_90
TARGET=sm_80 probe subh-bf16-target      err 'sub.bf16 %bh, %bh, %bh;'
TARGET=sm_86 probe subh-bf16x2-target    err 'sub.bf16x2 %br, %br, %br;'

## sub, mixed precision (9.7.5.2); examples in Tests/Instructions/SubMixed.lean; one more under
## sub, integer, and five under sub, half precision
# the example of the spec: `.sat` after the types, an `.f16` register as `a`
probe subm-example                     ok  'sub.rz.f32.f16.sat %f, %fh, %f;'
probe subm-rz                          ok  'sub.rz.f32.f16 %f, %fh, %f;'
probe subm-rm                          ok  'sub.rm.f32.f16 %f, %fh, %f;'
probe subm-rp                          ok  'sub.rp.f32.f16 %f, %fh, %f;'
probe subm-sat                         ok  'sub.rn.sat.f32.f16 %f, %fh, %f;'
# without a rounding modifier
probe subm-unrounded-sat               ok  'sub.sat.f32.f16 %f, %fh, %f;'
probe subm-bf16                        ok  'sub.rn.f32.bf16 %f, %bh, %f;'
# `.sat` after the types, as in the example of the spec
probe subm-bf16-sat-last               ok  'sub.rz.f32.bf16.sat %f, %bh, %f;'
probe subm-bf16-unrounded              ok  'sub.f32.bf16 %f, %bh, %f;'
probe subm-bf16-f16-register           err 'sub.rn.f32.bf16 %f, %fh, %f;'
probe subm-f16-bits-register           ok  'sub.rn.f32.f16 %f, %bh, %f;'
probe subm-ftz                         err 'sub.rn.ftz.f32.f16 %f, %fh, %f;'
probe subm-cc                          err 'sub.rn.cc.f32.f16 %f, %fh, %f;'
probe subm-types-swapped               err 'sub.rn.f16.f32 %f, %fh, %f;'
probe subm-operands-swapped            err 'sub.rn.f32.f16 %f, %f, %fh;'
probe subm-two-halves                  err 'sub.rn.f32.f16 %f, %fh, %fh;'
probe subm-two-singles                 err 'sub.rn.f32.f16 %f, %f, %f;'
probe subm-u16-register                err 'sub.rn.f32.f16 %f, %h, %f;'
probe subm-u32-register                err 'sub.rn.f32.f16 %f, %fh, %r;'
probe subm-u32-destination             err 'sub.rn.f32.f16 %r, %fh, %f;'
probe subm-double-register             err 'sub.rn.f32.f16 %f, %fh, %fd;'
probe subm-bits-registers              ok  'sub.rn.f32.f16 %br, %fh, %br;'
probe subm-constant                    ok  'sub.rn.f32.f16 %f, %fh, 1.0;'
probe subm-hex-constant                ok  'sub.rn.f32.f16 %f, %fh, 0f3f800000;'
probe subm-double-constant             ok  'sub.rn.f32.f16 %f, %fh, 0d3ff0000000000000;'
probe subm-integer-constant            err 'sub.rn.f32.f16 %f, %fh, 1;'
# the 16-bit operand is not a constant
probe subm-half-constant               err 'sub.rn.f32.f16 %f, 1.0, %f;'
probe subm-half-hex-constant           err 'sub.rn.f32.f16 %f, 0f3f800000, %f;'
probe subm-component-source            ok  'sub.rn.f32.f16 %f, %vh.x, %vb.y;'
probe subm-bf16-component-source       ok  'sub.rn.f32.bf16 %f, %vh.x, %f;'
probe subm-component-destination       ok  'sub.rn.f32.f16 %vb.x, %fh, %f;'
probe subm-unrounded-component-destination ok 'sub.f32.bf16 %vf.z, %bh, %f;'
# DEVICE: a guarded write to a component (D1)
probe subm-guarded-component           ok  '@%p sub.rn.f32.f16 %vb.x, %fh, %f;'
# DEVICE: `.sat` with a component as destination does not clamp (D2)
probe subm-sat-component               ok  'sub.rn.sat.f32.f16 %vb.y, %fh, %f;'
probeh subm-half-component-source      ok  'sub.rn.f32.f16 %f, %vfh.y, %vf.w;'
probe subm-packed-half-register        err 'sub.rn.f32.f16 %f, %hx, %f;'
probe subm-negative-constant           ok  'sub.rn.f32.f16 %f, %fh, -1.5;'
probe subm-component-wide              err 'sub.rn.f32.f16 %f, %vb.x, %f;'
probe subm-vector                      err 'sub.rn.f32.f16 %f, %vh, %f;'
probe subm-bucket                      err 'sub.rn.f32.f16 _, %fh, %f;'
probe subm-special-register            err 'sub.rn.f32.f16 %f, %fh, %laneid;'
probe subm-guard                       ok  '@%p sub.rn.f32.f16 %f, %fh, %f;'
probe subm-f64                         err 'sub.rn.f64.f16 %fd, %fh, %fd;'
probe subm-f64-f32                     err 'sub.rn.f64.f32 %fd, %f, %fd;'
probe subm-integer-type                err 'sub.rn.u32.f16 %r, %fh, %r;'
probe subm-rounding-twice              err 'sub.rn.rn.f32.f16 %f, %fh, %f;'
# STRICTER: the syntax of the spec has `.sat` once
probe subm-sat-twice                   ok  'sub.rn.sat.sat.f32.f16 %f, %fh, %f;'
# STRICTER: the order of the syntax, `{.rnd}{.sat}` and then the types (or `.sat` last, as in
# the example of the spec)
probe subm-modifier-order              ok  'sub.f32.sat.f16.rn %f, %fh, %f;'
# STRICTER
probe subm-rounding-after-types        ok  'sub.f32.f16.rn %f, %fh, %f;'
# STRICTER
probe subm-sat-before-rounding         ok  'sub.sat.rn.f32.f16 %f, %fh, %f;'
# STRICTER
probe subm-sat-between-types           ok  'sub.rn.f32.sat.f16 %f, %fh, %f;'
# STRICTER
probe subm-sat-last-rounding-last      ok  'sub.sat.f32.f16.rz %f, %fh, %f;'
probe subm-sat-last-unrounded          ok  'sub.f32.f16.sat %f, %fh, %f;'
# STRICTER: `.sat` twice, also after the types
probe subm-sat-last-twice              ok  'sub.rz.f32.bf16.sat.sat %f, %bh, %f;'
# STRICTER: `.pred` as a modifier
probe subm-pred-modifier               ok  'sub.rn.pred.f32.f16 %f, %fh, %f;'
# STRICTER: a function as a source
probe subm-function                    ok  'sub.rn.f32.f16 %f, %fh, inc;'
# STRICTER
probe subm-kernel                      ok  'sub.rn.f32.f16 %f, %fh, k;'
probe subm-two-operands                err 'sub.rn.f32.f16 %f, %fh;'
probe subm-three-types                 err 'sub.rn.f32.f16.f32 %f, %fh, %f;'
probe subm-packed-narrow               err 'sub.rn.f32.f16x2 %f, %br, %f;'
probe subm-packed-wide                 err 'sub.rn.f32x2.f16x2 %bd, %br, %bd;'
# NEWER: in the spec from PTX 9.4 (9.7.5.2); the ptxas of CUDA 13.2 does not know it
probe subm-packed-up                   err 'sub.rn.f32x2.f16x2.f32x2 %bd, %br, %bd;'
# NEWER
probe subm-packed-up-bf16              err 'sub.f32x2.bf16x2.f32x2 %bd, %br, %bd;'
# NEWER
probe subm-packed-up-rp                err 'sub.rp.f32x2.bf16x2.f32x2 %bd, %br, %bd;'
# NEWER
probe subm-packed-up-component         err 'sub.rm.f32x2.f16x2.f32x2 %vd.y, %vb.x, %vd.x;'
# NEWER: a guarded write to a component (D1)
probe subm-packed-up-guarded-component err '@%p sub.rm.f32x2.f16x2.f32x2 %vd.y, %br, %bd;'
probe subm-packed-up-guard             err '@%p sub.rn.f32x2.f16x2.f32x2 %bd, %br, %bd;'
# PART: the section does not say what `.ftz` does here
probe subm-packed-down                 err 'sub.rz.ftz.f16x2.f32x2.f32x2 %br, %bd, %bd;'
# NEWER
probe subm-packed-down-bf16            err 'sub.rz.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
probe subm-packed-down-rn              err 'sub.rn.ftz.f16x2.f32x2.f32x2 %br, %bd, %bd;'
probe subm-packed-down-no-ftz          err 'sub.rz.f16x2.f32x2.f32x2 %br, %bd, %bd;'
probe subm-packed-down-bf16-ftz        err 'sub.rz.ftz.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
probe subm-packed-down-bf16-rn         err 'sub.rn.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
probe subm-packed-down-bf16-unrounded  err 'sub.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
probe subm-packed-down-registers       err 'sub.rz.bf16x2.f32x2.f32x2 %bd, %bd, %bd;'
probe subm-packed-up-sat               err 'sub.rn.sat.f32x2.f16x2.f32x2 %bd, %br, %bd;'
probe subm-packed-up-ftz               err 'sub.rn.ftz.f32x2.f16x2.f32x2 %bd, %br, %bd;'
probe subm-packed-up-registers         err 'sub.rn.f32x2.f16x2.f32x2 %bd, %bd, %bd;'
probe subm-packed-up-constant          err 'sub.rn.f32x2.f16x2.f32x2 %bd, %br, 0d3ff0000000000000;'
probe subm-packed-up-order             err 'sub.f32x2.f16x2.f32x2.rn %bd, %br, %bd;'
probe subm-packed-four-types           err 'sub.rn.f32x2.f16x2.f32x2.f32x2 %bd, %br, %bd;'
TARGET=sm_100 probe subm-target        ok  'sub.rn.f32.f16 %f, %fh, %f;'
# TARGET: `sm_100` or higher
TARGET=sm_90 probe subm-target-lower   err 'sub.rn.f32.f16 %f, %fh, %f;'
# TARGET
TARGET=sm_90 probe subm-target-lower-bf16 err 'sub.rn.f32.bf16 %f, %bh, %f;'

## add: the packed integer types (9.7.1.1); more under add above (add.cc is under add.cc and addc)
probe addp-s16x2                         ok  'add.s16x2 %br, %br, %br;'
TARGET=sm_120f probe addp-u8x4           ok  'add.u8x4 %br, %br, %br;'
TARGET=sm_120f probe addp-s8x4           ok  'add.s8x4 %br, %br, %br;'
TARGET=sm_120f probe addp-sat            ok  'add.sat.u16x2 %br, %br, %br;'
TARGET=sm_120f probe addp-sat-s16x2      ok  'add.sat.s16x2 %br, %br, %br;'
TARGET=sm_120f probe addp-sat-u8x4       ok  'add.sat.u8x4 %br, %br, %br;'
TARGET=sm_120f probe addp-sat-s8x4       ok  'add.sat.s8x4 %br, %br, %br;'
# the example of the section, with `.sat` after the type
TARGET=sm_120f probe addp-s8x4-sat       ok  'add.s8x4.sat %br, %br, %br;'
TARGET=sm_120f probe addp-u16x2-sat      ok  'add.u16x2.sat %br, %br, %br;'
# TARGET: the decoder accepts them, and the feature table decides: `.u16x2` and `.s16x2`
# need sm_90; `.sat` with them, and `.u8x4` and `.s8x4`, sm_107f or sm_120f and higher in
# their families
TARGET=sm_89 probe addp-u16x2-target     err 'add.u16x2 %br, %br, %br;'
probe addp-sat-base-target               err 'add.sat.s16x2 %br, %br, %br;'
probe addp-s8x4-base-target              err 'add.s8x4 %br, %br, %br;'
TARGET=sm_100f probe addp-u8x4-other-family err 'add.u8x4 %br, %br, %br;'
# the operands of a packed type are `.b32` registers
probe addp-u32-register                  err 'add.u16x2 %r, %r, %r2;'
probe addp-s32-register                  err 'add.s16x2 %s, %s, %s;'
probe addp-u32-destination               err 'add.u16x2 %r, %br, %br;'
TARGET=sm_120f probe addp-u32-register-x4 err 'add.u8x4 %r, %r, %r2;'
probe addp-single-register               err 'add.u16x2 %br, %f, %br;'
probe addp-narrow                        err 'add.u16x2 %br, %bh, %br;'
probe addp-wide                          err 'add.u16x2 %br, %bd, %br;'
probe addp-constant                      err 'add.u16x2 %br, %br, 1;'
TARGET=sm_120f probe addp-constant-x4    err 'add.s8x4 %br, 1, %br;'
probe addp-component                     ok  'add.u16x2 %vb.x, %vb.y, %br;'
probe addp-integer-component             err 'add.u16x2 %br, %v.x, %v.y;'
probe addp-bucket                        err 'add.u16x2 _, %br, %br;'
probe addp-special-register              err 'add.u16x2 %br, %laneid, %br;'
probe addp-rounded                       err 'add.rn.u16x2 %br, %br, %br;'
probe addp-ftz                           err 'add.ftz.s16x2 %br, %br, %br;'
probe addp-cc                            err 'add.cc.u16x2 %br, %br, %br;'
probe addp-two-types                     err 'add.u16x2.u32 %br, %br, %br;'
# STRICTER: the syntax of the spec has `.sat` once
TARGET=sm_120f probe addp-sat-twice      ok  'add.sat.sat.u8x4 %br, %br, %br;'
# STRICTER: "operands d, a and b have type .b32"; ptxas takes an `.f16x2` register
probe addp-f16x2-register                ok  'add.u16x2 %hx, %hx, %hx;'
probe addp-guard                         ok  '@%p add.u16x2 %br, %br, %br;'
TARGET=sm_120f probe addp-guard-sat      ok  '@!%p add.sat.s8x4 %br, %br, %br;'
# DEVICE: D1
probe addp-guard-component               ok  '@%p add.u16x2 %vb.y, %br, %br;'
# refused with the other components (Sem.guardSafe), though the device keeps its value
TARGET=sm_120f probe addp-guard-first-component ok '@%p add.s8x4 %vb.x, %br, %br;'
# DEVICE: D2
TARGET=sm_120f probe addp-sat-component  ok  'add.sat.u16x2 %vb.y, %br, %br;'
TARGET=sm_120f probe addp-sat-first-component ok 'add.sat.s8x4 %vb.x, %br, %br;'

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
probe mov-address-offset                 ok  'mov.u64 %d, g+4;'
probe mov-function-address               ok  'mov.u64 %d, k;'
# "only .u32 or .u64 instruction types are allowed"; a signed type with a warning
probe mov-function-address-s64           ok  'mov.s64 %d, inc;'
# STRICTER: ptxas takes a function name with every type
probe mov-function-address-b64           ok  'mov.b64 %bd, inc;'
# STRICTER
probe mov-function-address-b32           ok  'mov.b32 %br, inc;'
# PART: a 32-bit type for a 64-bit address
probe mov-function-address-u32           ok  'mov.u32 %r, k;'
# PART
probe mov-function-address-s32           ok  'mov.s32 %s, inc;'
# PART: a signed type is allowed, and 16 bits are narrower than an address
probe mov-function-address-s16           ok  'mov.s16 %sh, inc;'
# STRICTER
probe mov-function-address-f64           ok  'mov.f64 %fd, k;'
# STRICTER
probe mov-function-address-pred          ok  'mov.pred %p, k;'
probe mov-function-offset                err 'mov.u64 %d, inc+4;'

# The address of a variable (9.7.10.3): 32-bit types for the spaces other than global
# memory, offsets of any size, and what is not defined.
probe mov-u32-r-s ok 'mov.u32 %r, s;'
probe mov-s32-s-c ok 'mov.s32 %s, c;'
probe mov-b32-br-l ok 'mov.b32 %br, l;'
probe mov-u32-r-pbuf ok 'mov.u32 %r, pbuf;'
probe mov-u32-r-s-plus-4 ok 'mov.u32 %r, s+4;'
# PART: a `.global` address does not fit 32 bits
probe mov-u32-r-g-plus-4 ok 'mov.u32 %r, g+4;'
# PART: the decoder does not tell `g+0` from `g`, which ptxas rejects with a 32-bit type
probe mov-u32-r-g-plus-0 ok 'mov.u32 %r, g+0;'
# PART: an address does not fit 16 bits
probe mov-u16-h-s ok 'mov.u16 %h, s;'
probe mov-u64-d-g-plus-2-32 ok 'mov.u64 %d, g+4294967296;'
probe mov-u64-d-s-minus-8 ok 'mov.u64 %d, s+-8;'
probe mov-u64-d-l-plus-2-40 ok 'mov.u64 %d, l+1099511627792;'
probe mov-u64-d-g-plus-float err 'mov.u64 %d, g+1.5;'
# PART: an array element
probe mov-u32-r-s-at-1 ok 'mov.u32 %r, s[1];'
probef mov-callee-param ok 'mov.u32 %x, a;'
probef mov-callee-return-param ok 'mov.u32 %x, res;'
probem mov-texref ok '.global .texref tx;' 'mov.u64 %d, tx;'
probem mov-surfref ok '.global .surfref sf;' 'mov.u64 %d, sf;'
# COARSE: the decoder does not see that the variable is opaque ("Indirect access to texture requires .u64 type")
probem mov-texref-u32 err '.global .texref tx;' 'mov.u32 %r, tx;'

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
probe ld-address-32-bit              err 'ld.global.u32 %r, [%r2];'
# DEVICE: D31, an address register of 16 or 8 bits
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
# STRICTER: a constant is not an element of a source list (6.4.3, Notes)
probe st-vector-list-constant          ok  'st.global.v2.u32 [g], {%r, 7};'
# STRICTER: a constant is not an element of a source list (6.4.3, Notes)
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
# STRICTER: "Operand b must be in the .reg state space"; a special register is in .sreg
probe st-vector-list-special           ok  'st.global.v2.u32 [g], {%r, %laneid};'
# STRICTER: a scalar store refuses `.f32` for a `.u32` register
probe st-vector-list-float-type        ok  'st.global.v2.f32 [g], {%r, %r2};'
probe st-vector-list-component-constant  err 'st.global.v2.u32 [g], {%v.y, 5};'
probe st-vector-list-int-constant-float  err 'st.global.v2.b32 [g], {%f, 5};'
# STRICTER: a constant is not an element of a source list (6.4.3, Notes)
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

## set: the types

probe set-u32-u32                      ok  'set.eq.u32.u32 %r, %r, %r2;'
probe set-dtype-s32                    ok  'set.lt.s32.s32 %s, %s, %s;'
probe set-dtype-f32                    ok  'set.lt.f32.f32 %f, %f, %f;'
probe set-b16                          ok  'set.eq.u32.b16 %r, %bh, %bh;'
probe set-b32                          ok  'set.ne.u32.b32 %r, %br, %br;'
probe set-b64                          ok  'set.eq.s32.b64 %s, %bd, %bd;'
probe set-u16                          ok  'set.hi.u32.u16 %r, %h, %h;'
probe set-u64                          ok  'set.lo.f32.u64 %f, %d, %d;'
probe set-s16                          ok  'set.ge.s32.s16 %s, %sh, %sh;'
probe set-s64                          ok  'set.lt.u32.s64 %r, %d, %d;'
probe set-f64                          ok  'set.nan.u32.f64 %r, %fd, %fd;'
probe set-u8                           err 'set.eq.u32.u8 %r, %b, %b;'
probe set-pred-type                    err 'set.eq.u32.pred %r, %p, %p2;'
probe set-b128                         err 'set.eq.u32.b128 %r, %q, %q;'
probe set-dtype-b32                    err 'set.eq.b32.u32 %br, %r, %r2;'
probe set-dtype-u64                    err 'set.eq.u64.u32 %d, %r, %r2;'
probe set-dtype-f64                    err 'set.eq.f64.u32 %fd, %r, %r2;'
# `.u16` is a destination type of half-precision `set` only, with `.f16` or `.bf16`
probe set-dtype-u16                    err 'set.eq.u16.u32 %h, %r, %r2;'
probe set-one-type                     err 'set.lt.u32 %r, %r, %r2;'
probe set-three-types                  err 'set.lt.u32.u32.u32 %r, %r, %r2;'

## set: comparisons

probe set-lt-b32                       err 'set.lt.u32.b32 %r, %br, %br;'
probe set-lo-s32                       err 'set.lo.u32.s32 %r, %s, %s;'
probe set-lo-f32                       err 'set.lo.u32.f32 %r, %f, %f;'
probe set-equ-u32                      err 'set.equ.u32.u32 %r, %r, %r2;'
probe set-num-f64                      ok  'set.num.f32.f64 %f, %fd, %fd;'
probe set-no-cmp                       err 'set.u32.u32 %r, %r, %r2;'
probe set-two-cmps                     err 'set.lt.gt.u32.u32 %r, %r, %r2;'
probe set-ftz-f32                      ok  'set.lt.ftz.u32.f32 %r, %f, %f;'
probe set-ftz-f64                      err 'set.lt.ftz.u32.f64 %r, %fd, %fd;'
probe set-ftz-u32                      err 'set.eq.ftz.u32.u32 %r, %r, %r2;'
probe set-ftz-twice                    err 'set.lt.ftz.ftz.f32.f32 %f, %f, %f;'
probe set-rn                           err 'set.lt.rn.u32.f32 %r, %f, %f;'
probe set-sat                          err 'set.lt.sat.u32.u32 %r, %r, %r2;'

## set: the order of the modifiers, set.CmpOp.BoolOp{.ftz}.dtype.stype

# STRICTER
probe set-bool-first                   ok  'set.and.lt.u32.u32 %r, %r, %r2, %p;'
# STRICTER
probe set-type-first                   ok  'set.u32.lt.u32 %r, %r, %r2;'
# STRICTER
probe set-ftz-first                    ok  'set.ftz.lt.u32.f32 %r, %f, %f;'
# STRICTER
probe set-ftz-before-bool              ok  'set.lt.ftz.and.u32.f32 %r, %f, %f, %p;'
# STRICTER
probe set-ftz-last                     ok  'set.lt.u32.f32.ftz %r, %f, %f;'
# STRICTER
probe set-bool-after-type              ok  'set.lt.u32.and.u32 %r, %r, %r2, %p;'
# STRICTER: the syntax has no `.pred` among the modifiers
probe set-pred-mod                     ok  'set.lt.pred.u32.u32 %r, %r, %r2;'

## set: the Boolean operators and the third source

probe set-and                          ok  'set.lt.and.u32.u32 %r, %r, %r2, %p;'
probe set-or                           ok  'set.lt.or.s32.u32 %s, %r, %r2, %p;'
probe set-xor                          ok  'set.lt.xor.f32.u32 %f, %r, %r2, !%p;'
probe set-two-bools                    err 'set.lt.and.or.u32.u32 %r, %r, %r2, %p;'
probe set-bool-no-c                    err 'set.lt.and.u32.u32 %r, %r, %r2;'
probe set-c-no-bool                    err 'set.lt.u32.u32 %r, %r, %r2, %p;'
probe set-not-c-no-bool                err 'set.lt.u32.u32 %r, %r, %r2, !%p;'
probe set-c-u32                        err 'set.lt.and.u32.u32 %r, %r, %r2, %r;'
probe set-c-var-offset                 err 'set.lt.and.u32.u32 %r, %r, %r2, g+4;'
probe set-c-float                      err 'set.lt.and.u32.u32 %r, %r, %r2, 1.5;'
probe set-c-sreg                       err 'set.lt.and.u32.u32 %r, %r, %r2, %tid.x;'
probe set-five-operands                err 'set.lt.and.u32.u32 %r, %r, %r2, %p, %p2;'
probe set-c-const-zero                 ok  'set.lt.and.u32.u32 %r, %r, %r2, 0;'
probe set-c-const-32                   ok  'set.lt.and.u32.u32 %r, %r, %r2, 0xffffffff;'
probe set-c-const-low-bits             ok  'set.lt.and.u32.u32 %r, %r, %r2, 0x100000001;'
# DEVICE: D4, true by the spec and false on the device
probe set-c-const-high-only            ok  'set.lt.and.u32.u32 %r, %r, %r2, 0x100000000;'
# DEVICE: D4
probe set-c-const-high-negative        ok  'set.lt.or.u32.u32 %r, %r, %r2, -0x100000000;'

## set: the destination

probe set-dst-b32                      ok  'set.eq.u32.u32 %br, %r, %r2;'
probe set-dst-s32                      ok  'set.eq.u32.u32 %s, %r, %r2;'
probe set-dst-f32-int                  err 'set.eq.u32.u32 %f, %r, %r2;'
probe set-dst-b32-f32                  ok  'set.eq.f32.u32 %br, %r, %r2;'
probe set-dst-u32-f32                  err 'set.eq.f32.u32 %r, %r, %r2;'
# a register wider than the destination type is not a destination (5.2.1)
probe set-dst-wide                     err 'set.eq.u32.u32 %d, %r, %r2;'
probe set-dst-wide-b64                 err 'set.eq.u32.u32 %bd, %r, %r2;'
probe set-dst-f64                      err 'set.eq.f32.u32 %fd, %r, %r2;'
probe set-dst-narrow                   err 'set.eq.u32.u32 %h, %r, %r2;'
probe set-dst-pred                     err 'set.eq.u32.u32 %p, %r, %r2;'
probe set-dst-bucket                   err 'set.eq.u32.u32 _, %r, %r2;'
probe set-dst-comp                     ok  'set.eq.u32.u32 %v.x, %r, %r2;'
probe set-dst-comp-f32                 ok  'set.eq.f32.u32 %vf.y, %r, %r2;'
probe set-dst-vector                   err 'set.eq.u32.u32 %w, %r, %r2;'
# STRICTER: `.f16x2` is not compatible with `.s32` (5.2.1)
probe set-dst-f16x2                    ok  'set.eq.s32.u32 %hx, %r, %r2;'
probe set-dst-f16x2-f32                err 'set.eq.f32.f32 %hx, %f, %f;'
probe set-two-operands                 err 'set.lt.u32.u32 %r, %r;'

## set: the sources

probe set-const                        ok  'set.lt.u32.u32 %r, 5, %r2;'
probe set-consts                       ok  'set.lt.u32.u32 %r, 3, 5;'
probe set-hexfloat                     ok  'set.lt.u32.f32 %r, 0f3f800000, %f;'
probe set-double-const-f32             ok  'set.eq.u32.f32 %r, 0d3ff0000000000000, %f;'
probe set-decimal-f64                  ok  'set.lt.f32.f64 %f, 1.5, %fd;'
# STRICTER: a single-precision constant where `.f64` is expected
probe set-single-const-f64             ok  'set.lt.f32.f64 %f, 0f3f800000, %fd;'
probe set-float-const-u32              err 'set.eq.u32.u32 %r, 0f3f800000, %r2;'
probe set-float-const-b32              ok  'set.eq.u32.b32 %r, 0f3f800000, %br;'
probe set-int-const-f32                err 'set.lt.u32.f32 %r, %f, 1;'
# STRICTER: `.f16x2` is not compatible with `.u32` (5.2.1)
probe set-src-f16x2                    ok  'set.eq.u32.u32 %r, %r, %hx;'
probe set-src-b32-f32                  ok  'set.lt.u32.f32 %r, %br, %f;'
probe set-src-u32-f32                  err 'set.lt.u32.f32 %r, %r, %f;'
probe set-src-f32-u32                  err 'set.lt.u32.u32 %r, %f, %br;'
probe set-src-narrow                   err 'set.lt.u32.u32 %r, %h, %r2;'
probe set-src-comp                     ok  'set.lt.u32.u32 %r, %v.x, %r2;'
probe set-sreg                         err 'set.lt.u32.u32 %r, %tid.x, %r2;'
probe set-vector                       err 'set.lt.u32.u32 %r, %w, %r2;'
probe set-var                          err 'set.lt.u32.u64 %r, g, %d;'
# STRICTER: an address is an operand of the memory instructions and of `mov` (6.4.1)
probe set-var-offset                   ok  'set.lt.u32.u32 %r, g+4, %r2;'
# STRICTER: a function name is an operand of `call` and `mov` (6.4.4)
probe set-func                         ok  'set.lt.u32.u64 %r, inc, %d;'
# STRICTER
probe set-kernel                       ok  'set.eq.u32.u64 %r, k, %d;'

## set: guards

probe set-guarded                      ok  '@%p set.lt.u32.u32 %r, %r, %r2;'
probe set-guarded-negated              ok  '@!%p set.lt.s32.s64 %s, %d, %d;'
# DEVICE: D27, the destination type `.f32`
probe set-guarded-f32                  ok  '@%p set.lt.f32.u32 %f, %r, %r2;'
# DEVICE: D27
probe set-guarded-f32-f64              ok  '@!%p set.lt.f32.f64 %br, %fd, %fd;'
# DEVICE: D27, a 16-bit source type
probe set-guarded-u16                  ok  '@%p set.lt.u32.u16 %r, %h, %h;'
# DEVICE: D27
probe set-guarded-b16                  ok  '@%p set.eq.s32.b16 %s, %bh, %bh;'
# DEVICE: D1
probe set-guarded-comp                 ok  '@%p set.lt.u32.u32 %v.y, %r, %r2;'
# a form that is not PTX is invalid under a guard too
probe set-guarded-invalid              err '@%p set.lt.u32.u32 %d, %r, %r2;'

## set: the examples of the section

# DEVICE: D27, a guard with the destination type `.f32`
probe set-example-and                  ok  '@%p set.lt.and.f32.s32 %f, %s, %s, %p2;'
probe set-example-eq                   ok  'set.eq.u32.u32 %r, %r, %r2;'
# TARGET: from PTX 9.4 on `sm_107f` (9.7.7.1); this ptxas takes `.version 9.2` at most. The decoder accepts it and names the feature `set.s16x2`
probe set-example-packed               err 'set.ge.s16x2 %br, %br, %br;'

## set: the packed types, from PTX 9.4 on sm_107f, which this ptxas does not know

# TARGET
probe set-packed-u16x2                 err 'set.lt.u16x2 %br, %br, %br;'
# TARGET
probe set-packed-u8x4                  err 'set.hs.u8x4 %br, %br, %br;'
# TARGET
probe set-packed-s8x4                  err 'set.ne.s8x4 %br, %br, %br;'
# TARGET
probe set-packed-comp                  err 'set.lt.u16x2 %vb.x, %vb.y, %br;'
# `lo`, `ls`, `hi`, `hs` are for unsigned values (Integer Notes)
probe set-packed-lo-s16x2              err 'set.lo.s16x2 %br, %br, %br;'
probe set-packed-ltu                   err 'set.ltu.u16x2 %br, %br, %br;'
probe set-packed-ftz                   err 'set.lt.ftz.u16x2 %br, %br, %br;'
probe set-packed-bool                  err 'set.lt.and.u16x2 %br, %br, %br, %p;'
probe set-packed-dtype                 err 'set.ge.u32.s16x2 %br, %br, %br;'
probe set-packed-type-first            err 'set.u16x2.lt %br, %br, %br;'
# "all operands must be of type .b32"
probe set-packed-u32-reg               err 'set.lt.u16x2 %r, %r, %r2;'
# TARGET: the decoder takes a constant as a .b32 value (from the text only; ptxas refuses one with add.u16x2, addp-constant)
probe set-packed-constant                err 'set.lt.u16x2 %br, %br, 1;'
# TARGET
probe set-packed-constants               err 'set.ge.s8x4 %br, -1, 0f3f800000;'
# TARGET; under a guard a component is not defined (D1)
probe set-packed-guarded-comp          err '@%p set.lt.u16x2 %vb.y, %br, %br;'

## set: half precision (9.7.8.1)

probe set-half-f16-dtype               ok  'set.eq.f16.u32 %fh, %r, %r2;'
probe set-half-u32-f16                 ok  'set.eq.u32.f16 %r, %fh, %fh;'
probe set-half-u16-f16                 ok  'set.eq.u16.f16 %h, %fh, %fh;'
probe set-half-f16x2                   ok  'set.eq.f16x2.f16x2 %br, %br, %br;'
probe set-half-ftz                     ok  'set.lt.ftz.u32.f16 %r, %fh, %fh;'
probe set-half-and                     ok  'set.eq.and.u32.f16 %r, %fh, %fh, !%p;'
probe set-half-f32-f16                 err 'set.eq.f32.f16 %f, %fh, %fh;'
probe set-half-const                   err 'set.eq.u32.f16 %r, %fh, 1.0;'
probe set-half-u32-reg                 err 'set.eq.u32.f16 %r, %r, %r2;'
# STRICTER: the comparisons of 9.7.8.1 are those for floating point
probe set-half-lo                      ok  'set.lo.f16.u32 %fh, %r, %r2;'
probe seth-f16-f32                       ok  'set.lt.ftz.f16.f32 %fh, %f, %f;'
probe seth-f16-dst-b16                   ok  'set.eq.f16.u32 %bh, %r, %r2;'
probe seth-f16-f64                       ok  'set.gtu.f16.f64 %fh, %fd, %fd;'
probe seth-f16-s16                       ok  'set.ge.f16.s16 %fh, %sh, %sh;'
probe seth-f16-b64                       ok  'set.ne.f16.b64 %fh, %bd, %bd;'
probe seth-f16-f16                       ok  'set.nan.f16.f16 %fh, %fh, %fh;'
probe seth-bf16-f32                      ok  'set.lt.bf16.f32 %bh, %f, %f;'
probe seth-bf16-f16                      ok  'set.lt.bf16.f16 %bh, %fh, %fh;'
probe seth-bf16-u64                      ok  'set.le.bf16.u64 %bh, %d, %d;'
probe seth-u16-f16                       ok  'set.lt.u16.f16 %h, %fh, %fh;'
probe seth-u16-dst-s16                   ok  'set.lt.u16.f16 %sh, %fh, %fh;'
probe seth-s16-bf16                      ok  'set.lt.s16.bf16 %sh, %bh, %bh;'
probe seth-s32-f16                       ok  'set.equ.s32.f16 %s, %fh, %fh;'
probe seth-u32-f16-b16                   ok  'set.lt.u32.f16 %r, %bh, %bh;'
probe seth-f16x2                         ok  'set.lt.ftz.f16x2.f16x2 %br, %br, %br;'
probe seth-f16x2-regs                    ok  'set.lt.f16x2.f16x2 %hx, %hx, %hx;'
probe seth-u32-f16x2                     ok  'set.lt.u32.f16x2 %r, %br, %br;'
probe seth-bf16x2                        ok  'set.lt.bf16x2.bf16x2 %br, %br, %br;'
probe seth-s32-bf16x2                    ok  'set.geu.s32.bf16x2 %s, %br, %br;'
probe seth-f16-bf16                      err  'set.lt.f16.bf16 %fh, %bh, %bh;'
# STRICTER: the source types of `set.CmpOp.bf16.stype` are those of `.stype`, which has no `.bf16`
probe seth-bf16-bf16                     ok  'set.lt.bf16.bf16 %bh, %bh, %bh;'
probe seth-b16-f16                       err  'set.lt.b16.f16 %bh, %fh, %fh;'
probe seth-u16-f16x2                     err  'set.lt.u16.f16x2 %h, %br, %br;'
probe seth-bf16x2-f16x2                  err  'set.lt.bf16x2.f16x2 %br, %br, %br;'
probe seth-f16x2-bf16x2                  err  'set.lt.f16x2.bf16x2 %br, %br, %br;'
probe seth-f16-f16x2                     err  'set.lt.f16.f16x2 %fh, %br, %br;'
probe seth-f16x2-f32                     err  'set.lt.f16x2.f32 %br, %f, %f;'
probe seth-one-type                      err  'set.lt.f16 %fh, %fh, %fh;'
probe seth-three-types                   err  'set.lt.u32.f16.f16 %r, %fh, %fh;'
probe seth-equ-u32                       err  'set.equ.f16.u32 %fh, %r, %r2;'
probe seth-num-s16                       err  'set.num.bf16.s16 %bh, %sh, %sh;'
probe seth-lt-b32                        err  'set.lt.f16.b32 %fh, %br, %br;'
probe seth-eq-b32                        ok  'set.eq.f16.b32 %fh, %br, %br;'
probe seth-lo-f16                        err  'set.lo.u32.f16 %r, %fh, %fh;'
# STRICTER: the comparisons of 9.7.8.1 are those for floating point
probe seth-hs-u16                        ok  'set.hs.bf16.u16 %bh, %h, %h;'
probe seth-ftz-f16-f16                   ok  'set.lt.ftz.f16.f16 %fh, %fh, %fh;'
probe seth-ftz-u16-f16                   ok  'set.lt.ftz.u16.f16 %h, %fh, %fh;'
probe seth-ftz-f64                       err  'set.lt.ftz.f16.f64 %fh, %fd, %fd;'
probe seth-ftz-u32                       err  'set.lt.ftz.f16.u32 %fh, %r, %r2;'
probe seth-ftz-b16                       err  'set.eq.ftz.f16.b16 %fh, %bh, %bh;'
probe seth-ftz-bf16-f32                  err  'set.lt.ftz.bf16.f32 %bh, %f, %f;'
probe seth-ftz-u16-bf16                  err  'set.lt.ftz.u16.bf16 %h, %bh, %bh;'
probe seth-ftz-u32-bf16x2                err  'set.lt.ftz.u32.bf16x2 %r, %br, %br;'
probe seth-ftz-twice                     err  'set.lt.ftz.ftz.u32.f16 %r, %fh, %fh;'
probe seth-rn                            err  'set.lt.rn.u32.f16 %r, %fh, %fh;'
# STRICTER: the syntax is `set.CmpOp{.ftz}.dtype.f16`
probe seth-ftz-last                      ok  'set.lt.u32.f16.ftz %r, %fh, %fh;'
# STRICTER: the syntax has the two types last
probe seth-type-first                    ok  'set.u32.lt.f16 %r, %fh, %fh;'
# STRICTER: the syntax has the two types last
probe seth-f16-first                     ok  'set.f16.lt.f32 %fh, %f, %f;'
# STRICTER: the syntax is `set.CmpOp.BoolOp{.ftz}.dtype.f16`
probe seth-ftz-before-bool               ok  'set.lt.ftz.and.u16.f16 %h, %fh, %fh, %p;'
# STRICTER: the syntax has the comparison first
probe seth-bool-first                    ok  'set.and.lt.u16.f16 %h, %fh, %fh, %p;'
# STRICTER: the syntax has no `.pred` among the modifiers
probe seth-pred-mod                      ok  'set.lt.pred.u32.f16 %r, %fh, %fh;'
probe seth-and                           ok  'set.lt.and.ftz.u16.f16 %h, %fh, %fh, %p;'
probe seth-or-not                        ok  'set.lt.or.f16.f32 %fh, %f, %f, !%p;'
probe seth-xor-bf16                      ok  'set.lt.xor.bf16.f32 %bh, %f, %f, %p;'
probe seth-c-const                       ok  'set.lt.and.f16.f16 %fh, %fh, %fh, 1;'
probe seth-c-const-f16x2                 ok  'set.lt.and.u32.f16x2 %r, %br, %br, 0;'
probe seth-c-const-bf16                  err  'set.lt.and.bf16.f32 %bh, %f, %f, 1;'
probe seth-c-const-u32-bf16              err  'set.lt.and.u32.bf16 %r, %bh, %bh, 1;'
probe seth-c-const-bf16x2                err  'set.lt.and.u32.bf16x2 %r, %br, %br, 0;'
# DEVICE: D4, true by the spec and false on the device
probe seth-c-const-high                  ok  'set.lt.and.u32.f16 %r, %fh, %fh, 0x100000000;'
probe seth-c-no-bool                     err  'set.lt.u32.f16 %r, %fh, %fh, %p;'
probe seth-bool-no-c                     err  'set.lt.and.u32.f16 %r, %fh, %fh;'
probe seth-two-bools                     err  'set.lt.and.or.u32.f16 %r, %fh, %fh, %p;'
probe seth-c-u32                         err  'set.lt.and.u32.f16 %r, %fh, %fh, %r;'
probe seth-dst-bucket                    err  'set.lt.u32.f16 _, %fh, %fh;'
probe seth-dst-u16-for-f16               err  'set.eq.f16.f16 %h, %fh, %fh;'
probe seth-dst-f16-for-bf16              err  'set.lt.bf16.f16 %fh, %fh, %fh;'
probe seth-dst-u32-for-f16x2             err  'set.lt.f16x2.f16x2 %r, %br, %br;'
probe seth-dst-wide                      err  'set.lt.u16.f16 %r, %fh, %fh;'
probe seth-dst-f32                       err  'set.lt.u32.f16 %f, %fh, %fh;'
probe seth-dst-b32-u32                   ok  'set.lt.u32.f16 %br, %fh, %fh;'
# STRICTER: `.f16x2` is not compatible with `.u32` (5.2.1)
probe seth-dst-f16x2-u32                 ok  'set.lt.u32.f16x2 %hx, %br, %br;'
probe seth-dst-f16x2-bf16x2              err  'set.lt.bf16x2.bf16x2 %hx, %br, %br;'
probe seth-dst-comp                      ok  'set.lt.f16.f16 %vh.y, %fh, %fh;'
probe seth-dst-comp-u32                  ok  'set.lt.u32.f16x2 %v.x, %br, %br;'
probe seth-dst-vector                    err  'set.lt.u32.f16x2 %w, %br, %br;'
probe seth-src-u16-for-f16               err  'set.lt.u32.f16 %r, %h, %h;'
probe seth-src-f16-for-bf16              err  'set.lt.u16.bf16 %h, %fh, %fh;'
probe seth-src-f16x2-regs                ok  'set.lt.u32.f16x2 %r, %hx, %hx;'
# STRICTER: `.f16x2` is not compatible with `.u32` (5.2.1)
probe seth-src-f16x2-u32                 ok  'set.eq.f16.u32 %fh, %hx, %hx;'
probe seth-src-f16x2-b32                 ok  'set.eq.f16.b32 %fh, %hx, %hx;'
probe seth-src-f16x2-for-bf16x2          err  'set.lt.u32.bf16x2 %r, %hx, %hx;'
probe seth-src-comp                      ok  'set.lt.u32.f16 %r, %vh.x, %vh.y;'
probe seth-src-comp-f16x2                ok  'set.lt.u32.f16x2 %r, %vb.x, %vb.y;'
probe seth-src-const-f16                 err  'set.lt.f16.f16 %fh, %fh, 0x3c00;'
probe seth-src-hexfloat-f16              err  'set.lt.u32.f16 %r, %fh, 0f3F800000;'
probe seth-src-const-f16x2               err  'set.lt.u32.f16x2 %r, %br, 0x3c003c00;'
probe seth-src-hexfloat-f32              ok  'set.lt.f16.f32 %fh, %f, 0f3F800000;'
probe seth-src-decimal-f32               ok  'set.lt.f16.f32 %fh, %f, 1.5;'
probe seth-src-int-u32                   ok  'set.lt.bf16.u32 %bh, %r, 5;'
# DEVICE: the device compares the low 32 bits of a double-precision constant with .bf16 and .f32 (docs/deviations.md, D40)
probe seth-bf16-f32-double               ok  'set.eq.bf16.f32 %bh, 0d3FF8000000000000, %f;'
# DEVICE: D40
probe seth-bf16-f32-decimal              ok  'set.eq.bf16.f32 %bh, %f, 1.5;'
# DEVICE: D40
probe seth-bf16-f32-two-consts           ok  'set.eq.bf16.f32 %bh, 0d3FF8000000000000, 0f3FC00000;'
probe seth-bf16-f32-single               ok  'set.eq.bf16.f32 %bh, 0f3FC00000, %f;'
probe seth-f16-f32-double                ok  'set.eq.f16.f32 %fh, 0d3FF8000000000000, %f;'
probe seth-bf16-f64-double               ok  'set.eq.bf16.f64 %bh, 0d3FF8000000000000, %fd;'
# STRICTER: a single-precision constant where `.f64` is expected
probe seth-src-single-f64                ok  'set.lt.f16.f64 %fh, %fd, 0f3F800000;'
probe seth-src-sreg                      err  'set.lt.f16.u32 %fh, %r, %tid.x;'
# STRICTER: an address is an operand of the memory instructions and of `mov` (6.4.1)
probe seth-src-var-offset                ok  'set.lt.f16.u32 %fh, %r, g+4;'
# STRICTER: a function name is an operand of `call` and `mov` (6.4.4)
probe seth-src-func                      ok  'set.lt.u32.f16 %r, %fh, inc;'
# STRICTER
probe seth-src-kernel                    ok  'set.lt.f16.u32 %fh, %r, k;'
probe seth-src-vector                    err  'set.lt.u32.f16x2 %r, %vb, %br;'
probe seth-two-operands                  err  'set.lt.u32.f16 %r, %fh;'
probe seth-guarded-u16                   ok  '@%p set.lt.u16.f16 %h, %fh, %fh;'
probe seth-guarded-u32-f16x2             ok  '@%p set.lt.u32.f16x2 %r, %br, %br;'
probe seth-guarded-bf16x2                ok  '@!%p set.lt.or.bf16x2.bf16x2 %br, %br, %br, %p2;'
# DEVICE: under a guard that does not hold the device changes the destination (docs/deviations.md, D27)
probe seth-guarded-f16                   ok  '@%p set.lt.f16.f32 %fh, %f, %f;'
# DEVICE: D27
probe seth-guarded-bf16                  ok  '@!%p set.lt.bf16.u32 %bh, %r, %r2;'
# DEVICE: D27
probe seth-guarded-u32-f16               ok  '@%p set.lt.u32.f16 %r, %fh, %fh;'
# DEVICE: D27
probe seth-guarded-s32-bf16              ok  '@%p set.lt.s32.bf16 %s, %bh, %bh;'
# DEVICE: a guarded write to a component (D1)
probe seth-guarded-comp                  ok  '@%p set.lt.u32.f16x2 %v.x, %br, %br;'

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
# half precision (9.7.8.2, SetpHalf.lean)
probe setp-f16                     ok  'setp.eq.f16 %p, %fh, %fh;'
probe setp-bf16                    ok  'setp.lt.bf16 %p, %bh, %bh;'
probe setp-f16x2                   ok  'setp.lt.f16x2 %p|%p2, %br, %br;'

## setp: modifiers

probe setp-no-cmp                  err 'setp.u32 %p, %r, %r2;'
probe setp-no-type                 err 'setp.eq %p, %r, %r2;'
probe setp-two-types               err 'setp.lt.u32.u32 %p, %r, %r2;'
# STRICTER: the syntax has setp.CmpOp{.BoolOp}{.ftz}.type, in this order
probe setp-type-first              ok  'setp.u32.eq %p, %r, %r2;'
probe setp-two-cmp                 err 'setp.eq.ne.u32 %p, %r, %r2;'
probe setp-ftz-f32                 ok  'setp.lt.ftz.f32 %p, %f, %f;'
# STRICTER
probe setp-ftz-first               ok  'setp.ftz.lt.f32 %p, %f, %f;'
# STRICTER
probe setp-ftz-last                ok  'setp.lt.f32.ftz %p, %f, %f;'
probe setp-ftz-f64                 err 'setp.lt.ftz.f64 %p, %fd, %fd;'
probe setp-ftz-u32                 err 'setp.lt.ftz.u32 %p, %r, %r;'
probe setp-ftz-twice               err 'setp.lt.ftz.ftz.f32 %p, %f, %f;'
probe setp-ftz-f16                 ok  'setp.lt.ftz.f16 %p, %fh, %fh;'
probe setp-rn                      err 'setp.lt.rn.f32 %p, %f, %f;'
# STRICTER: .pred is no modifier of setp
probe setp-pred-mod                ok  'setp.eq.pred.u32 %p, %r, %r2;'
# STRICTER
probe setp-pred-first              ok  'setp.pred.eq.u32 %p, %r, %r2;'
# STRICTER
probe setp-pred-last               ok  'setp.eq.u32.pred %p, %r, %r2;'
# STRICTER
probe setp-pred-twice              ok  'setp.eq.pred.pred.u32 %p, %r, %r2;'
# STRICTER: the order of 9.7.8.2 is that of 9.7.7.2
probe setp-half-type-first         ok  'setp.f16.lt %p, %fh, %fh;'

## setp: destinations

probe setp-pair                    ok  'setp.lt.u32 %p|%p2, %r, %r2;'
# PART: which of the two results the register holds is not said
probe setp-pair-same               ok  'setp.lt.u32 %p|%p, %r, %r2;'
# PART: refused as a form, also where the two results are equal (both true here)
probe setp-pair-same-equal         ok  'setp.eq.or.u32 %p|%p, %r, %r, 1;'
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
# STRICTER: the syntax has setp.CmpOp.BoolOp{.ftz}.type, in this order
probe setp-bool-first              ok  'setp.and.lt.u32 %p, %r, %r2, %p2;'
# STRICTER
probe setp-bool-after-type         ok  'setp.lt.u32.and %p, %r, %r2, %p2;'
probe setp-ftz-and                 ok  'setp.lt.and.ftz.f32 %p, %f, %f, %p2;'
# STRICTER
probe setp-ftz-before-bool         ok  'setp.lt.ftz.and.f32 %p, %f, %f, %p2;'
# STRICTER
probe setp-type-ftz-bool           ok  'setp.f32.lt.and.ftz %p, %f, %f, %p2;'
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
# STRICTER: an address is an operand of the memory instructions and of mov (6.4.1)
probe setp-var-offset              ok  'setp.eq.u32 %p, g+4, %r;'
# STRICTER: a function name is an operand of call and of mov (6.4.4)
probe setp-func                    ok  'setp.eq.u64 %p, inc, %d;'
# STRICTER
probe setp-kernel                  ok  'setp.eq.u32 %p, k, %r;'
probe setp-c-var-offset            err 'setp.lt.and.u32 %p, %r, %r2, g+4;'
probe setp-c-func                  err 'setp.lt.and.u32 %p, %r, %r2, inc;'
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

probe setp-half-lt                 ok  'setp.lt.f16 %p, %bh, %fh;'
probe setp-half-nan-bf16x2         ok  'setp.nan.bf16x2 %p|%p2, %br, %br;'
probe setp-half-and                ok  'setp.eq.and.f16 %p, %fh, %fh, !%p2;'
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

## setp, half precision (9.7.8.2): destinations

probe setph-bucket                  ok  'setp.eq.f16 _, %fh, %fh;'
probe setph-bucket-first            ok  'setp.eq.f16x2 _|%p, %br, %br;'
probe setph-bucket-second           ok  'setp.eq.f16x2 %p|_, %br, %br;'
probe setph-bucket-both             err 'setp.eq.f16x2 _|_, %br, %br;'
# PART: which of the two results the register holds is not said
probe setph-pair-same               ok  'setp.eq.f16x2 %p|%p, %br, %br;'
# STRICTER: the spec writes p|q for the types with two lanes
probe setph-bucket-alone-f16x2      ok  'setp.eq.f16x2 _, %br, %br;'
# DEVICE: ptxas crashes (segmentation fault) on the next two, as for setp (A11)
probe setph-guarded-bucket          err '@%p2 setp.eq.f16 _, %fh, %fh;'
probe setph-guarded-bucket-first    err '@%p2 setp.eq.f16x2 _|%p, %br, %br;'
probe setph-guarded-bucket-second   ok  '@%p2 setp.eq.f16x2 %p|_, %br, %br;'
probe setph-guarded                 ok  '@%p2 setp.eq.f16 %p, %fh, %fh;'
probe setph-guarded-not             ok  '@!%p2 setp.eq.and.bf16x2 %p|%p2, %br, %br, %p2;'
probe setph-dst-b16                 err 'setp.eq.f16 %bh, %fh, %fh;'
# STRICTER: the spec writes p alone for .f16 and .bf16
probe setph-f16-bucket-second       ok  'setp.eq.f16 %p|_, %fh, %fh;'
# STRICTER
probe setph-bf16-bucket-second      ok  'setp.eq.and.bf16 %p|_, %bh, %bh, %p2;'
probe setph-f16-bucket-first        err 'setp.eq.f16 _|%p, %fh, %fh;'

## setp, half precision: comparisons and modifiers

probe setph-num-bf16                ok  'setp.num.bf16 %p, %bh, %bh;'
probe setph-geu-ftz-f16x2           ok  'setp.geu.ftz.f16x2 %p|%p2, %br, %br;'
probe setph-ls-f16x2                err 'setp.ls.f16x2 %p|%p2, %br, %br;'
probe setph-two-types               err 'setp.eq.f16.f16 %p, %fh, %fh;'
probe setph-f16-bf16                err 'setp.eq.f16.bf16 %p, %bh, %bh;'
probe setph-rn                      err 'setp.eq.rn.f16 %p, %fh, %fh;'
probe setph-ftz-twice               err 'setp.eq.ftz.ftz.f16 %p, %fh, %fh;'
probe setph-bool-ftz                ok  'setp.eq.and.ftz.f16 %p, %fh, %fh, %p2;'
# STRICTER: the syntax has setp.CmpOp{.BoolOp}{.ftz}.type, in this order
probe setph-ftz-last                ok  'setp.eq.f16.ftz %p, %fh, %fh;'
# STRICTER
probe setph-ftz-first               ok  'setp.ftz.eq.f16 %p, %fh, %fh;'
# STRICTER
probe setph-bool-first              ok  'setp.and.eq.f16 %p, %fh, %fh, %p2;'
# STRICTER
probe setph-bool-last               ok  'setp.eq.f16.and %p, %fh, %fh, %p2;'
# STRICTER
probe setph-ftz-before-bool         ok  'setp.eq.ftz.and.f16 %p, %fh, %fh, %p2;'
# STRICTER: .pred is no modifier of setp
probe setph-pred-mod                ok  'setp.eq.pred.f16 %p, %fh, %fh;'
# STRICTER
probe setph-pred-last               ok  'setp.eq.f16.pred %p, %fh, %fh;'
probe setph-two-bool                err 'setp.eq.and.or.f16 %p, %fh, %fh, %p2;'
probe setph-bool-no-c               err 'setp.eq.and.f16 %p, %fh, %fh;'
probe setph-c-no-bool               err 'setp.eq.f16 %p, %fh, %fh, %p2;'

## setp, half precision: sources

probe setph-b16-f16                 ok  'setp.eq.f16 %p, %fh, %bh;'
probeh setph-comp-f16               ok  'setp.eq.f16 %p, %vfh.x, %vfh.y;'
probe setph-comp-b16                ok  'setp.eq.f16 %p, %vh.x, %vh.y;'
probe setph-comp-b32                ok  'setp.eq.f16x2 %p|%p2, %vb.x, %vb.y;'
# STRICTER: the operands of .f16x2 "have type .b32"
probe setph-f16x2-reg               ok  'setp.eq.f16x2 %p|%p2, %hx, %hx;'
# STRICTER
probeh setph-f16x2-comp             ok  'setp.eq.f16x2 %p|%p2, %vhx.x, %vhx.y;'
probe setph-bf16x2-f16x2-reg        err 'setp.eq.bf16x2 %p|%p2, %hx, %hx;'
probe setph-f16-b32                 err 'setp.eq.f16 %p, %br, %fh;'
probe setph-f16-f32                 err 'setp.eq.f16 %p, %f, %fh;'
probe setph-f16-b64                 err 'setp.eq.f16 %p, %bd, %fh;'
probe setph-f16x2-b64               err 'setp.eq.f16x2 %p|%p2, %bd, %br;'
probe setph-bf16-u16                err 'setp.eq.bf16 %p, %h, %bh;'
probe setph-sreg                    err 'setp.eq.f16 %p, %tid.x, %fh;'
probe setph-const-hex               err 'setp.eq.f16 %p, %bh, 0x3c00;'
probe setph-const-single            err 'setp.eq.f16 %p, %fh, 0f3f800000;'
probe setph-const-f16x2             err 'setp.eq.f16x2 %p|%p2, %br, 0;'
probe setph-var-offset              err 'setp.eq.f16 %p, g+4, %fh;'
# STRICTER: a function name is an operand of call and of mov (6.4.4)
probe setph-func                    ok  'setp.eq.f16 %p, inc, %fh;'
# STRICTER
probe setph-kernel                  ok  'setp.eq.f16x2 %p|%p2, %br, k;'

## setp, half precision: the third source

probe setph-c-const                 ok  'setp.eq.and.f16 %p, %fh, %fh, 1;'
probe setph-c-const-f16x2           ok  'setp.lt.and.f16x2 %p|%p2, %br, %br, 1;'
# DEVICE: true by the spec, false on the device (D4, as for setp)
probe setph-c-const-high            ok  'setp.eq.and.f16 %p, %fh, %fh, 0x100000000;'
# ptxas takes no constant third source with the .bf16 types; the decoder follows it
probe setph-c-const-bf16            err 'setp.lt.and.bf16 %p, %bh, %bh, 1;'
probe setph-c-const-bf16x2          err 'setp.lt.and.bf16x2 %p|%p2, %br, %br, 0;'
probe setph-c-not-bf16x2            ok  'setp.lt.and.bf16x2 %p|%p2, %br, %br, !%p2;'
probe setph-c-dest                  ok  'setp.eq.and.f16x2 %p|%p2, %br, %br, %p;'
probe setph-c-var-offset            err 'setp.eq.and.f16 %p, %fh, %fh, g+4;'
probe setph-c-u32                   err 'setp.eq.and.f16 %p, %fh, %fh, %r;'

## call: forms

probe call-reg                     ok  'call (%r), inc, (%r, %r2);'
# without a guard .uni promises nothing
probe call-uni                     ok  'call.uni (%r), inc, (%r, %r2);'
probe call-guarded                 ok  '@%p call (%r), inc, (%r, %r2);'
# PART
probe call-guarded-uni             ok  '@%p call.uni (%r), inc, (%r, %r2);'
# COARSE: a call that is not defined is not held against the signature of its function;
# the rules around calls look at the calls that are decoded
probe call-guarded-uni-return-type err '@%p call.uni (%f), inc, (%r, %r2);'
# COARSE
probe call-guarded-uni-arguments   err '@%p call.uni (%r), inc, (%r);'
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
# STRICTER: ptxas takes the modifiers in any order; the syntax has .rnd, .ftz, .sat, the type
probe fma-order                    ok  'fma.f32.ftz.rn %f, %f, %f, %f;'
probe fma-ftz-twice                err 'fma.rn.ftz.ftz.f32 %f, %f, %f, %f;'
# STRICTER
probe fma-sat-twice                ok  'fma.rn.sat.sat.f32 %f, %f, %f, %f;'
probe fma-ftz-f64                  err 'fma.rn.ftz.f64 %fd, %fd, %fd, %fd;'
probe fma-sat-f64                  err 'fma.rn.sat.f64 %fd, %fd, %fd, %fd;'
probe fma-f32x2                    ok  'fma.rn.f32x2 %bd, %bd, %bd, %bd;'
# half precision: defined by 9.7.4.4 (FmaHalf.lean)
probe fma-f16                      ok  'fma.rn.f16 %fh, %fh, %fh, %fh;'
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
probe fma-component-destination    ok  'fma.rn.f32 %vb.x, %f, %f, %f;'
probe fma-component-destination-second ok 'fma.rz.ftz.f32 %vb.y, %f, %f, %f;'
probe fma-v4-component-destination ok  'fma.rp.f32 %vf.w, %vf.z, %f, %vf.x;'
probe fma-f64-component-destination ok 'fma.rm.f64 %vd.y, %fd, %fd, %fd;'
# DEVICE: under a guard that does not hold the device writes the first component into the
# second (D1)
probe fma-component-destination-guard ok '@%p fma.rn.f32 %vb.y, %f, %f, %f;'
# DEVICE: refused with the others (D1)
probe fma-component-destination-guard-first ok '@!%p fma.rn.f32 %vb.x, %f, %f, %f;'
# DEVICE: (D1)
probe fma-f64-component-guard      ok  '@%p fma.rz.f64 %vd.y, %fd, %fd, %fd;'
# DEVICE: `.sat` does not clamp a result written to a component (D2)
probe fma-sat-component            ok  'fma.rn.sat.f32 %vb.y, %f, %f, %f;'
# DEVICE: (D2)
probe fma-sat-component-ftz        ok  'fma.rm.ftz.sat.f32 %vb.x, %f, %f, %f;'
probe fma-sat-component-source     ok  'fma.rn.sat.f32 %f, %vb.x, %vb.y, %f;'

## fma: the order of the modifiers, and operands ptxas takes beyond the spec

# STRICTER: .sat after the type
probe fma-sat-after-type           ok  'fma.rn.f32.sat %f, %f, %f, %f;'
# STRICTER: the rounding modifier after the type
probe fma-f64-rounding-after-type  ok  'fma.f64.rz %fd, %fd, %fd, %fd;'
# STRICTER: the rounding modifier after .ftz
probe fma-ftz-before-rounding      ok  'fma.ftz.rn.f32 %f, %f, %f, %f;'
# STRICTER: the rounding modifier after .sat
probe fma-sat-before-rounding      ok  'fma.sat.rz.f32 %f, %f, %f, %f;'
# STRICTER: .ftz after .sat
probe fma-sat-before-ftz           ok  'fma.rn.sat.ftz.f32 %f, %f, %f, %f;'
# STRICTER: the order of the syntax reversed
probe fma-reversed                 ok  'fma.f32.sat.ftz.rm %f, %f, %f, %f;'
probe fma-f64-ftz-after-type       err 'fma.rn.f64.ftz %fd, %fd, %fd, %fd;'
probe fma-no-rounding-f64          err 'fma.f64 %fd, %fd, %fd, %fd;'
probe fma-cc                       err 'fma.rn.cc.f32 %f, %f, %f, %f;'
probe fma-satfinite                err 'fma.rn.satfinite.f32 %f, %f, %f, %f;'
probe fma-f64-decimal-constant     ok  'fma.rm.f64 %fd, 1.5, %fd, 0d3ff0000000000000;'
probe fma-predicate                err 'fma.rn.f32 %f, %f, %f, %p;'
# STRICTER: the name of a device function or of the kernel as a source (6.4.4: a function
# name is an operand of call and mov)
probe fma-function                 ok  'fma.rn.f32 %f, %f, inc, %f;'
# STRICTER
probe fma-kernel                   ok  'fma.rz.f64 %fd, k, %fd, %fd;'
# STRICTER: `.pred` as a modifier, which the syntax of 9.7.3.6 does not have
probe fma-pred-modifier            ok  'fma.rn.pred.f32 %f, %f, %f, %f;'

## fma: the other families (half precision, packed, mixed precision)

# half precision has .rn only
probe fma-half-rz                  err 'fma.rz.f16 %fh, %fh, %fh, %fh;'
probe fma-half-ftz-sat             ok  'fma.rn.ftz.sat.f16 %fh, %bh, %fh, %fh;'
probe fma-half-relu                ok  'fma.rn.relu.f16 %fh, %fh, %fh, %fh;'
probe fma-half-relu-sat            err 'fma.rn.sat.relu.f16 %fh, %fh, %fh, %fh;'
# PART: .oob is refused (9.7.4.4: the spec gives no encoding of the OOB-NaN)
probe fma-half-oob                 ok  'fma.rn.oob.relu.f16 %fh, %fh, %fh, %fh;'
probe fma-half-u16-register        err 'fma.rn.f16 %fh, %h, %fh, %fh;'
probe fma-half-constant            err 'fma.rn.f16 %fh, %fh, 1.0, %fh;'
probe fma-f16x2                    ok  'fma.rn.f16x2 %br, %br, %br, %br;'
probe fma-f16x2-f32-register       err 'fma.rn.f16x2 %br, %f, %br, %br;'
# components of a vector register, as sources and as destination
probe fma-half-component-source    ok  'fma.rn.f16 %fh, %vh.x, %vh.y, %fh;'
probe fma-half-component-destination ok 'fma.rn.f16 %vh.x, %fh, %fh, %fh;'
probe fma-f16x2-component          ok  'fma.rn.f16x2 %vb.x, %br, %vb.y, %br;'
probe fma-f16x2-vector             err 'fma.rn.f16x2 %br, %vb, %br, %br;'
probe fma-bf16-ftz                 err 'fma.rn.ftz.bf16 %bh, %bh, %bh, %bh;'
probe fma-bf16-sat                 err 'fma.rn.sat.bf16 %bh, %bh, %bh, %bh;'
probe fma-bf16-relu                ok  'fma.rn.relu.bf16 %bh, %bh, %bh, %bh;'
probe fma-bf16-f16-register        err 'fma.rn.bf16 %bh, %fh, %bh, %bh;'
# STRICTER: the spec has .rn only
probe fma-bf16-rz                  ok  'fma.rz.bf16 %bh, %bh, %bh, %bh;'
probe fma-f32x2-ftz                ok  'fma.rz.ftz.f32x2 %bd, %bd, %bd, %bd;'
probe fma-f32x2-sat                err 'fma.rn.sat.f32x2 %bd, %bd, %bd, %bd;'
probe fma-f32x2-f64-register       err 'fma.rn.f32x2 %bd, %fd, %bd, %bd;'
probe fma-f32x2-constant           err 'fma.rn.f32x2 %bd, %bd, 1.0, %bd;'
probe fma-f32x2-component-source   ok  'fma.rn.f32x2 %bd, %vd.x, %vd.y, %bd;'
probe fma-f32x2-component-destination ok 'fma.rn.f32x2 %vd.x, %bd, %bd, %bd;'
probe fma-f32x2-rm                 ok  'fma.rm.f32x2 %bd, %bd, %bd, %bd;'
probe fma-f32x2-rp-ftz             ok  'fma.rp.ftz.f32x2 %bd, %bd, %bd, %bd;'
probe fma-f32x2-guard              ok  '@%p fma.rn.f32x2 %bd, %bd, %bd, %bd;'
# DEVICE: (D1)
probe fma-f32x2-component-guard    ok  '@!%p fma.rz.f32x2 %vd.y, %bd, %bd, %vd.x;'
probe fma-f32x2-no-rounding        err 'fma.ftz.f32x2 %bd, %bd, %bd, %bd;'
probe fma-f32x2-rounding-twice     err 'fma.rn.rz.f32x2 %bd, %bd, %bd, %bd;'
probe fma-f32x2-ftz-twice          err 'fma.rn.ftz.ftz.f32x2 %bd, %bd, %bd, %bd;'
probe fma-f32x2-relu               err 'fma.rn.relu.f32x2 %bd, %bd, %bd, %bd;'
probe fma-f32x2-u64-register       err 'fma.rn.f32x2 %bd, %bd, %d, %bd;'
probe fma-f32x2-f32-destination    err 'fma.rn.f32x2 %f, %bd, %bd, %bd;'
probe fma-f32x2-bucket             err 'fma.rn.f32x2 _, %bd, %bd, %bd;'
probe fma-f32x2-three-operands     err 'fma.rn.f32x2 %bd, %bd, %bd;'
probe fma-f32x2-vector             err 'fma.rn.f32x2 %bd, %vd, %bd, %bd;'
# STRICTER
probe fma-f32x2-modifier-order     ok  'fma.f32x2.rn %bd, %bd, %bd, %bd;'
# STRICTER
probe fma-f32x2-ftz-before-rounding ok 'fma.ftz.rm.f32x2 %bd, %bd, %bd, %bd;'
# STRICTER
probe fma-f32x2-reversed           ok  'fma.f32x2.ftz.rp %bd, %bd, %bd, %bd;'
# STRICTER
probe fma-f32x2-function           ok  'fma.rn.f32x2 %bd, %bd, %bd, inc;'
# STRICTER
probe fma-f32x2-pred-modifier      ok  'fma.rn.f32x2.pred %bd, %bd, %bd, %bd;'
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
# PART
probe fma-mixed-component-source   ok  'fma.rn.f32.f16 %f, %vh.x, %fh, %vb.y;'
# PART
probe fma-mixed-component-destination ok 'fma.rn.f32.f16 %vb.x, %fh, %fh, %f;'
probe fma-mixed-component-narrow   err 'fma.rn.f32.f16 %f, %vb.x, %fh, %f;'
probe fma-mixed-f64                err 'fma.rn.f64.f16 %fd, %fh, %fh, %fd;'
# PART: in the spec (9.7.5.3); the ptxas of CUDA 13.2 does not know it
probe fma-mixed-packed             err 'fma.rn.f32x2.f16x2.f32x2.f32x2 %bd, %br, %bd, %bd;'

## fma on packed mixed precision (9.7.5.3) and on the alternate formats (9.7.6.4): from
## PTX 9.4, which this ptxas does not know
# PART: in the spec from PTX 9.4; the ptxas of CUDA 13.2 does not know it
probe fma-mixed-packed-bf16              err 'fma.rz.f32x2.bf16x2.f32x2.f32x2 %bd, %br, %bd, %bd;'
# PART
probe fma-mixed-packed-component         err 'fma.rn.f32x2.f16x2.f32x2.f32x2 %vd.x, %vb.x, %bd, %vd.y;'
# the first source holds two 16-bit numbers
probe fma-mixed-packed-wide-component    err 'fma.rn.f32x2.f16x2.f32x2.f32x2 %bd, %vd.x, %bd, %bd;'
probe fma-mixed-packed-registers         err 'fma.rn.f32x2.f16x2.f32x2.f32x2 %bd, %bd, %bd, %bd;'
probe fma-mixed-packed-narrow            err 'fma.rn.f32x2.f16x2.f32x2.f32x2 %br, %br, %bd, %bd;'
# PART
probe fma-alt                            err 'fma.rn.e5m2x4.e4m3x4.e4m3x4 %br, %br, %br, %br;'
# PART
probe fma-alt-unrounded                  err 'fma.e4m3x4.ue8m0x4.e2m1p4x4 %br, %br, %br, %br;'
# PART
probe fma-alt-satfinite                  err 'fma.rn.satfinite.e5m2x4.e2m1x4.e4m3x4 %br, %bh, %br, %br;'
# PART
probe fma-alt-component                  err 'fma.rn.e5m2x4.e4m3x4.e4m3x4 %vb.x, %br, %vb.y, %br;'
probe fma-alt-e2m1x4-wide                err 'fma.rn.e5m2x4.e2m1x4.e4m3x4 %br, %br, %br, %br;'
probe fma-alt-rz                         err 'fma.rz.e5m2x4.e4m3x4.e4m3x4 %br, %br, %br, %br;'
probe fma-alt-result-type                err 'fma.rn.e3m2x4.e4m3x4.e4m3x4 %br, %br, %br, %br;'
probe fma-alt-u32-register               err 'fma.rn.e5m2x4.e4m3x4.e4m3x4 %r, %r, %r, %r;'
probe fma-alt-wide-component             err 'fma.rn.e5m2x4.e4m3x4.e4m3x4 %br, %vd.x, %br, %br;'
probe fma-alt-relu                       err 'fma.rn.relu.e5m2x4.e4m3x4.e4m3x4 %br, %br, %br, %br;'

## fma, half precision (9.7.4.4); examples in Tests/Instructions/FmaHalf.lean

# the forms of the section, and its examples
probeh fmah-f16                                     ok  'fma.rn.f16 %fh, %fh, %fh, %fh;'
probeh fmah-ftz                                     ok  'fma.rn.ftz.f16 %fh, %fh, %fh, %fh;'
probeh fmah-sat                                     ok  'fma.rn.sat.f16 %fh, %fh, %fh, %fh;'
probeh fmah-ftz-sat                                 ok  'fma.rn.ftz.sat.f16 %fh, %fh, %fh, %fh;'
probeh fmah-relu                                    ok  'fma.rn.relu.f16 %fh, %fh, %fh, %fh;'
probeh fmah-ftz-relu                                ok  'fma.rn.ftz.relu.f16 %fh, %fh, %fh, %fh;'
probeh fmah-f16x2                                   ok  'fma.rn.f16x2 %br, %br, %br, %br;'
probeh fmah-ftz-sat-f16x2                           ok  'fma.rn.ftz.sat.f16x2 %br, %br, %br, %br;'
probeh fmah-ftz-relu-f16x2                          ok  'fma.rn.ftz.relu.f16x2 %br, %br, %br, %br;'
probeh fmah-bf16                                    ok  'fma.rn.bf16 %bh, %bh, %bh, %bh;'
probeh fmah-relu-bf16                               ok  'fma.rn.relu.bf16 %bh, %bh, %bh, %bh;'
probeh fmah-bf16x2                                  ok  'fma.rn.bf16x2 %br, %br, %br, %br;'
probeh fmah-relu-bf16x2                             ok  'fma.rn.relu.bf16x2 %br, %br, %br, %br;'
# PART: `.oob` is refused: the spec gives no encoding of the OOB-NaN
probeh fmah-oob                                     ok  'fma.rn.oob.f16 %fh, %fh, %fh, %fh;'
# PART
probeh fmah-oob-relu-f16x2                          ok  'fma.rn.oob.relu.f16x2 %br, %br, %br, %br;'
# PART
probeh fmah-oob-bf16                                ok  'fma.rn.oob.bf16 %bh, %bh, %bh, %bh;'
# PART
probeh fmah-oob-relu-bf16x2                         ok  'fma.rn.oob.relu.bf16x2 %br, %br, %br, %br;'

# rounding and modifiers
# a rounding modifier is required
probeh fmah-no-rounding                             err 'fma.f16 %fh, %fh, %fh, %fh;'
probeh fmah-no-rounding-relu                        err 'fma.relu.f16 %fh, %fh, %fh, %fh;'
probeh fmah-no-rounding-bf16x2                      err 'fma.bf16x2 %br, %br, %br, %br;'
probeh fmah-no-rounding-oob                         err 'fma.oob.f16 %fh, %fh, %fh, %fh;'
# `.rn` is the only rounding mode
probeh fmah-rz                                      err 'fma.rz.f16x2 %br, %br, %br, %br;'
probeh fmah-rm-ftz                                  err 'fma.rm.ftz.f16 %fh, %fh, %fh, %fh;'
# STRICTER: the section has `.rnd = { .rn }`
probeh fmah-rm-bf16x2                               ok  'fma.rm.bf16x2 %br, %br, %br, %br;'
# STRICTER
probeh fmah-rp-relu-bf16                            ok  'fma.rp.relu.bf16 %bh, %bh, %bh, %bh;'
probeh fmah-rn-twice                                err 'fma.rn.rn.f16 %fh, %fh, %fh, %fh;'
probeh fmah-ftz-twice                               err 'fma.rn.ftz.ftz.f16 %fh, %fh, %fh, %fh;'
probeh fmah-oob-twice                               err 'fma.rn.oob.oob.f16 %fh, %fh, %fh, %fh;'
# STRICTER: the syntax has `.sat` once
probeh fmah-sat-twice                               ok  'fma.rn.sat.sat.f16 %fh, %fh, %fh, %fh;'
# STRICTER: the syntax has `.relu` once
probeh fmah-relu-twice                              ok  'fma.rn.relu.relu.f16 %fh, %fh, %fh, %fh;'
probeh fmah-sat-relu                                err 'fma.rn.sat.relu.f16 %fh, %fh, %fh, %fh;'
probeh fmah-relu-sat                                err 'fma.rn.relu.sat.f16 %fh, %fh, %fh, %fh;'
probeh fmah-ftz-sat-relu                            err 'fma.rn.ftz.sat.relu.f16x2 %br, %br, %br, %br;'
probeh fmah-ftz-bf16                                err 'fma.rn.ftz.bf16 %bh, %bh, %bh, %bh;'
probeh fmah-sat-bf16x2                              err 'fma.rn.sat.bf16x2 %br, %br, %br, %br;'
probeh fmah-ftz-relu-bf16                           err 'fma.rn.ftz.relu.bf16 %bh, %bh, %bh, %bh;'
probeh fmah-oob-ftz                                 err 'fma.rn.oob.ftz.f16 %fh, %fh, %fh, %fh;'
probeh fmah-ftz-oob                                 err 'fma.rn.ftz.oob.f16 %fh, %fh, %fh, %fh;'
probeh fmah-oob-ftz-relu                            err 'fma.rn.oob.ftz.relu.f16 %fh, %fh, %fh, %fh;'
# STRICTER: the syntax has `.oob` with `{.relu}` only
probeh fmah-oob-sat                                 ok  'fma.rn.oob.sat.f16 %fh, %fh, %fh, %fh;'
probeh fmah-cc                                      err 'fma.rn.cc.f16 %fh, %fh, %fh, %fh;'
probeh fmah-satfinite                               err 'fma.rn.satfinite.f16 %fh, %fh, %fh, %fh;'
# STRICTER: `.pred` as a modifier, which the syntax does not have
probeh fmah-pred-modifier                           ok  'fma.rn.pred.f16 %fh, %fh, %fh, %fh;'

# the order of the modifiers: `.rnd`, `.ftz`, then `.sat` or `.relu`, the type; `.rnd`, `.oob`, `.relu`, the type
# STRICTER: the order of the syntax is followed
probeh fmah-relu-before-ftz                         ok  'fma.rn.relu.ftz.f16 %fh, %fh, %fh, %fh;'
# STRICTER
probeh fmah-sat-before-ftz                          ok  'fma.rn.sat.ftz.f16x2 %br, %br, %br, %br;'
# STRICTER
probeh fmah-ftz-after-type                          ok  'fma.rn.relu.f16.ftz %fh, %fh, %fh, %fh;'
# STRICTER
probeh fmah-ftz-before-rounding                     ok  'fma.ftz.rn.f16 %fh, %fh, %fh, %fh;'
# STRICTER
probeh fmah-rounding-after-type                     ok  'fma.bf16.rn %bh, %bh, %bh, %bh;'
# STRICTER
probeh fmah-relu-before-oob                         ok  'fma.rn.relu.oob.f16 %fh, %fh, %fh, %fh;'
# STRICTER
probeh fmah-oob-before-rounding                     ok  'fma.oob.rn.bf16 %bh, %bh, %bh, %bh;'

# operands
probeh fmah-bits-registers                          ok  'fma.rn.f16 %bh, %fh, %bh, %fh;'
# the operands of `.oob` are checked before it is refused
probeh fmah-oob-u16                                 err 'fma.rn.oob.f16 %fh, %h, %fh, %fh;'
# no constant of any kind is an operand of the four types
probeh fmah-constant                                err 'fma.rn.f16 %fh, %fh, %fh, 1.0;'
probeh fmah-constant-single                         err 'fma.rn.f16 %fh, 0f3f800000, %fh, %fh;'
probeh fmah-constant-double                         err 'fma.rn.f16 %fh, %fh, 0d3ff0000000000000, %fh;'
probeh fmah-constant-hex                            err 'fma.rn.f16 %fh, %fh, %fh, 0x3c00;'
probeh fmah-constant-integer                        err 'fma.rn.f16 %fh, %fh, %fh, 1;'
probeh fmah-constant-f16x2                          err 'fma.rn.f16x2 %br, %br, %br, 0x3c003c00;'
probeh fmah-constant-bf16                           err 'fma.rn.relu.bf16 %bh, %bh, 0x3f80, %bh;'
probeh fmah-constant-bf16x2                         err 'fma.rn.bf16x2 %br, 1.0, %br, %br;'
probeh fmah-special-register                        err 'fma.rn.f16 %fh, %fh, %fh, %laneid;'
probeh fmah-bucket                                  err 'fma.rn.f16 _, %fh, %fh, %fh;'
probeh fmah-predicate                               err 'fma.rn.f16 %fh, %fh, %fh, %p;'
probeh fmah-vector                                  err 'fma.rn.f16 %fh, %vh, %fh, %fh;'
probeh fmah-three-operands                          err 'fma.rn.f16 %fh, %fh, %fh;'
probeh fmah-five-operands                           err 'fma.rn.f16 %fh, %fh, %fh, %fh, %fh;'
# STRICTER: the name of a device function or of the kernel as a source; the spec has a function name as an operand of `call` and `mov` only (6.4.4)
probeh fmah-function                                ok  'fma.rn.f16 %fh, %fh, %fh, inc;'
# STRICTER
probeh fmah-kernel                                  ok  'fma.rn.relu.f16 %fh, k, %fh, %fh;'

# components of vector registers, and guards
probeh fmah-component-source                        ok  'fma.rn.f16 %fh, %vfh.x, %vh.y, %fh;'
probeh fmah-component-source-f16x2                  ok  'fma.rn.ftz.relu.f16x2 %br, %br, %vb.x, %vb.y;'
# `.relu` clamps a result written to a component (`scripts/probes/fma-half.py`)
probeh fmah-component-destination                   ok  'fma.rn.ftz.relu.f16 %vh.x, %fh, %fh, %fh;'
probeh fmah-component-destination-f16x2             ok  'fma.rn.relu.f16x2 %vb.y, %br, %br, %br;'
probeh fmah-component-destination-bf16              ok  'fma.rn.relu.bf16 %vh.y, %bh, %bh, %bh;'
probeh fmah-guarded                                 ok  '@%p fma.rn.relu.bf16x2 %br, %br, %br, %br;'
# DEVICE: under a guard that does not hold the device writes the first component into the second (D1)
probeh fmah-component-destination-guard             ok  '@%p fma.rn.f16 %vh.y, %fh, %fh, %fh;'
# DEVICE: refused with the others (D1)
probeh fmah-component-destination-guard-first       ok  '@!%p fma.rn.relu.f16x2 %vb.x, %br, %br, %br;'
# DEVICE: (D1)
probeh fmah-component-guard-bf16                    ok  '@%p fma.rn.bf16 %vh.x, %bh, %bh, %bh;'
# DEVICE: `.sat` does not clamp a result written to a component (D2)
probeh fmah-sat-component                           ok  'fma.rn.sat.f16 %vh.y, %fh, %fh, %fh;'
# DEVICE: (D2)
probeh fmah-sat-component-f16x2                     ok  'fma.rn.ftz.sat.f16x2 %vb.x, %br, %br, %br;'
probeh fmah-sat-component-source                    ok  'fma.rn.sat.f16 %fh, %vh.x, %vh.y, %fh;'

# The declared type of each operand against the instruction type, for a register and for a
# component of a `.v2` register of each element type, in each position (`d`, `a`, `b`, `c`).
# The section allows `.f16` and `.b16` for `.f16`, `.b32` for `.f16x2`, `.b16` for `.bf16`,
# `.b32` for `.bf16x2`; there is no `.bf16` or `.bf16x2` register type.
probeh fmah-m-f16-f16-d                             ok  'fma.rn.f16 %fh, %fh, %fh, %fh;'
probeh fmah-m-f16-f16-a                             ok  'fma.rn.f16 %fh, %fh, %fh, %fh;'
probeh fmah-m-f16-f16-b                             ok  'fma.rn.f16 %fh, %fh, %fh, %fh;'
probeh fmah-m-f16-f16-c                             ok  'fma.rn.f16 %fh, %fh, %fh, %fh;'
probeh fmah-m-f16-b16-d                             ok  'fma.rn.f16 %bh, %fh, %fh, %fh;'
probeh fmah-m-f16-b16-a                             ok  'fma.rn.f16 %fh, %bh, %fh, %fh;'
probeh fmah-m-f16-b16-b                             ok  'fma.rn.f16 %fh, %fh, %bh, %fh;'
probeh fmah-m-f16-b16-c                             ok  'fma.rn.f16 %fh, %fh, %fh, %bh;'
probeh fmah-m-f16-u16-d                             err 'fma.rn.f16 %h, %fh, %fh, %fh;'
probeh fmah-m-f16-u16-a                             err 'fma.rn.f16 %fh, %h, %fh, %fh;'
probeh fmah-m-f16-u16-b                             err 'fma.rn.f16 %fh, %fh, %h, %fh;'
probeh fmah-m-f16-u16-c                             err 'fma.rn.f16 %fh, %fh, %fh, %h;'
probeh fmah-m-f16-s16-d                             err 'fma.rn.f16 %sh, %fh, %fh, %fh;'
probeh fmah-m-f16-s16-a                             err 'fma.rn.f16 %fh, %sh, %fh, %fh;'
probeh fmah-m-f16-s16-b                             err 'fma.rn.f16 %fh, %fh, %sh, %fh;'
probeh fmah-m-f16-s16-c                             err 'fma.rn.f16 %fh, %fh, %fh, %sh;'
probeh fmah-m-f16-b32-d                             err 'fma.rn.f16 %br, %fh, %fh, %fh;'
probeh fmah-m-f16-b32-a                             err 'fma.rn.f16 %fh, %br, %fh, %fh;'
probeh fmah-m-f16-b32-b                             err 'fma.rn.f16 %fh, %fh, %br, %fh;'
probeh fmah-m-f16-b32-c                             err 'fma.rn.f16 %fh, %fh, %fh, %br;'
probeh fmah-m-f16-u32-d                             err 'fma.rn.f16 %r, %fh, %fh, %fh;'
probeh fmah-m-f16-u32-a                             err 'fma.rn.f16 %fh, %r, %fh, %fh;'
probeh fmah-m-f16-u32-b                             err 'fma.rn.f16 %fh, %fh, %r, %fh;'
probeh fmah-m-f16-u32-c                             err 'fma.rn.f16 %fh, %fh, %fh, %r;'
probeh fmah-m-f16-f32-d                             err 'fma.rn.f16 %f, %fh, %fh, %fh;'
probeh fmah-m-f16-f32-a                             err 'fma.rn.f16 %fh, %f, %fh, %fh;'
probeh fmah-m-f16-f32-b                             err 'fma.rn.f16 %fh, %fh, %f, %fh;'
probeh fmah-m-f16-f32-c                             err 'fma.rn.f16 %fh, %fh, %fh, %f;'
probeh fmah-m-f16-f16x2-d                           err 'fma.rn.f16 %hx, %fh, %fh, %fh;'
probeh fmah-m-f16-f16x2-a                           err 'fma.rn.f16 %fh, %hx, %fh, %fh;'
probeh fmah-m-f16-f16x2-b                           err 'fma.rn.f16 %fh, %fh, %hx, %fh;'
probeh fmah-m-f16-f16x2-c                           err 'fma.rn.f16 %fh, %fh, %fh, %hx;'
probeh fmah-m-f16-b64-d                             err 'fma.rn.f16 %bd, %fh, %fh, %fh;'
probeh fmah-m-f16-b64-a                             err 'fma.rn.f16 %fh, %bd, %fh, %fh;'
probeh fmah-m-f16-b64-b                             err 'fma.rn.f16 %fh, %fh, %bd, %fh;'
probeh fmah-m-f16-b64-c                             err 'fma.rn.f16 %fh, %fh, %fh, %bd;'
probeh fmah-m-f16-vf16-d                            ok  'fma.rn.f16 %vfh.y, %fh, %fh, %fh;'
probeh fmah-m-f16-vf16-a                            ok  'fma.rn.f16 %fh, %vfh.y, %fh, %fh;'
probeh fmah-m-f16-vf16-b                            ok  'fma.rn.f16 %fh, %fh, %vfh.y, %fh;'
probeh fmah-m-f16-vf16-c                            ok  'fma.rn.f16 %fh, %fh, %fh, %vfh.y;'
probeh fmah-m-f16-vb16-d                            ok  'fma.rn.f16 %vh.y, %fh, %fh, %fh;'
probeh fmah-m-f16-vb16-a                            ok  'fma.rn.f16 %fh, %vh.y, %fh, %fh;'
probeh fmah-m-f16-vb16-b                            ok  'fma.rn.f16 %fh, %fh, %vh.y, %fh;'
probeh fmah-m-f16-vb16-c                            ok  'fma.rn.f16 %fh, %fh, %fh, %vh.y;'
probeh fmah-m-f16-vb32-d                            err 'fma.rn.f16 %vb.y, %fh, %fh, %fh;'
probeh fmah-m-f16-vb32-a                            err 'fma.rn.f16 %fh, %vb.y, %fh, %fh;'
probeh fmah-m-f16-vb32-b                            err 'fma.rn.f16 %fh, %fh, %vb.y, %fh;'
probeh fmah-m-f16-vb32-c                            err 'fma.rn.f16 %fh, %fh, %fh, %vb.y;'
probeh fmah-m-f16-vf16x2-d                          err 'fma.rn.f16 %vhx.y, %fh, %fh, %fh;'
probeh fmah-m-f16-vf16x2-a                          err 'fma.rn.f16 %fh, %vhx.y, %fh, %fh;'
probeh fmah-m-f16-vf16x2-b                          err 'fma.rn.f16 %fh, %fh, %vhx.y, %fh;'
probeh fmah-m-f16-vf16x2-c                          err 'fma.rn.f16 %fh, %fh, %fh, %vhx.y;'
probeh fmah-m-f16-vb64-d                            err 'fma.rn.f16 %vd.y, %fh, %fh, %fh;'
probeh fmah-m-f16-vb64-a                            err 'fma.rn.f16 %fh, %vd.y, %fh, %fh;'
probeh fmah-m-f16-vb64-b                            err 'fma.rn.f16 %fh, %fh, %vd.y, %fh;'
probeh fmah-m-f16-vb64-c                            err 'fma.rn.f16 %fh, %fh, %fh, %vd.y;'
probeh fmah-m-f16-vu32-d                            err 'fma.rn.f16 %w.y, %fh, %fh, %fh;'
probeh fmah-m-f16-vu32-a                            err 'fma.rn.f16 %fh, %w.y, %fh, %fh;'
probeh fmah-m-f16-vu32-b                            err 'fma.rn.f16 %fh, %fh, %w.y, %fh;'
probeh fmah-m-f16-vu32-c                            err 'fma.rn.f16 %fh, %fh, %fh, %w.y;'
probeh fmah-m-f16x2-f16-d                           err 'fma.rn.f16x2 %fh, %br, %br, %br;'
probeh fmah-m-f16x2-f16-a                           err 'fma.rn.f16x2 %br, %fh, %br, %br;'
probeh fmah-m-f16x2-f16-b                           err 'fma.rn.f16x2 %br, %br, %fh, %br;'
probeh fmah-m-f16x2-f16-c                           err 'fma.rn.f16x2 %br, %br, %br, %fh;'
probeh fmah-m-f16x2-b16-d                           err 'fma.rn.f16x2 %bh, %br, %br, %br;'
probeh fmah-m-f16x2-b16-a                           err 'fma.rn.f16x2 %br, %bh, %br, %br;'
probeh fmah-m-f16x2-b16-b                           err 'fma.rn.f16x2 %br, %br, %bh, %br;'
probeh fmah-m-f16x2-b16-c                           err 'fma.rn.f16x2 %br, %br, %br, %bh;'
probeh fmah-m-f16x2-u16-d                           err 'fma.rn.f16x2 %h, %br, %br, %br;'
probeh fmah-m-f16x2-u16-a                           err 'fma.rn.f16x2 %br, %h, %br, %br;'
probeh fmah-m-f16x2-u16-b                           err 'fma.rn.f16x2 %br, %br, %h, %br;'
probeh fmah-m-f16x2-u16-c                           err 'fma.rn.f16x2 %br, %br, %br, %h;'
probeh fmah-m-f16x2-s16-d                           err 'fma.rn.f16x2 %sh, %br, %br, %br;'
probeh fmah-m-f16x2-s16-a                           err 'fma.rn.f16x2 %br, %sh, %br, %br;'
probeh fmah-m-f16x2-s16-b                           err 'fma.rn.f16x2 %br, %br, %sh, %br;'
probeh fmah-m-f16x2-s16-c                           err 'fma.rn.f16x2 %br, %br, %br, %sh;'
probeh fmah-m-f16x2-b32-d                           ok  'fma.rn.f16x2 %br, %br, %br, %br;'
probeh fmah-m-f16x2-b32-a                           ok  'fma.rn.f16x2 %br, %br, %br, %br;'
probeh fmah-m-f16x2-b32-b                           ok  'fma.rn.f16x2 %br, %br, %br, %br;'
probeh fmah-m-f16x2-b32-c                           ok  'fma.rn.f16x2 %br, %br, %br, %br;'
probeh fmah-m-f16x2-u32-d                           err 'fma.rn.f16x2 %r, %br, %br, %br;'
probeh fmah-m-f16x2-u32-a                           err 'fma.rn.f16x2 %br, %r, %br, %br;'
probeh fmah-m-f16x2-u32-b                           err 'fma.rn.f16x2 %br, %br, %r, %br;'
probeh fmah-m-f16x2-u32-c                           err 'fma.rn.f16x2 %br, %br, %br, %r;'
probeh fmah-m-f16x2-f32-d                           err 'fma.rn.f16x2 %f, %br, %br, %br;'
probeh fmah-m-f16x2-f32-a                           err 'fma.rn.f16x2 %br, %f, %br, %br;'
probeh fmah-m-f16x2-f32-b                           err 'fma.rn.f16x2 %br, %br, %f, %br;'
probeh fmah-m-f16x2-f32-c                           err 'fma.rn.f16x2 %br, %br, %br, %f;'
# STRICTER: not a type the section names for the operands
probeh fmah-m-f16x2-f16x2-d                         ok  'fma.rn.f16x2 %hx, %br, %br, %br;'
# STRICTER: not a type the section names for the operands
probeh fmah-m-f16x2-f16x2-a                         ok  'fma.rn.f16x2 %br, %hx, %br, %br;'
# STRICTER: not a type the section names for the operands
probeh fmah-m-f16x2-f16x2-b                         ok  'fma.rn.f16x2 %br, %br, %hx, %br;'
# STRICTER: not a type the section names for the operands
probeh fmah-m-f16x2-f16x2-c                         ok  'fma.rn.f16x2 %br, %br, %br, %hx;'
probeh fmah-m-f16x2-b64-d                           err 'fma.rn.f16x2 %bd, %br, %br, %br;'
probeh fmah-m-f16x2-b64-a                           err 'fma.rn.f16x2 %br, %bd, %br, %br;'
probeh fmah-m-f16x2-b64-b                           err 'fma.rn.f16x2 %br, %br, %bd, %br;'
probeh fmah-m-f16x2-b64-c                           err 'fma.rn.f16x2 %br, %br, %br, %bd;'
probeh fmah-m-f16x2-vf16-d                          err 'fma.rn.f16x2 %vfh.y, %br, %br, %br;'
probeh fmah-m-f16x2-vf16-a                          err 'fma.rn.f16x2 %br, %vfh.y, %br, %br;'
probeh fmah-m-f16x2-vf16-b                          err 'fma.rn.f16x2 %br, %br, %vfh.y, %br;'
probeh fmah-m-f16x2-vf16-c                          err 'fma.rn.f16x2 %br, %br, %br, %vfh.y;'
probeh fmah-m-f16x2-vb16-d                          err 'fma.rn.f16x2 %vh.y, %br, %br, %br;'
probeh fmah-m-f16x2-vb16-a                          err 'fma.rn.f16x2 %br, %vh.y, %br, %br;'
probeh fmah-m-f16x2-vb16-b                          err 'fma.rn.f16x2 %br, %br, %vh.y, %br;'
probeh fmah-m-f16x2-vb16-c                          err 'fma.rn.f16x2 %br, %br, %br, %vh.y;'
probeh fmah-m-f16x2-vb32-d                          ok  'fma.rn.f16x2 %vb.y, %br, %br, %br;'
probeh fmah-m-f16x2-vb32-a                          ok  'fma.rn.f16x2 %br, %vb.y, %br, %br;'
probeh fmah-m-f16x2-vb32-b                          ok  'fma.rn.f16x2 %br, %br, %vb.y, %br;'
probeh fmah-m-f16x2-vb32-c                          ok  'fma.rn.f16x2 %br, %br, %br, %vb.y;'
# STRICTER: not a type the section names for the operands
probeh fmah-m-f16x2-vf16x2-d                        ok  'fma.rn.f16x2 %vhx.y, %br, %br, %br;'
# STRICTER: not a type the section names for the operands
probeh fmah-m-f16x2-vf16x2-a                        ok  'fma.rn.f16x2 %br, %vhx.y, %br, %br;'
# STRICTER: not a type the section names for the operands
probeh fmah-m-f16x2-vf16x2-b                        ok  'fma.rn.f16x2 %br, %br, %vhx.y, %br;'
# STRICTER: not a type the section names for the operands
probeh fmah-m-f16x2-vf16x2-c                        ok  'fma.rn.f16x2 %br, %br, %br, %vhx.y;'
probeh fmah-m-f16x2-vb64-d                          err 'fma.rn.f16x2 %vd.y, %br, %br, %br;'
probeh fmah-m-f16x2-vb64-a                          err 'fma.rn.f16x2 %br, %vd.y, %br, %br;'
probeh fmah-m-f16x2-vb64-b                          err 'fma.rn.f16x2 %br, %br, %vd.y, %br;'
probeh fmah-m-f16x2-vb64-c                          err 'fma.rn.f16x2 %br, %br, %br, %vd.y;'
probeh fmah-m-f16x2-vu32-d                          err 'fma.rn.f16x2 %w.y, %br, %br, %br;'
probeh fmah-m-f16x2-vu32-a                          err 'fma.rn.f16x2 %br, %w.y, %br, %br;'
probeh fmah-m-f16x2-vu32-b                          err 'fma.rn.f16x2 %br, %br, %w.y, %br;'
probeh fmah-m-f16x2-vu32-c                          err 'fma.rn.f16x2 %br, %br, %br, %w.y;'
probeh fmah-m-bf16-f16-d                            err 'fma.rn.bf16 %fh, %bh, %bh, %bh;'
probeh fmah-m-bf16-f16-a                            err 'fma.rn.bf16 %bh, %fh, %bh, %bh;'
probeh fmah-m-bf16-f16-b                            err 'fma.rn.bf16 %bh, %bh, %fh, %bh;'
probeh fmah-m-bf16-f16-c                            err 'fma.rn.bf16 %bh, %bh, %bh, %fh;'
probeh fmah-m-bf16-b16-d                            ok  'fma.rn.bf16 %bh, %bh, %bh, %bh;'
probeh fmah-m-bf16-b16-a                            ok  'fma.rn.bf16 %bh, %bh, %bh, %bh;'
probeh fmah-m-bf16-b16-b                            ok  'fma.rn.bf16 %bh, %bh, %bh, %bh;'
probeh fmah-m-bf16-b16-c                            ok  'fma.rn.bf16 %bh, %bh, %bh, %bh;'
probeh fmah-m-bf16-u16-d                            err 'fma.rn.bf16 %h, %bh, %bh, %bh;'
probeh fmah-m-bf16-u16-a                            err 'fma.rn.bf16 %bh, %h, %bh, %bh;'
probeh fmah-m-bf16-u16-b                            err 'fma.rn.bf16 %bh, %bh, %h, %bh;'
probeh fmah-m-bf16-u16-c                            err 'fma.rn.bf16 %bh, %bh, %bh, %h;'
probeh fmah-m-bf16-s16-d                            err 'fma.rn.bf16 %sh, %bh, %bh, %bh;'
probeh fmah-m-bf16-s16-a                            err 'fma.rn.bf16 %bh, %sh, %bh, %bh;'
probeh fmah-m-bf16-s16-b                            err 'fma.rn.bf16 %bh, %bh, %sh, %bh;'
probeh fmah-m-bf16-s16-c                            err 'fma.rn.bf16 %bh, %bh, %bh, %sh;'
probeh fmah-m-bf16-b32-d                            err 'fma.rn.bf16 %br, %bh, %bh, %bh;'
probeh fmah-m-bf16-b32-a                            err 'fma.rn.bf16 %bh, %br, %bh, %bh;'
probeh fmah-m-bf16-b32-b                            err 'fma.rn.bf16 %bh, %bh, %br, %bh;'
probeh fmah-m-bf16-b32-c                            err 'fma.rn.bf16 %bh, %bh, %bh, %br;'
probeh fmah-m-bf16-u32-d                            err 'fma.rn.bf16 %r, %bh, %bh, %bh;'
probeh fmah-m-bf16-u32-a                            err 'fma.rn.bf16 %bh, %r, %bh, %bh;'
probeh fmah-m-bf16-u32-b                            err 'fma.rn.bf16 %bh, %bh, %r, %bh;'
probeh fmah-m-bf16-u32-c                            err 'fma.rn.bf16 %bh, %bh, %bh, %r;'
probeh fmah-m-bf16-f32-d                            err 'fma.rn.bf16 %f, %bh, %bh, %bh;'
probeh fmah-m-bf16-f32-a                            err 'fma.rn.bf16 %bh, %f, %bh, %bh;'
probeh fmah-m-bf16-f32-b                            err 'fma.rn.bf16 %bh, %bh, %f, %bh;'
probeh fmah-m-bf16-f32-c                            err 'fma.rn.bf16 %bh, %bh, %bh, %f;'
probeh fmah-m-bf16-f16x2-d                          err 'fma.rn.bf16 %hx, %bh, %bh, %bh;'
probeh fmah-m-bf16-f16x2-a                          err 'fma.rn.bf16 %bh, %hx, %bh, %bh;'
probeh fmah-m-bf16-f16x2-b                          err 'fma.rn.bf16 %bh, %bh, %hx, %bh;'
probeh fmah-m-bf16-f16x2-c                          err 'fma.rn.bf16 %bh, %bh, %bh, %hx;'
probeh fmah-m-bf16-b64-d                            err 'fma.rn.bf16 %bd, %bh, %bh, %bh;'
probeh fmah-m-bf16-b64-a                            err 'fma.rn.bf16 %bh, %bd, %bh, %bh;'
probeh fmah-m-bf16-b64-b                            err 'fma.rn.bf16 %bh, %bh, %bd, %bh;'
probeh fmah-m-bf16-b64-c                            err 'fma.rn.bf16 %bh, %bh, %bh, %bd;'
probeh fmah-m-bf16-vf16-d                           err 'fma.rn.bf16 %vfh.y, %bh, %bh, %bh;'
probeh fmah-m-bf16-vf16-a                           err 'fma.rn.bf16 %bh, %vfh.y, %bh, %bh;'
probeh fmah-m-bf16-vf16-b                           err 'fma.rn.bf16 %bh, %bh, %vfh.y, %bh;'
probeh fmah-m-bf16-vf16-c                           err 'fma.rn.bf16 %bh, %bh, %bh, %vfh.y;'
probeh fmah-m-bf16-vb16-d                           ok  'fma.rn.bf16 %vh.y, %bh, %bh, %bh;'
probeh fmah-m-bf16-vb16-a                           ok  'fma.rn.bf16 %bh, %vh.y, %bh, %bh;'
probeh fmah-m-bf16-vb16-b                           ok  'fma.rn.bf16 %bh, %bh, %vh.y, %bh;'
probeh fmah-m-bf16-vb16-c                           ok  'fma.rn.bf16 %bh, %bh, %bh, %vh.y;'
probeh fmah-m-bf16-vb32-d                           err 'fma.rn.bf16 %vb.y, %bh, %bh, %bh;'
probeh fmah-m-bf16-vb32-a                           err 'fma.rn.bf16 %bh, %vb.y, %bh, %bh;'
probeh fmah-m-bf16-vb32-b                           err 'fma.rn.bf16 %bh, %bh, %vb.y, %bh;'
probeh fmah-m-bf16-vb32-c                           err 'fma.rn.bf16 %bh, %bh, %bh, %vb.y;'
probeh fmah-m-bf16-vf16x2-d                         err 'fma.rn.bf16 %vhx.y, %bh, %bh, %bh;'
probeh fmah-m-bf16-vf16x2-a                         err 'fma.rn.bf16 %bh, %vhx.y, %bh, %bh;'
probeh fmah-m-bf16-vf16x2-b                         err 'fma.rn.bf16 %bh, %bh, %vhx.y, %bh;'
probeh fmah-m-bf16-vf16x2-c                         err 'fma.rn.bf16 %bh, %bh, %bh, %vhx.y;'
probeh fmah-m-bf16-vb64-d                           err 'fma.rn.bf16 %vd.y, %bh, %bh, %bh;'
probeh fmah-m-bf16-vb64-a                           err 'fma.rn.bf16 %bh, %vd.y, %bh, %bh;'
probeh fmah-m-bf16-vb64-b                           err 'fma.rn.bf16 %bh, %bh, %vd.y, %bh;'
probeh fmah-m-bf16-vb64-c                           err 'fma.rn.bf16 %bh, %bh, %bh, %vd.y;'
probeh fmah-m-bf16-vu32-d                           err 'fma.rn.bf16 %w.y, %bh, %bh, %bh;'
probeh fmah-m-bf16-vu32-a                           err 'fma.rn.bf16 %bh, %w.y, %bh, %bh;'
probeh fmah-m-bf16-vu32-b                           err 'fma.rn.bf16 %bh, %bh, %w.y, %bh;'
probeh fmah-m-bf16-vu32-c                           err 'fma.rn.bf16 %bh, %bh, %bh, %w.y;'
probeh fmah-m-bf16x2-f16-d                          err 'fma.rn.bf16x2 %fh, %br, %br, %br;'
probeh fmah-m-bf16x2-f16-a                          err 'fma.rn.bf16x2 %br, %fh, %br, %br;'
probeh fmah-m-bf16x2-f16-b                          err 'fma.rn.bf16x2 %br, %br, %fh, %br;'
probeh fmah-m-bf16x2-f16-c                          err 'fma.rn.bf16x2 %br, %br, %br, %fh;'
probeh fmah-m-bf16x2-b16-d                          err 'fma.rn.bf16x2 %bh, %br, %br, %br;'
probeh fmah-m-bf16x2-b16-a                          err 'fma.rn.bf16x2 %br, %bh, %br, %br;'
probeh fmah-m-bf16x2-b16-b                          err 'fma.rn.bf16x2 %br, %br, %bh, %br;'
probeh fmah-m-bf16x2-b16-c                          err 'fma.rn.bf16x2 %br, %br, %br, %bh;'
probeh fmah-m-bf16x2-u16-d                          err 'fma.rn.bf16x2 %h, %br, %br, %br;'
probeh fmah-m-bf16x2-u16-a                          err 'fma.rn.bf16x2 %br, %h, %br, %br;'
probeh fmah-m-bf16x2-u16-b                          err 'fma.rn.bf16x2 %br, %br, %h, %br;'
probeh fmah-m-bf16x2-u16-c                          err 'fma.rn.bf16x2 %br, %br, %br, %h;'
probeh fmah-m-bf16x2-s16-d                          err 'fma.rn.bf16x2 %sh, %br, %br, %br;'
probeh fmah-m-bf16x2-s16-a                          err 'fma.rn.bf16x2 %br, %sh, %br, %br;'
probeh fmah-m-bf16x2-s16-b                          err 'fma.rn.bf16x2 %br, %br, %sh, %br;'
probeh fmah-m-bf16x2-s16-c                          err 'fma.rn.bf16x2 %br, %br, %br, %sh;'
probeh fmah-m-bf16x2-b32-d                          ok  'fma.rn.bf16x2 %br, %br, %br, %br;'
probeh fmah-m-bf16x2-b32-a                          ok  'fma.rn.bf16x2 %br, %br, %br, %br;'
probeh fmah-m-bf16x2-b32-b                          ok  'fma.rn.bf16x2 %br, %br, %br, %br;'
probeh fmah-m-bf16x2-b32-c                          ok  'fma.rn.bf16x2 %br, %br, %br, %br;'
probeh fmah-m-bf16x2-u32-d                          err 'fma.rn.bf16x2 %r, %br, %br, %br;'
probeh fmah-m-bf16x2-u32-a                          err 'fma.rn.bf16x2 %br, %r, %br, %br;'
probeh fmah-m-bf16x2-u32-b                          err 'fma.rn.bf16x2 %br, %br, %r, %br;'
probeh fmah-m-bf16x2-u32-c                          err 'fma.rn.bf16x2 %br, %br, %br, %r;'
probeh fmah-m-bf16x2-f32-d                          err 'fma.rn.bf16x2 %f, %br, %br, %br;'
probeh fmah-m-bf16x2-f32-a                          err 'fma.rn.bf16x2 %br, %f, %br, %br;'
probeh fmah-m-bf16x2-f32-b                          err 'fma.rn.bf16x2 %br, %br, %f, %br;'
probeh fmah-m-bf16x2-f32-c                          err 'fma.rn.bf16x2 %br, %br, %br, %f;'
probeh fmah-m-bf16x2-f16x2-d                        err 'fma.rn.bf16x2 %hx, %br, %br, %br;'
probeh fmah-m-bf16x2-f16x2-a                        err 'fma.rn.bf16x2 %br, %hx, %br, %br;'
probeh fmah-m-bf16x2-f16x2-b                        err 'fma.rn.bf16x2 %br, %br, %hx, %br;'
probeh fmah-m-bf16x2-f16x2-c                        err 'fma.rn.bf16x2 %br, %br, %br, %hx;'
probeh fmah-m-bf16x2-b64-d                          err 'fma.rn.bf16x2 %bd, %br, %br, %br;'
probeh fmah-m-bf16x2-b64-a                          err 'fma.rn.bf16x2 %br, %bd, %br, %br;'
probeh fmah-m-bf16x2-b64-b                          err 'fma.rn.bf16x2 %br, %br, %bd, %br;'
probeh fmah-m-bf16x2-b64-c                          err 'fma.rn.bf16x2 %br, %br, %br, %bd;'
probeh fmah-m-bf16x2-vf16-d                         err 'fma.rn.bf16x2 %vfh.y, %br, %br, %br;'
probeh fmah-m-bf16x2-vf16-a                         err 'fma.rn.bf16x2 %br, %vfh.y, %br, %br;'
probeh fmah-m-bf16x2-vf16-b                         err 'fma.rn.bf16x2 %br, %br, %vfh.y, %br;'
probeh fmah-m-bf16x2-vf16-c                         err 'fma.rn.bf16x2 %br, %br, %br, %vfh.y;'
probeh fmah-m-bf16x2-vb16-d                         err 'fma.rn.bf16x2 %vh.y, %br, %br, %br;'
probeh fmah-m-bf16x2-vb16-a                         err 'fma.rn.bf16x2 %br, %vh.y, %br, %br;'
probeh fmah-m-bf16x2-vb16-b                         err 'fma.rn.bf16x2 %br, %br, %vh.y, %br;'
probeh fmah-m-bf16x2-vb16-c                         err 'fma.rn.bf16x2 %br, %br, %br, %vh.y;'
probeh fmah-m-bf16x2-vb32-d                         ok  'fma.rn.bf16x2 %vb.y, %br, %br, %br;'
probeh fmah-m-bf16x2-vb32-a                         ok  'fma.rn.bf16x2 %br, %vb.y, %br, %br;'
probeh fmah-m-bf16x2-vb32-b                         ok  'fma.rn.bf16x2 %br, %br, %vb.y, %br;'
probeh fmah-m-bf16x2-vb32-c                         ok  'fma.rn.bf16x2 %br, %br, %br, %vb.y;'
probeh fmah-m-bf16x2-vf16x2-d                       err 'fma.rn.bf16x2 %vhx.y, %br, %br, %br;'
probeh fmah-m-bf16x2-vf16x2-a                       err 'fma.rn.bf16x2 %br, %vhx.y, %br, %br;'
probeh fmah-m-bf16x2-vf16x2-b                       err 'fma.rn.bf16x2 %br, %br, %vhx.y, %br;'
probeh fmah-m-bf16x2-vf16x2-c                       err 'fma.rn.bf16x2 %br, %br, %br, %vhx.y;'
probeh fmah-m-bf16x2-vb64-d                         err 'fma.rn.bf16x2 %vd.y, %br, %br, %br;'
probeh fmah-m-bf16x2-vb64-a                         err 'fma.rn.bf16x2 %br, %vd.y, %br, %br;'
probeh fmah-m-bf16x2-vb64-b                         err 'fma.rn.bf16x2 %br, %br, %vd.y, %br;'
probeh fmah-m-bf16x2-vb64-c                         err 'fma.rn.bf16x2 %br, %br, %br, %vd.y;'
probeh fmah-m-bf16x2-vu32-d                         err 'fma.rn.bf16x2 %w.y, %br, %br, %br;'
probeh fmah-m-bf16x2-vu32-a                         err 'fma.rn.bf16x2 %br, %w.y, %br, %br;'
probeh fmah-m-bf16x2-vu32-b                         err 'fma.rn.bf16x2 %br, %br, %w.y, %br;'
probeh fmah-m-bf16x2-vu32-c                         err 'fma.rn.bf16x2 %br, %br, %br, %w.y;'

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

# PART: an opcode of PTX that no file defines
probe opcode-not-defined                 ok  'brkpt;'
probe opcode-unknown                     err 'frobnicate.u32 %r, %r;'

## rcp (9.7.3.13); examples in Tests/Instructions/Rcp.lean

probe rcp-approx                         ok  'rcp.approx.f32 %f, %f;'
probe rcp-approx-ftz                     ok  'rcp.approx.ftz.f32 %f, %f;'
probe rcp-rn                             ok  'rcp.rn.f32 %f, %f;'
probe rcp-rz                             ok  'rcp.rz.f32 %f, %f;'
probe rcp-rm                             ok  'rcp.rm.f32 %f, %f;'
probe rcp-rp                             ok  'rcp.rp.f32 %f, %f;'
probe rcp-rn-ftz                         ok  'rcp.rn.ftz.f32 %f, %f;'
probe rcp-rm-ftz                         ok  'rcp.rm.ftz.f32 %f, %f;'
probe rcp-f64                            ok  'rcp.rn.f64 %fd, %fd;'
probe rcp-f64-rz                         ok  'rcp.rz.f64 %fd, %fd;'
probe rcp-f64-rm                         ok  'rcp.rm.f64 %fd, %fd;'
probe rcp-f64-rp                         ok  'rcp.rp.f64 %fd, %fd;'
# STRICTER: the syntax of the section has the modifiers in the order `.approx` or `.rnd`, `.ftz`, the type
probe rcp-modifier-order                 ok  'rcp.ftz.approx.f32 %f, %f;'
# STRICTER
probe rcp-type-first                     ok  'rcp.f32.approx %f, %f;'
# STRICTER
probe rcp-ftz-after-type                 ok  'rcp.approx.f32.ftz %f, %f;'
# STRICTER
probe rcp-ftz-before-rounding            ok  'rcp.ftz.rn.f32 %f, %f;'
# STRICTER
probe rcp-rounding-after-type            ok  'rcp.f32.rz %f, %f;'
# STRICTER
probe rcp-reversed                       ok  'rcp.f32.ftz.rp %f, %f;'
# STRICTER
probe rcp-f64-rounding-after-type        ok  'rcp.f64.rm %fd, %fd;'
# STRICTER: the syntax of the spec has no `.ftz` on `rcp.rnd.f64`
probe rcp-f64-ftz                        ok  'rcp.rn.ftz.f64 %fd, %fd;'
# one of `.approx` and a rounding modifier is required (PTX 1.4 and later)
probe rcp-no-mode                        err 'rcp.f32 %f, %f;'
probe rcp-no-mode-f64                    err 'rcp.f64 %fd, %fd;'
probe rcp-no-mode-ftz                    err 'rcp.ftz.f32 %f, %f;'
probe rcp-approx-f64                     err 'rcp.approx.f64 %fd, %fd;'
# an instruction of its own, 9.7.3.14 (`RcpApproxFtzF64.lean`)
probe rcp-approx-ftz-f64                 ok  'rcp.approx.ftz.f64 %fd, %fd;'
probe rcp-approx-rounded                 err 'rcp.approx.rn.f32 %f, %f;'
# STRICTER: the syntax of the spec has `.approx` once
probe rcp-approx-twice                   ok  'rcp.approx.approx.f32 %f, %f;'
# STRICTER
probe rcp-approx-ftz-approx              ok  'rcp.approx.ftz.approx.f32 %f, %f;'
probe rcp-ftz-twice                      err 'rcp.approx.ftz.ftz.f32 %f, %f;'
probe rcp-rn-ftz-twice                   err 'rcp.rn.ftz.ftz.f32 %f, %f;'
probe rcp-rounding-twice                 err 'rcp.rn.rn.f32 %f, %f;'
probe rcp-two-roundings                  err 'rcp.rn.rz.f32 %f, %f;'
probe rcp-rna                            err 'rcp.rna.f32 %f, %f;'
probe rcp-approx-sat                     err 'rcp.approx.sat.f32 %f, %f;'
probe rcp-rn-sat                         err 'rcp.rn.sat.f32 %f, %f;'
probe rcp-full                           err 'rcp.full.f32 %f, %f;'
probe rcp-relu                           err 'rcp.approx.relu.f32 %f, %f;'
probe rcp-f16                            err 'rcp.rn.f16 %fh, %fh;'
probe rcp-integer-type                   err 'rcp.approx.u32 %r, %r;'
probe rcp-bits-type                      err 'rcp.approx.b32 %br, %br;'
probe rcp-f32x2                          err 'rcp.approx.f32x2 %bd, %bd;'
probe rcp-type-twice                     err 'rcp.approx.f32.f32 %f, %f;'
probe rcp-bits-registers                 ok  'rcp.approx.f32 %br, %br;'
probe rcp-bits-source                    ok  'rcp.approx.f32 %f, %br;'
probe rcp-f64-bits                       ok  'rcp.rm.f64 %bd, %bd;'
probe rcp-integer-destination            err 'rcp.approx.f32 %r, %f;'
probe rcp-integer-source                 err 'rcp.approx.f32 %f, %r;'
probe rcp-double-source                  err 'rcp.approx.f32 %f, %fd;'
probe rcp-double-destination             err 'rcp.approx.f32 %fd, %f;'
probe rcp-f64-single-source              err 'rcp.rn.f64 %fd, %f;'
probe rcp-constant                       ok  'rcp.approx.f32 %f, 2.0;'
probe rcp-hex-constant                   ok  'rcp.approx.f32 %f, 0f40000000;'
probe rcp-double-constant                ok  'rcp.approx.f32 %f, 0d4000000000000000;'
probe rcp-integer-constant               err 'rcp.approx.f32 %f, 2;'
# STRICTER: a single-precision constant where a double is expected; such a constant keeps its 32-bit value (4.5.2)
probe rcp-single-constant-f64            ok  'rcp.rn.f64 %fd, 0f40000000;'
probe rcp-constant-f64                   ok  'rcp.rn.f64 %fd, 2.0;'
probe rcp-hex-constant-f64               ok  'rcp.rp.f64 %fd, 0d4000000000000000;'
probe rcp-component-source               ok  'rcp.approx.f32 %f, %vb.x;'
probe rcp-component-destination          ok  'rcp.approx.f32 %vb.x, %f;'
probe rcp-rounded-component-destination  ok  'rcp.rn.f32 %vb.x, %f;'
probe rcp-component-destination-v4       ok  'rcp.rz.ftz.f32 %vf.w, %f;'
probe rcp-directed-component-source      ok  'rcp.rm.f32 %f, %vf.z;'
probe rcp-f64-component-destination      ok  'rcp.rn.f64 %vd.y, %fd;'
probe rcp-f64-component-source           ok  'rcp.rn.f64 %fd, %vd.x;'
# `ptxas` takes no component of a vector register in `rcp.{rz,rm,rp}.f64`, as destination or as source, guarded or not; the model follows it
probe rcp-f64-directed-component-source  err 'rcp.rm.f64 %fd, %vd.x;'
probe rcp-f64-directed-component-destination err 'rcp.rz.f64 %vd.y, %fd;'
probe rcp-f64-directed-bits-component    err 'rcp.rp.f64 %vd.x, %bd;'
probe rcp-f64-directed-guard-component-destination err '@%p rcp.rm.f64 %vd.x, %fd;'
probe rcp-f64-directed-guard-component-source err '@!%p rcp.rp.f64 %fd, %vd.y;'
probe rcp-f64-directed-constant          ok  'rcp.rm.f64 %fd, 2.0;'
probe rcp-f64-directed-guard             ok  '@%p rcp.rz.f64 %fd, %fd;'
# DEVICE: D1. Under a guard that does not hold the device writes the first component into the second (`scripts/probes/rcp.py`).
probe rcp-guard-component                ok  '@%p rcp.approx.f32 %vb.y, %f;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
probe rcp-guard-component-first          ok  '@!%p rcp.rn.f32 %vb.x, %f;'
# DEVICE: D1
probe rcp-f64-guard-component            ok  '@%p rcp.rn.f64 %vd.y, %fd;'
probe rcp-vector                         err 'rcp.approx.f32 %f, %vb;'
probe rcp-bucket                         err 'rcp.approx.f32 _, %f;'
probe rcp-special-register               err 'rcp.approx.f32 %f, %laneid;'
probe rcp-special-bits-register          err 'rcp.approx.f32 %f, %envreg0;'
probe rcp-one-operand                    err 'rcp.approx.f32 %f;'
probe rcp-three-operands                 err 'rcp.approx.f32 %f, %f, %f;'
probe rcp-address-operand                err 'rcp.approx.f32 %f, [g];'
probe rcp-variable                       err 'rcp.approx.f32 %f, g;'
# STRICTER: the name of a device function as a source; the spec has it in `call` and `mov` (6.4.4)
probe rcp-function                       ok  'rcp.approx.f32 %f, inc;'
# STRICTER: the name of the kernel
probe rcp-kernel                         ok  'rcp.rn.f64 %fd, k;'
probe rcp-f64-directed-function          err 'rcp.rm.f64 %fd, inc;'
# STRICTER: `.pred` as a modifier, which the syntax does not have
probe rcp-pred-modifier                  ok  'rcp.approx.pred.f32 %f, %f;'
probe rcp-guard                          ok  '@%p rcp.approx.f32 %f, %f;'
probe rcp-negated-guard                  ok  '@!%p rcp.rn.f32 %f, %f;'
# 9.7.3.14
probe rcp-approx-ftz-f64-bits            ok  'rcp.approx.ftz.f64 %bd, %bd;'
probe rcp-approx-ftz-f64-integer         err 'rcp.approx.ftz.f64 %fd, %d;'
probe rcp-approx-ftz-f64-constant        ok  'rcp.approx.ftz.f64 %fd, 2.0;'
probe rcp-approx-ftz-f64-component       ok  'rcp.approx.ftz.f64 %vd.x, %fd;'
probe rcp-cc                             err 'rcp.rn.cc.f32 %f, %f;'

## rcp.approx.ftz.f64 (9.7.3.14); examples in Tests/Instructions/RcpApproxFtzF64.lean
# The form of the syntax, and its operands, is in the section of `rcp` above (`rcp-approx-ftz-f64`,
# `-bits`, `-integer`, `-constant`, `-component`).
# STRICTER: the syntax of the section is `rcp.approx.ftz.f64`, in this order
probe rcpf64-ftz-approx                  ok  'rcp.ftz.approx.f64 %fd, %fd;'
# STRICTER
probe rcpf64-type-first                  ok  'rcp.f64.approx.ftz %fd, %fd;'
# STRICTER
probe rcpf64-ftz-after-type              ok  'rcp.approx.f64.ftz %fd, %fd;'
# STRICTER: the syntax has `.approx` once
probe rcpf64-approx-twice                ok  'rcp.approx.approx.ftz.f64 %fd, %fd;'
probe rcpf64-ftz-twice                   err 'rcp.approx.ftz.ftz.f64 %fd, %fd;'
# STRICTER: `.pred` as a modifier, which the syntax does not have
probe rcpf64-pred-modifier               ok  'rcp.approx.ftz.pred.f64 %fd, %fd;'
probe rcpf64-sat                         err 'rcp.approx.ftz.sat.f64 %fd, %fd;'
probe rcpf64-rounded                     err 'rcp.rn.approx.ftz.f64 %fd, %fd;'
probe rcpf64-two-types                   err 'rcp.approx.ftz.f32.f64 %fd, %fd;'
probe rcpf64-bits-type                   err 'rcp.approx.ftz.b64 %fd, %fd;'
probe rcpf64-guard                       ok  '@%p rcp.approx.ftz.f64 %fd, %fd;'
probe rcpf64-negated-guard               ok  '@!%p rcp.approx.ftz.f64 %fd, %fd;'
probe rcpf64-bits-source                 ok  'rcp.approx.ftz.f64 %fd, %bd;'
probe rcpf64-integer-destination         err 'rcp.approx.ftz.f64 %d, %fd;'
probe rcpf64-single-source               err 'rcp.approx.ftz.f64 %fd, %f;'
probe rcpf64-double-constant             ok  'rcp.approx.ftz.f64 %fd, 0d4000000000000000;'
probe rcpf64-negative-constant           ok  'rcp.approx.ftz.f64 %fd, -2.5;'
probe rcpf64-integer-constant            err 'rcp.approx.ftz.f64 %fd, 2;'
probe rcpf64-hex-integer-constant        err 'rcp.approx.ftz.f64 %fd, 0x4000000000000000;'
# STRICTER: a single-precision constant where a double is expected; such a constant keeps its 32-bit value (4.5.2)
probe rcpf64-single-constant             ok  'rcp.approx.ftz.f64 %fd, 0f40000000;'
probe rcpf64-component-source            ok  'rcp.approx.ftz.f64 %fd, %vd.y;'
probe rcpf64-components                  ok  'rcp.approx.ftz.f64 %vd.y, %vd.x;'
probe rcpf64-single-component            err 'rcp.approx.ftz.f64 %vf.x, %fd;'
# DEVICE: D1. Under a guard that does not hold the device writes the first component into the second (`scripts/probes/rcp-approx-ftz-f64.py`).
probe rcpf64-guard-component             ok  '@%p rcp.approx.ftz.f64 %vd.y, %fd;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
probe rcpf64-guard-first-component       ok  '@!%p rcp.approx.ftz.f64 %vd.x, %fd;'
probe rcpf64-guard-component-source      ok  '@%p rcp.approx.ftz.f64 %fd, %vd.x;'
probe rcpf64-bucket                      err 'rcp.approx.ftz.f64 _, %fd;'
# STRICTER: the name of a device function or of the kernel as the source (6.4.4)
probe rcpf64-function                    ok  'rcp.approx.ftz.f64 %fd, inc;'
# STRICTER
probe rcpf64-kernel                      ok  'rcp.approx.ftz.f64 %fd, k;'
probe rcpf64-special-register            err 'rcp.approx.ftz.f64 %fd, %clock64;'
probe rcpf64-three-operands              err 'rcp.approx.ftz.f64 %fd, %fd, %fd;'
probe rcpf64-one-operand                 err 'rcp.approx.ftz.f64 %fd;'
probe rcpf64-variable                    err 'rcp.approx.ftz.f64 %fd, g;'

## neg: floating point (9.7.3.10); examples in Tests/Instructions/NegFloat.lean

probe negf-f32                                 ok  'neg.f32 %f, %f;'
# the example of the section, `neg.ftz.f32 x,f0;`
probe negf-ftz-f32                             ok  'neg.ftz.f32 %f, %f;'
probe negf-f64                                 ok  'neg.f64 %fd, %fd;'
# `.ftz` is single precision: "Illegal modifier '.ftz' for instruction 'neg'"
probe negf-ftz-f64                             err 'neg.ftz.f64 %fd, %fd;'
# STRICTER: the syntax of the section has `.ftz` before the type
probe negf-ftz-after-type                      ok  'neg.f32.ftz %f, %f;'
probe negf-ftz-twice                           err 'neg.ftz.ftz.f32 %f, %f;'
probe negf-ftz-around-type                     err 'neg.ftz.f32.ftz %f, %f;'
# nothing is rounded: no rounding modifier, `.sat`, `.approx`, `.full` or `.cc`
probe negf-rn                                  err 'neg.rn.f32 %f, %f;'
probe negf-rn-f64                              err 'neg.rn.f64 %fd, %fd;'
probe negf-rz-f64                              err 'neg.rz.f64 %fd, %fd;'
probe negf-sat-f64                             err 'neg.sat.f64 %fd, %fd;'
probe negf-ftz-sat                             err 'neg.ftz.sat.f32 %f, %f;'
probe negf-approx                              err 'neg.approx.f32 %f, %f;'
probe negf-full                                err 'neg.full.f32 %f, %f;'
probe negf-cc                                  err 'neg.cc.f32 %f, %f;'
# STRICTER: the syntax of the section has no modifier but `.ftz` and the type
probe negf-pred-modifier                       ok  'neg.pred.f32 %f, %f;'
# STRICTER
probe negf-pred-after                          ok  'neg.f64.pred %fd, %fd;'
# STRICTER
probe negf-ftz-pred                            ok  'neg.ftz.pred.f32 %f, %f;'
# one type of the section
probe negf-two-types                           err 'neg.f32.f64 %f, %f;'
probe negf-type-twice                          err 'neg.f32.f32 %f, %f;'
# a half-precision type beside `.f32` is this file's, and not PTX
probe negf-half-and-single                     err 'neg.f16.f32 %f, %f;'
probe negf-single-and-bits                     err 'neg.f32.b32 %f, %f;'
# half-precision `neg` (9.7.4.5, `NegHalf.lean`); `neg.f16`, `.f16x2`, `.bf16`, `.bf16x2` are probes of integer `neg` above
probe negf-ftz-f16                             ok  'neg.ftz.f16 %fh, %fh;'
# COARSE: `.f32x2` is no type of a `neg` of any section, and ptxas rejects it ("Unexpected instruction types specified for 'neg'"); floating-point `neg` claims only a `neg` that names `.f32` or `.f64`, so no file claims this one and it decodes as not defined
probe negf-f32x2                               err 'neg.f32x2 %bd, %bd;'
# the operands: registers of the type or of the bit-size type of its size
probe negf-bits-registers                      ok  'neg.f32 %br, %br;'
probe negf-bits-source                         ok  'neg.ftz.f32 %f, %br;'
probe negf-f64-bits                            ok  'neg.f64 %bd, %bd;'
probe negf-integer-registers                   err 'neg.f32 %r, %r;'
probe negf-integer-source                      err 'neg.f32 %f, %r;'
probe negf-signed-registers                    err 'neg.f32 %s, %s;'
probe negf-f64-integer                         err 'neg.f64 %d, %d;'
probe negf-double-source                       err 'neg.f32 %f, %fd;'
probe negf-double-destination                  err 'neg.f32 %fd, %f;'
probe negf-f64-single                          err 'neg.f64 %f, %f;'
probe negf-half-register                       err 'neg.f32 %fh, %fh;'
probe negf-packed-half-register                err 'neg.f32 %hx, %hx;'
probe negf-b16                                 err 'neg.f32 %bh, %bh;'
# constants: `0f`, `0d` and decimal; a double constant "is converted to the appropriate floating-point size" (4.5.2)
probe negf-constant                            ok  'neg.f32 %f, 0f3f800000;'
probe negf-ftz-subnormal-constant              ok  'neg.ftz.f32 %f, 0f00000001;'
probe negf-double-constant                     ok  'neg.f32 %f, 0d3ff0000000000000;'
probe negf-decimal-constant                    ok  'neg.f32 %f, 1.5;'
probe negf-integer-constant                    err 'neg.f32 %f, 1;'
probe negf-hex-integer-constant                err 'neg.f32 %f, 0x3f800000;'
probe negf-warp-size                           err 'neg.f32 %f, WARP_SZ;'
probe negf-f64-constant                        ok  'neg.f64 %fd, 0d7ff8000000000000;'
probe negf-f64-decimal-constant                ok  'neg.f64 %fd, 1.5;'
probe negf-f64-integer-constant                err 'neg.f64 %fd, 1;'
# STRICTER: a single-precision constant "retains its exact 32-bit single-precision value"; only a 64-bit one "is converted to the appropriate floating-point size" (4.5.2). The device reads its 32 bits extended with zeros (scripts/probes/neg-float.py)
probe negf-single-constant-f64                 ok  'neg.f64 %fd, 0f3f800000;'
# components of a vector register
probe negf-component-source                    ok  'neg.f32 %f, %vf.x;'
probe negf-component-destination               ok  'neg.f32 %vf.y, %f;'
probe negf-component-both                      ok  'neg.ftz.f32 %vf.w, %vf.w;'
probe negf-bits-component-destination          ok  'neg.f32 %vb.y, %br;'
probe negf-f64-component-destination           ok  'neg.f64 %vd.x, %fd;'
probe negf-f64-component-source                ok  'neg.f64 %bd, %vd.y;'
# DEVICE: D1
probe negf-component-destination-guard         ok  '@%p neg.f32 %vf.y, %f;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe negf-component-destination-guard-first   ok  '@!%p neg.ftz.f32 %vf.x, %f;'
# DEVICE: D1
probe negf-f64-component-destination-guard     ok  '@%p neg.f64 %vd.y, %fd;'
# the operands are checked before the guard
probe negf-guard-not-ptx                       err '@%p neg.f32 %vf.y, %fd;'
# a guard, with a register as destination
probe negf-guard                               ok  '@%p neg.f32 %f, %f;'
probe negf-negated-guard                       ok  '@!%p neg.f64 %fd, %fd;'
probe negf-vector                              err 'neg.f32 %f, %vf;'
# the bit bucket as destination: "Result discard mode is not allowed for instruction 'neg'"
probe negf-bucket                              err 'neg.f32 _, %f;'
probe negf-special-register                    err 'neg.f32 %f, %laneid;'
probe negf-special-bits-register               err 'neg.f32 %f, %envreg0;'
probe negf-one-operand                         err 'neg.f32 %f;'
probe negf-three-operands                      err 'neg.f32 %f, %f, %f;'
probe negf-address-operand                     err 'neg.f32 %f, [g];'
probe negf-variable                            err 'neg.f32 %f, g;'
probe negf-variable-offset                     err 'neg.f32 %f, g+4;'
# STRICTER: the spec has a function name as an operand of call and of mov only (6.4.4)
probe negf-function                            ok  'neg.f32 %f, inc;'
# STRICTER
probe negf-kernel                              ok  'neg.f64 %fd, k;'

## neg: half precision (9.7.4.5); examples in Tests/Instructions/NegHalf.lean

# the six forms of the section
probe negh-f16                                   ok  'neg.f16 %fh, %fh;'
# the example of the section, `neg.ftz.f16 x,f0;`
probe negh-ftz-f16                               ok  'neg.ftz.f16 %fh, %fh;'
probe negh-f16x2                                 ok  'neg.f16x2 %br, %br;'
probe negh-ftz-f16x2                             ok  'neg.ftz.f16x2 %br, %br;'
# the examples of the section, `neg.bf16 x,b0;` and `neg.bf16x2 x1,b1;`
probe negh-bf16                                  ok  'neg.bf16 %bh, %bh;'
probe negh-bf16x2                                ok  'neg.bf16x2 %br, %br;'
# `.ftz` goes with the `.f16` types only
probe negh-bf16-ftz                              err 'neg.ftz.bf16 %bh, %bh;'
probe negh-bf16x2-ftz                            err 'neg.ftz.bf16x2 %br, %br;'
# STRICTER: the syntax of the section has `.ftz` before the type
probe negh-ftz-after-type                        ok  'neg.f16.ftz %fh, %fh;'
# STRICTER
probe negh-f16x2-ftz-after-type                  ok  'neg.f16x2.ftz %br, %br;'
probe negh-ftz-twice                             err 'neg.ftz.ftz.f16 %fh, %fh;'
probe negh-ftz-around-type                       err 'neg.ftz.f16.ftz %fh, %fh;'
# nothing is rounded: no rounding modifier, `.sat`, `.relu`, `.approx` or `.cc`
probe negh-rn                                    err 'neg.rn.f16 %fh, %fh;'
probe negh-rn-bf16                               err 'neg.rn.bf16 %bh, %bh;'
probe negh-sat                                   err 'neg.sat.f16 %fh, %fh;'
probe negh-ftz-sat-f16x2                         err 'neg.ftz.sat.f16x2 %br, %br;'
probe negh-relu                                  err 'neg.relu.f16 %fh, %fh;'
probe negh-approx                                err 'neg.approx.f16 %fh, %fh;'
probe negh-cc                                    err 'neg.cc.f16 %fh, %fh;'
# STRICTER: the syntax of the section has no modifier but `.ftz` and the type
probe negh-pred-modifier                         ok  'neg.pred.f16 %fh, %fh;'
# STRICTER
probe negh-pred-after                            ok  'neg.bf16x2.pred %br, %br;'
# one type of the section
probe negh-two-types                             err 'neg.f16.f16x2 %fh, %fh;'
probe negh-type-twice                            err 'neg.bf16.bf16 %bh, %bh;'
probe negh-half-and-bits                         err 'neg.f16.b16 %fh, %fh;'
probe negh-half-and-brain                        err 'neg.f16.bf16 %bh, %bh;'
# `ptxas` takes no constant as the source of any of the four types
probe negh-constant-hex                          err 'neg.f16 %fh, 0x3c00;'
probe negh-constant-single                       err 'neg.f16 %fh, 0f3f800000;'
probe negh-constant-double                       err 'neg.f16 %fh, 0d3ff0000000000000;'
probe negh-constant-decimal                      err 'neg.f16 %fh, 1.5;'
probe negh-constant-integer                      err 'neg.f16 %fh, 1;'
probe negh-f16x2-constant                        err 'neg.f16x2 %br, 0x3c003c00;'
probe negh-f16x2-constant-single                 err 'neg.f16x2 %br, 0f3f800000;'
probe negh-bf16-constant                         err 'neg.bf16 %bh, 0x3f80;'
probe negh-bf16-constant-decimal                 err 'neg.bf16 %bh, 1.5;'
probe negh-bf16x2-constant                       err 'neg.bf16x2 %br, 0x3f803f80;'
probe negh-bf16x2-constant-double                err 'neg.bf16x2 %br, 0d3ff0000000000000;'
# other operands
probe negh-bucket                                err 'neg.f16 _, %fh;'
probe negh-special-register                      err 'neg.f16x2 %br, %laneid;'
probe negh-one-operand                           err 'neg.f16 %fh;'
probe negh-three-operands                        err 'neg.f16 %fh, %fh, %fh;'
probe negh-address-operand                       err 'neg.bf16 %bh, [g];'
probe negh-variable                              err 'neg.bf16x2 %br, g;'
# STRICTER: the spec has a function name as an operand of call and of mov only (6.4.4)
probe negh-function                              ok  'neg.f16x2 %br, inc;'
# STRICTER
probe negh-kernel                                ok  'neg.bf16x2 %br, k;'
probe negh-vector                                err 'neg.f16x2 %br, %vb;'
# guards, and components of vector registers
probe negh-guard                                 ok  '@%p neg.f16 %fh, %fh;'
probe negh-negated-guard                         ok  '@!%p neg.bf16x2 %br, %br;'
probe negh-guard-same                            ok  '@%p neg.ftz.f16x2 %br, %br;'
probe negh-component-source                      ok  'neg.f16x2 %br, %vb.y;'
probe negh-component-destination                 ok  'neg.f16x2 %vb.y, %br;'
probe negh-component-both                        ok  'neg.ftz.f16 %vh.x, %vh.y;'
probe negh-bf16-component-destination            ok  'neg.bf16 %vh.y, %bh;'
# DEVICE: D1
probe negh-component-destination-guard           ok  '@%p neg.f16x2 %vb.y, %br;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe negh-component-destination-guard-first     ok  '@!%p neg.ftz.f16 %vh.x, %fh;'
# DEVICE: D1
probe negh-bf16-component-destination-guard      ok  '@%p neg.bf16 %vh.y, %bh;'
# the operands are checked before the guard
probe negh-guard-not-ptx                         err '@%p neg.f16x2 %vb.y, %bd;'
# The declared type of each operand against the instruction type, for a register and for a component of a `.v2` register of each element type, as the source and as the destination. The section allows `.f16` and `.b16` for `.f16`, `.b32` for `.f16x2`, `.b16` for `.bf16`, `.b32` for `.bf16x2`; there is no `.bf16` or `.bf16x2` register type.
probeh negh-m-f16-f16-src                         ok  'neg.f16 %fh, %fh;'
probeh negh-m-f16-f16-dst                         ok  'neg.f16 %fh, %fh;'
probeh negh-m-f16-b16-src                         ok  'neg.f16 %fh, %bh;'
probeh negh-m-f16-b16-dst                         ok  'neg.f16 %bh, %fh;'
probeh negh-m-f16-u16-src                         err 'neg.f16 %fh, %h;'
probeh negh-m-f16-u16-dst                         err 'neg.f16 %h, %fh;'
probeh negh-m-f16-s16-src                         err 'neg.f16 %fh, %sh;'
probeh negh-m-f16-s16-dst                         err 'neg.f16 %sh, %fh;'
probeh negh-m-f16-b32-src                         err 'neg.f16 %fh, %br;'
probeh negh-m-f16-b32-dst                         err 'neg.f16 %br, %fh;'
probeh negh-m-f16-f16x2-src                       err 'neg.f16 %fh, %hx;'
probeh negh-m-f16-f16x2-dst                       err 'neg.f16 %hx, %fh;'
probeh negh-m-f16-u32-src                         err 'neg.f16 %fh, %r;'
probeh negh-m-f16-u32-dst                         err 'neg.f16 %r, %fh;'
probeh negh-m-f16-f32-src                         err 'neg.f16 %fh, %f;'
probeh negh-m-f16-f32-dst                         err 'neg.f16 %f, %fh;'
probeh negh-m-f16-b64-src                         err 'neg.f16 %fh, %bd;'
probeh negh-m-f16-b64-dst                         err 'neg.f16 %bd, %fh;'
probeh negh-m-f16-vf16-src                        ok  'neg.f16 %fh, %vfh.y;'
probeh negh-m-f16-vf16-dst                        ok  'neg.f16 %vfh.y, %fh;'
probeh negh-m-f16-vb16-src                        ok  'neg.f16 %fh, %vh.y;'
probeh negh-m-f16-vb16-dst                        ok  'neg.f16 %vh.y, %fh;'
probeh negh-m-f16-vb32-src                        err 'neg.f16 %fh, %vb.y;'
probeh negh-m-f16-vb32-dst                        err 'neg.f16 %vb.y, %fh;'
probeh negh-m-f16-vf16x2-src                      err 'neg.f16 %fh, %vhx.y;'
probeh negh-m-f16-vf16x2-dst                      err 'neg.f16 %vhx.y, %fh;'
probeh negh-m-f16-vb64-src                        err 'neg.f16 %fh, %vd.y;'
probeh negh-m-f16-vb64-dst                        err 'neg.f16 %vd.y, %fh;'
probeh negh-m-f16-vu32-src                        err 'neg.f16 %fh, %w.y;'
probeh negh-m-f16-vu32-dst                        err 'neg.f16 %w.y, %fh;'
probeh negh-m-f16x2-f16-src                       err 'neg.f16x2 %br, %fh;'
probeh negh-m-f16x2-f16-dst                       err 'neg.f16x2 %fh, %br;'
probeh negh-m-f16x2-b16-src                       err 'neg.f16x2 %br, %bh;'
probeh negh-m-f16x2-b16-dst                       err 'neg.f16x2 %bh, %br;'
probeh negh-m-f16x2-u16-src                       err 'neg.f16x2 %br, %h;'
probeh negh-m-f16x2-u16-dst                       err 'neg.f16x2 %h, %br;'
probeh negh-m-f16x2-s16-src                       err 'neg.f16x2 %br, %sh;'
probeh negh-m-f16x2-s16-dst                       err 'neg.f16x2 %sh, %br;'
probeh negh-m-f16x2-b32-src                       ok  'neg.f16x2 %br, %br;'
probeh negh-m-f16x2-b32-dst                       ok  'neg.f16x2 %br, %br;'
# STRICTER: the operands of `.f16x2` "have `.b32` type" (9.7.4.5); ptxas takes an `.f16x2` register too
probeh negh-m-f16x2-f16x2-src                     ok  'neg.f16x2 %br, %hx;'
# STRICTER: the operands of `.f16x2` "have `.b32` type" (9.7.4.5); ptxas takes an `.f16x2` register too
probeh negh-m-f16x2-f16x2-dst                     ok  'neg.f16x2 %hx, %br;'
probeh negh-m-f16x2-u32-src                       err 'neg.f16x2 %br, %r;'
probeh negh-m-f16x2-u32-dst                       err 'neg.f16x2 %r, %br;'
probeh negh-m-f16x2-f32-src                       err 'neg.f16x2 %br, %f;'
probeh negh-m-f16x2-f32-dst                       err 'neg.f16x2 %f, %br;'
probeh negh-m-f16x2-b64-src                       err 'neg.f16x2 %br, %bd;'
probeh negh-m-f16x2-b64-dst                       err 'neg.f16x2 %bd, %br;'
probeh negh-m-f16x2-vf16-src                      err 'neg.f16x2 %br, %vfh.y;'
probeh negh-m-f16x2-vf16-dst                      err 'neg.f16x2 %vfh.y, %br;'
probeh negh-m-f16x2-vb16-src                      err 'neg.f16x2 %br, %vh.y;'
probeh negh-m-f16x2-vb16-dst                      err 'neg.f16x2 %vh.y, %br;'
probeh negh-m-f16x2-vb32-src                      ok  'neg.f16x2 %br, %vb.y;'
probeh negh-m-f16x2-vb32-dst                      ok  'neg.f16x2 %vb.y, %br;'
# STRICTER: the operands of `.f16x2` "have `.b32` type" (9.7.4.5); ptxas takes an `.f16x2` register too
probeh negh-m-f16x2-vf16x2-src                    ok  'neg.f16x2 %br, %vhx.y;'
# STRICTER: the operands of `.f16x2` "have `.b32` type" (9.7.4.5); ptxas takes an `.f16x2` register too
probeh negh-m-f16x2-vf16x2-dst                    ok  'neg.f16x2 %vhx.y, %br;'
probeh negh-m-f16x2-vb64-src                      err 'neg.f16x2 %br, %vd.y;'
probeh negh-m-f16x2-vb64-dst                      err 'neg.f16x2 %vd.y, %br;'
probeh negh-m-f16x2-vu32-src                      err 'neg.f16x2 %br, %w.y;'
probeh negh-m-f16x2-vu32-dst                      err 'neg.f16x2 %w.y, %br;'
probeh negh-m-bf16-f16-src                        err 'neg.bf16 %bh, %fh;'
probeh negh-m-bf16-f16-dst                        err 'neg.bf16 %fh, %bh;'
probeh negh-m-bf16-b16-src                        ok  'neg.bf16 %bh, %bh;'
probeh negh-m-bf16-b16-dst                        ok  'neg.bf16 %bh, %bh;'
probeh negh-m-bf16-u16-src                        err 'neg.bf16 %bh, %h;'
probeh negh-m-bf16-u16-dst                        err 'neg.bf16 %h, %bh;'
probeh negh-m-bf16-s16-src                        err 'neg.bf16 %bh, %sh;'
probeh negh-m-bf16-s16-dst                        err 'neg.bf16 %sh, %bh;'
probeh negh-m-bf16-b32-src                        err 'neg.bf16 %bh, %br;'
probeh negh-m-bf16-b32-dst                        err 'neg.bf16 %br, %bh;'
probeh negh-m-bf16-f16x2-src                      err 'neg.bf16 %bh, %hx;'
probeh negh-m-bf16-f16x2-dst                      err 'neg.bf16 %hx, %bh;'
probeh negh-m-bf16-u32-src                        err 'neg.bf16 %bh, %r;'
probeh negh-m-bf16-u32-dst                        err 'neg.bf16 %r, %bh;'
probeh negh-m-bf16-f32-src                        err 'neg.bf16 %bh, %f;'
probeh negh-m-bf16-f32-dst                        err 'neg.bf16 %f, %bh;'
probeh negh-m-bf16-b64-src                        err 'neg.bf16 %bh, %bd;'
probeh negh-m-bf16-b64-dst                        err 'neg.bf16 %bd, %bh;'
probeh negh-m-bf16-vf16-src                       err 'neg.bf16 %bh, %vfh.y;'
probeh negh-m-bf16-vf16-dst                       err 'neg.bf16 %vfh.y, %bh;'
probeh negh-m-bf16-vb16-src                       ok  'neg.bf16 %bh, %vh.y;'
probeh negh-m-bf16-vb16-dst                       ok  'neg.bf16 %vh.y, %bh;'
probeh negh-m-bf16-vb32-src                       err 'neg.bf16 %bh, %vb.y;'
probeh negh-m-bf16-vb32-dst                       err 'neg.bf16 %vb.y, %bh;'
probeh negh-m-bf16-vf16x2-src                     err 'neg.bf16 %bh, %vhx.y;'
probeh negh-m-bf16-vf16x2-dst                     err 'neg.bf16 %vhx.y, %bh;'
probeh negh-m-bf16-vb64-src                       err 'neg.bf16 %bh, %vd.y;'
probeh negh-m-bf16-vb64-dst                       err 'neg.bf16 %vd.y, %bh;'
probeh negh-m-bf16-vu32-src                       err 'neg.bf16 %bh, %w.y;'
probeh negh-m-bf16-vu32-dst                       err 'neg.bf16 %w.y, %bh;'
probeh negh-m-bf16x2-f16-src                      err 'neg.bf16x2 %br, %fh;'
probeh negh-m-bf16x2-f16-dst                      err 'neg.bf16x2 %fh, %br;'
probeh negh-m-bf16x2-b16-src                      err 'neg.bf16x2 %br, %bh;'
probeh negh-m-bf16x2-b16-dst                      err 'neg.bf16x2 %bh, %br;'
probeh negh-m-bf16x2-u16-src                      err 'neg.bf16x2 %br, %h;'
probeh negh-m-bf16x2-u16-dst                      err 'neg.bf16x2 %h, %br;'
probeh negh-m-bf16x2-s16-src                      err 'neg.bf16x2 %br, %sh;'
probeh negh-m-bf16x2-s16-dst                      err 'neg.bf16x2 %sh, %br;'
probeh negh-m-bf16x2-b32-src                      ok  'neg.bf16x2 %br, %br;'
probeh negh-m-bf16x2-b32-dst                      ok  'neg.bf16x2 %br, %br;'
probeh negh-m-bf16x2-f16x2-src                    err 'neg.bf16x2 %br, %hx;'
probeh negh-m-bf16x2-f16x2-dst                    err 'neg.bf16x2 %hx, %br;'
probeh negh-m-bf16x2-u32-src                      err 'neg.bf16x2 %br, %r;'
probeh negh-m-bf16x2-u32-dst                      err 'neg.bf16x2 %r, %br;'
probeh negh-m-bf16x2-f32-src                      err 'neg.bf16x2 %br, %f;'
probeh negh-m-bf16x2-f32-dst                      err 'neg.bf16x2 %f, %br;'
probeh negh-m-bf16x2-b64-src                      err 'neg.bf16x2 %br, %bd;'
probeh negh-m-bf16x2-b64-dst                      err 'neg.bf16x2 %bd, %br;'
probeh negh-m-bf16x2-vf16-src                     err 'neg.bf16x2 %br, %vfh.y;'
probeh negh-m-bf16x2-vf16-dst                     err 'neg.bf16x2 %vfh.y, %br;'
probeh negh-m-bf16x2-vb16-src                     err 'neg.bf16x2 %br, %vh.y;'
probeh negh-m-bf16x2-vb16-dst                     err 'neg.bf16x2 %vh.y, %br;'
probeh negh-m-bf16x2-vb32-src                     ok  'neg.bf16x2 %br, %vb.y;'
probeh negh-m-bf16x2-vb32-dst                     ok  'neg.bf16x2 %vb.y, %br;'
probeh negh-m-bf16x2-vf16x2-src                   err 'neg.bf16x2 %br, %vhx.y;'
probeh negh-m-bf16x2-vf16x2-dst                   err 'neg.bf16x2 %vhx.y, %br;'
probeh negh-m-bf16x2-vb64-src                     err 'neg.bf16x2 %br, %vd.y;'
probeh negh-m-bf16x2-vb64-dst                     err 'neg.bf16x2 %vd.y, %br;'
probeh negh-m-bf16x2-vu32-src                     err 'neg.bf16x2 %br, %w.y;'
probeh negh-m-bf16x2-vu32-dst                     err 'neg.bf16x2 %w.y, %br;'

## sqrt (9.7.3.15); examples in Tests/Instructions/Sqrt.lean

probe sqrt-approx                        ok  'sqrt.approx.f32 %f, %f;'
probe sqrt-approx-ftz                    ok  'sqrt.approx.ftz.f32 %f, %f;'
probe sqrt-rn                            ok  'sqrt.rn.f32 %f, %f;'
probe sqrt-rz                            ok  'sqrt.rz.f32 %f, %f;'
probe sqrt-rm                            ok  'sqrt.rm.f32 %f, %f;'
probe sqrt-rp                            ok  'sqrt.rp.f32 %f, %f;'
probe sqrt-rn-ftz                        ok  'sqrt.rn.ftz.f32 %f, %f;'
probe sqrt-rp-ftz                        ok  'sqrt.rp.ftz.f32 %f, %f;'
probe sqrt-f64                           ok  'sqrt.rn.f64 %fd, %fd;'
probe sqrt-f64-rz                        ok  'sqrt.rz.f64 %fd, %fd;'
probe sqrt-f64-rm                        ok  'sqrt.rm.f64 %fd, %fd;'
probe sqrt-f64-rp                        ok  'sqrt.rp.f64 %fd, %fd;'
# STRICTER: the syntax of the section has the modifiers in the order `.approx` or `.rnd`, `.ftz`, the type
probe sqrt-modifier-order                ok  'sqrt.ftz.approx.f32 %f, %f;'
# STRICTER
probe sqrt-type-first                    ok  'sqrt.f32.approx %f, %f;'
# STRICTER
probe sqrt-ftz-after-type                ok  'sqrt.approx.f32.ftz %f, %f;'
# STRICTER
probe sqrt-ftz-before-rounding           ok  'sqrt.ftz.rn.f32 %f, %f;'
# STRICTER
probe sqrt-rounding-after-type           ok  'sqrt.f32.rn %f, %f;'
# STRICTER
probe sqrt-reversed                      ok  'sqrt.f32.ftz.rz %f, %f;'
# STRICTER
probe sqrt-f64-rounding-after-type       ok  'sqrt.f64.rp %fd, %fd;'
probe sqrt-f64-ftz                       err 'sqrt.rn.ftz.f64 %fd, %fd;'
probe sqrt-approx-f64                    err 'sqrt.approx.f64 %fd, %fd;'
probe sqrt-approx-ftz-f64                err 'sqrt.approx.ftz.f64 %fd, %fd;'
probe sqrt-no-mode                       err 'sqrt.f32 %f, %f;'
probe sqrt-no-mode-f64                   err 'sqrt.f64 %fd, %fd;'
probe sqrt-no-mode-ftz                   err 'sqrt.ftz.f32 %f, %f;'
probe sqrt-approx-rounded                err 'sqrt.approx.rn.f32 %f, %f;'
# STRICTER: the syntax of the section has `.approx` once
probe sqrt-approx-twice                  ok  'sqrt.approx.approx.f32 %f, %f;'
# STRICTER
probe sqrt-approx-ftz-approx             ok  'sqrt.approx.ftz.approx.f32 %f, %f;'
probe sqrt-ftz-twice                     err 'sqrt.approx.ftz.ftz.f32 %f, %f;'
probe sqrt-rn-ftz-twice                  err 'sqrt.rn.ftz.ftz.f32 %f, %f;'
probe sqrt-rounding-twice                err 'sqrt.rn.rn.f32 %f, %f;'
probe sqrt-two-roundings                 err 'sqrt.rn.rz.f32 %f, %f;'
probe sqrt-rna                           err 'sqrt.rna.f32 %f, %f;'
probe sqrt-approx-sat                    err 'sqrt.approx.sat.f32 %f, %f;'
probe sqrt-rn-sat                        err 'sqrt.rn.sat.f32 %f, %f;'
probe sqrt-full                          err 'sqrt.full.f32 %f, %f;'
probe sqrt-relu                          err 'sqrt.approx.relu.f32 %f, %f;'
probe sqrt-satfinite                     err 'sqrt.approx.satfinite.f32 %f, %f;'
probe sqrt-cc                            err 'sqrt.rn.cc.f32 %f, %f;'
probe sqrt-f16                           err 'sqrt.rn.f16 %fh, %fh;'
probe sqrt-approx-f16                    err 'sqrt.approx.f16 %fh, %fh;'
probe sqrt-bf16                          err 'sqrt.approx.bf16 %bh, %bh;'
probe sqrt-f16x2                         err 'sqrt.approx.f16x2 %hx, %hx;'
probe sqrt-f32x2                         err 'sqrt.rn.f32x2 %bd, %bd;'
probe sqrt-integer-type                  err 'sqrt.approx.u32 %r, %r;'
probe sqrt-bits-type                     err 'sqrt.approx.b32 %br, %br;'
probe sqrt-type-twice                    err 'sqrt.approx.f32.f32 %f, %f;'
probe sqrt-bits-registers                ok  'sqrt.approx.f32 %br, %br;'
probe sqrt-bits-source                   ok  'sqrt.rn.f32 %f, %br;'
probe sqrt-f64-bits                      ok  'sqrt.rn.f64 %bd, %bd;'
probe sqrt-integer-destination           err 'sqrt.approx.f32 %r, %f;'
probe sqrt-integer-source                err 'sqrt.approx.f32 %f, %r;'
probe sqrt-signed-source                 err 'sqrt.rn.f32 %f, %s;'
probe sqrt-double-source                 err 'sqrt.approx.f32 %f, %fd;'
probe sqrt-double-destination            err 'sqrt.approx.f32 %fd, %f;'
probe sqrt-f64-integer-source            err 'sqrt.rn.f64 %fd, %d;'
probe sqrt-f64-single-source             err 'sqrt.rn.f64 %fd, %f;'
probe sqrt-constant                      ok  'sqrt.approx.f32 %f, 2.0;'
probe sqrt-hex-constant                  ok  'sqrt.rn.f32 %f, 0f40000000;'
probe sqrt-double-constant               ok  'sqrt.approx.f32 %f, 0d4000000000000000;'
probe sqrt-integer-constant              err 'sqrt.approx.f32 %f, 2;'
# STRICTER: a single-precision constant where a double is expected; such a constant keeps its 32-bit value (4.5.2)
probe sqrt-single-constant-f64           ok  'sqrt.rn.f64 %fd, 0f40000000;'
probe sqrt-constant-f64                  ok  'sqrt.rn.f64 %fd, 2.0;'
probe sqrt-hex-constant-f64              ok  'sqrt.rz.f64 %fd, 0d4000000000000000;'
probe sqrt-component-source              ok  'sqrt.approx.f32 %f, %vf.x;'
probe sqrt-component-destination         ok  'sqrt.approx.f32 %vf.y, %f;'
probe sqrt-component-destination-v4      ok  'sqrt.rn.f32 %vf.w, %f;'
probe sqrt-bits-component-destination    ok  'sqrt.rn.ftz.f32 %vb.y, %br;'
probe sqrt-f64-component-destination     ok  'sqrt.rn.f64 %vd.y, %fd;'
probe sqrt-f64-component-source          ok  'sqrt.rn.f64 %fd, %vd.x;'
# `ptxas` takes no component of a vector register in `sqrt.{rz,rm,rp}.f64`, which it treats as a call; the model follows it
probe sqrt-f64-directed-component-source err 'sqrt.rm.f64 %fd, %vd.x;'
probe sqrt-f64-directed-component-destination err 'sqrt.rz.f64 %vd.y, %fd;'
probe sqrt-f64-directed-bits-component  err 'sqrt.rp.f64 %vd.x, %bd;'
probe sqrt-f64-directed-constant        ok  'sqrt.rm.f64 %fd, 2.0;'
probe sqrt-f64-directed-bits            ok  'sqrt.rp.f64 %bd, %bd;'
probe sqrt-f64-directed-guard           ok  '@%p sqrt.rz.f64 %fd, %fd;'
# DEVICE: D1. Under a guard that does not hold the device writes the first component into the second (`scripts/probes/sqrt.py`).
probe sqrt-component-destination-guard   ok  '@%p sqrt.approx.f32 %vf.y, %f;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
probe sqrt-component-destination-guard-first ok '@!%p sqrt.rn.f32 %vf.x, %f;'
# DEVICE: D1
probe sqrt-f64-component-destination-guard ok '@%p sqrt.rn.f64 %vd.y, %fd;'
probe sqrt-vector                        err 'sqrt.approx.f32 %f, %vf;'
probe sqrt-bucket                        err 'sqrt.approx.f32 _, %f;'
probe sqrt-special-register              err 'sqrt.approx.f32 %f, %laneid;'
probe sqrt-special-bits-register         err 'sqrt.approx.f32 %f, %envreg0;'
probe sqrt-one-operand                   err 'sqrt.approx.f32 %f;'
probe sqrt-three-operands                err 'sqrt.approx.f32 %f, %f, %f;'
probe sqrt-address-operand               err 'sqrt.approx.f32 %f, [g];'
probe sqrt-variable                      err 'sqrt.approx.f32 %f, g;'
# STRICTER: the name of a device function as a source; the spec has it in `call` and `mov` (6.4.4)
probe sqrt-function                      ok  'sqrt.approx.f32 %f, inc;'
# STRICTER: the name of the kernel
probe sqrt-kernel                        ok  'sqrt.rn.f64 %fd, k;'
probe sqrt-f64-directed-function        err 'sqrt.rm.f64 %fd, inc;'
# STRICTER: `.pred` as a modifier, which the syntax does not have
probe sqrt-pred-modifier                 ok  'sqrt.approx.pred.f32 %f, %f;'
probe sqrt-guard                         ok  '@%p sqrt.rn.f32 %f, %f;'
probe sqrt-negated-guard                 ok  '@!%p sqrt.approx.f32 %f, %f;'

## testp (9.7.3.1); examples in Tests/Instructions/Testp.lean

# the forms of the section, and its examples `testp.notanumber.f32 isnan, f0;` and
# `testp.infinite.f64 p, X;`
probe testp-finite-f32                     ok  'testp.finite.f32 %p, %f;'
probe testp-finite-f64                     ok  'testp.finite.f64 %p, %fd;'
probe testp-infinite-f32                   ok  'testp.infinite.f32 %p, %f;'
probe testp-infinite-f64                   ok  'testp.infinite.f64 %p, %fd;'
probe testp-number-f32                     ok  'testp.number.f32 %p, %f;'
probe testp-number-f64                     ok  'testp.number.f64 %p, %fd;'
probe testp-notanumber-f32                 ok  'testp.notanumber.f32 %p, %f;'
probe testp-notanumber-f64                 ok  'testp.notanumber.f64 %p, %fd;'
probe testp-normal-f32                     ok  'testp.normal.f32 %p, %f;'
probe testp-normal-f64                     ok  'testp.normal.f64 %p, %fd;'
probe testp-subnormal-f32                  ok  'testp.subnormal.f32 %p, %f;'
probe testp-subnormal-f64                  ok  'testp.subnormal.f64 %p, %fd;'
# sources: registers of the type or of the bit-size type of its size, components, constants
probe testp-bits-register                  ok  'testp.finite.f32 %p, %br;'
probe testp-f64-bits-register              ok  'testp.normal.f64 %p, %bd;'
probe testp-component                      ok  'testp.subnormal.f32 %p, %vf.w;'
probe testp-bits-component                 ok  'testp.number.f32 %p, %vb.y;'
probe testp-f64-component                  ok  'testp.infinite.f64 %p, %vd.x;'
probe testp-u32-component                  err 'testp.finite.f32 %p, %v.x;'
probe testp-constant                       ok  'testp.infinite.f32 %p, 0f7f800000;'
probe testp-double-constant                ok  'testp.notanumber.f32 %p, 0d7ff4000000000000;'
probe testp-decimal-constant               ok  'testp.normal.f32 %p, 1.5;'
probe testp-decimal-beyond-single          ok  'testp.infinite.f32 %p, 1e40;'
probe testp-negative-decimal               ok  'testp.finite.f32 %p, -1.5;'
probe testp-f64-constant                   ok  'testp.subnormal.f64 %p, 0d0000000000000001;'
probe testp-f64-decimal-constant           ok  'testp.finite.f64 %p, 1.5;'
# a single-precision constant in parentheses: the same constant
probe testp-parenthesized-constant         ok  'testp.number.f32 %p, (0f3f800000);'
# constant expressions: double-precision arithmetic (4.5.2), the result then rounded to a single for `.f32`
probe testp-constant-expression            ok  'testp.number.f32 %p, (1.0 + 1.0);'
probe testp-constant-expression-beyond-single ok  'testp.infinite.f32 %p, (1e30 * 1e30);'
probe testp-f64-constant-expression        ok  'testp.normal.f64 %p, (1e30 * 1e30);'
# STRICTER: a single-precision constant where `.f64` is expected; such a constant keeps "its exact 32-bit single-precision value" (4.5.2), and the device's results agree with its 32 bits extended with zeros, a subnormal double or zero (`scripts/probes/testp.py`); they do not establish the encoding
probe testp-f64-single-constant            ok  'testp.infinite.f64 %p, 0f7f800000;'
probe testp-integer-constant               err 'testp.finite.f32 %p, 1;'
probe testp-f64-integer-constant           err 'testp.finite.f64 %p, 1;'
probe testp-warp-size                      err 'testp.finite.f32 %p, WARP_SZ;'
probe testp-u32-register                   err 'testp.finite.f32 %p, %r;'
probe testp-s32-register                   err 'testp.finite.f32 %p, %s;'
probe testp-double-register                err 'testp.finite.f32 %p, %fd;'
probe testp-f64-single-register            err 'testp.finite.f64 %p, %f;'
probe testp-f64-u64-register               err 'testp.finite.f64 %p, %d;'
probe testp-f64-b32-register               err 'testp.finite.f64 %p, %br;'
probe testp-half-register                  err 'testp.finite.f32 %p, %fh;'
probe testp-b128-register                  err 'testp.finite.f64 %p, %q;'
probe testp-predicate-source               err 'testp.notanumber.f32 %p, %p2;'
probe testp-not-predicate-source           err 'testp.notanumber.f32 %p, !%p2;'
probe testp-special-register               err 'testp.finite.f32 %p, %laneid;'
probe testp-special-register-component     err 'testp.finite.f32 %p, %tid.x;'
probe testp-variable                       err 'testp.finite.f32 %p, g;'
probe testp-variable-offset                err 'testp.finite.f32 %p, g+4;'
# STRICTER: the name of a device function is an operand of `call` and `mov` (6.4.4)
probe testp-function                       ok  'testp.finite.f32 %p, inc;'
# STRICTER: the name of the kernel, the same
probe testp-kernel                         ok  'testp.finite.f64 %p, k;'
probe testp-vector-source                  err 'testp.finite.f32 %p, %vf;'
probe testp-vector-list                    err 'testp.finite.f32 %p, {%f, %f};'
probe testp-address                        err 'testp.finite.f32 %p, [%d];'
# destinations: a predicate register only:
probe testp-bucket                         err 'testp.finite.f32 _, %f;'
probe testp-float-destination              err 'testp.finite.f32 %f, %f;'
probe testp-u32-destination                err 'testp.finite.f32 %r, %f;'
probe testp-b32-destination                err 'testp.finite.f32 %br, %f;'
probe testp-component-destination          err 'testp.finite.f32 %vb.x, %f;'
probe testp-pair-destination               err 'testp.finite.f32 %p|%p2, %f;'
probe testp-not-destination                err 'testp.finite.f32 !%p, %f;'
probe testp-constant-destination           err 'testp.finite.f32 1, %f;'
probe testp-one-operand                    err 'testp.finite.f32 %p;'
probe testp-three-operands                 err 'testp.finite.f32 %p, %f, %f;'
# guards, also one that is the destination. DEVICE: D22. `ptxas` drops the guard of `testp`, and the device writes the result also where the guard does not hold (`scripts/probes/testp.py`)
probe testp-guard                          ok  '@%p2 testp.finite.f32 %p, %f;'
# DEVICE: D22
probe testp-guard-negated                  ok  '@!%p2 testp.subnormal.f64 %p, %fd;'
# DEVICE: D22
probe testp-guard-destination              ok  '@%p testp.notanumber.f32 %p, %f;'
# DEVICE: D22
probe testp-guard-negated-destination      ok  '@!%p testp.normal.f64 %p, %fd;'
# DEVICE: D22
probe testp-guard-component-source         ok  '@%p2 testp.normal.f32 %p, %vf.y;'
# the operands and the modifiers are checked before the guard
probe testp-guard-not-ptx                  err '@%p2 testp.finite.f32 %p, %r;'
probe testp-guard-bucket                   err '@%p2 testp.finite.f32 _, %f;'
# STRICTER: the type before the test is refused under a guard too
probe testp-guard-type-first               ok  '@%p2 testp.f32.finite %p, %f;'
# modifiers:
# STRICTER: no test; the syntax has `testp.op.type` (`scripts/probes/testp.py` records what the device gives)
probe testp-no-test                        ok  'testp.f32 %p, %f;'
# STRICTER
probe testp-f64-no-test                    ok  'testp.f64 %p, %fd;'
# STRICTER: the type before the test; the syntax has `.op` first
probe testp-type-first                     ok  'testp.f32.finite %p, %f;'
# STRICTER
probe testp-f64-type-first                 ok  'testp.f64.subnormal %p, %fd;'
probe testp-two-tests                      err 'testp.number.normal.f32 %p, %f;'
probe testp-test-twice                     err 'testp.finite.finite.f32 %p, %f;'
probe testp-no-type                        err 'testp.finite %p, %f;'
probe testp-two-types                      err 'testp.finite.f32.f64 %p, %f;'
probe testp-type-twice                     err 'testp.finite.f32.f32 %p, %f;'
probe testp-f16                            err 'testp.finite.f16 %p, %fh;'
probe testp-bf16                           err 'testp.finite.bf16 %p, %bh;'
probe testp-f16x2                          err 'testp.finite.f16x2 %p, %hx;'
probe testp-b32                            err 'testp.finite.b32 %p, %br;'
probe testp-u32                            err 'testp.finite.u32 %p, %r;'
probe testp-pred-type                      err 'testp.finite.pred %p, %p2;'
probe testp-pred-modifier                  err 'testp.finite.pred.f32 %p, %f;'
probe testp-ftz                            err 'testp.finite.ftz.f32 %p, %f;'
probe testp-rounding                       err 'testp.finite.rn.f32 %p, %f;'
probe testp-sat                            err 'testp.finite.sat.f32 %p, %f;'
probe testp-vector-modifier                err 'testp.finite.v2.f32 %p, %vf;'
probe testp-nan                            err 'testp.nan.f32 %p, %f;'
probe testp-zero                           err 'testp.zero.f32 %p, %f;'
probe testp-upper-case                     err 'testp.Finite.f32 %p, %f;'

## rsqrt (9.7.3.16); examples in Tests/Instructions/Rsqrt.lean

probe rsqrt-approx                       ok  'rsqrt.approx.f32 %f, %f;'
probe rsqrt-approx-ftz                   ok  'rsqrt.approx.ftz.f32 %f, %f;'
probe rsqrt-f64                          ok  'rsqrt.approx.f64 %fd, %fd;'
# an instruction of its own, 9.7.3.17 (`RsqrtApproxFtzF64.lean`)
probe rsqrt-approx-ftz-f64               ok  'rsqrt.approx.ftz.f64 %fd, %fd;'
# 9.7.3.17
probe rsqrt-approx-ftz-f64-component     ok  'rsqrt.approx.ftz.f64 %vd.x, %fd;'
probe rsqrt-no-approx                    err 'rsqrt.f32 %f, %f;'
probe rsqrt-no-approx-f64                err 'rsqrt.f64 %fd, %fd;'
probe rsqrt-ftz-only                     err 'rsqrt.ftz.f32 %f, %f;'
# STRICTER: the syntax of the section has the modifiers in the order `.approx`, `.ftz`, the type
probe rsqrt-modifier-order               ok  'rsqrt.ftz.approx.f32 %f, %f;'
# STRICTER
probe rsqrt-type-first                   ok  'rsqrt.f32.approx %f, %f;'
# STRICTER
probe rsqrt-ftz-after-type               ok  'rsqrt.approx.f32.ftz %f, %f;'
# STRICTER
probe rsqrt-f64-type-first               ok  'rsqrt.f64.approx %fd, %fd;'
# STRICTER: the syntax of the section has `.approx` once
probe rsqrt-approx-twice                 ok  'rsqrt.approx.approx.f32 %f, %f;'
# STRICTER
probe rsqrt-approx-ftz-approx            ok  'rsqrt.approx.ftz.approx.f32 %f, %f;'
# STRICTER
probe rsqrt-f64-approx-twice             ok  'rsqrt.approx.approx.f64 %fd, %fd;'
probe rsqrt-ftz-twice                    err 'rsqrt.approx.ftz.ftz.f32 %f, %f;'
probe rsqrt-rn                           err 'rsqrt.rn.f32 %f, %f;'
probe rsqrt-approx-rn                    err 'rsqrt.approx.rn.f32 %f, %f;'
probe rsqrt-rn-f64                       err 'rsqrt.rn.f64 %fd, %fd;'
probe rsqrt-sat                          err 'rsqrt.approx.sat.f32 %f, %f;'
probe rsqrt-full                         err 'rsqrt.approx.full.f32 %f, %f;'
probe rsqrt-relu                         err 'rsqrt.approx.relu.f32 %f, %f;'
probe rsqrt-cc                           err 'rsqrt.approx.cc.f32 %f, %f;'
probe rsqrt-f16                          err 'rsqrt.approx.f16 %fh, %fh;'
probe rsqrt-bf16                         err 'rsqrt.approx.bf16 %bh, %bh;'
probe rsqrt-f16x2                        err 'rsqrt.approx.f16x2 %hx, %hx;'
probe rsqrt-f32x2                        err 'rsqrt.approx.f32x2 %bd, %bd;'
probe rsqrt-integer-type                 err 'rsqrt.approx.u32 %r, %r;'
probe rsqrt-bits-type                    err 'rsqrt.approx.b32 %br, %br;'
probe rsqrt-type-twice                   err 'rsqrt.approx.f32.f32 %f, %f;'
# STRICTER: `.pred` as a modifier, which the syntax does not have
probe rsqrt-pred-modifier                ok  'rsqrt.approx.pred.f32 %f, %f;'
# STRICTER
probe rsqrt-f64-pred-modifier            ok  'rsqrt.approx.pred.f64 %fd, %fd;'
probe rsqrt-bits-registers               ok  'rsqrt.approx.f32 %br, %br;'
probe rsqrt-bits-source                  ok  'rsqrt.approx.ftz.f32 %f, %br;'
probe rsqrt-f64-bits                     ok  'rsqrt.approx.f64 %bd, %bd;'
probe rsqrt-integer-destination          err 'rsqrt.approx.f32 %r, %f;'
probe rsqrt-integer-source               err 'rsqrt.approx.f32 %f, %r;'
probe rsqrt-signed-source                err 'rsqrt.approx.f32 %f, %s;'
probe rsqrt-double-source                err 'rsqrt.approx.f32 %f, %fd;'
probe rsqrt-double-destination           err 'rsqrt.approx.f32 %fd, %f;'
probe rsqrt-f64-integer-source           err 'rsqrt.approx.f64 %fd, %d;'
probe rsqrt-f64-single-source            err 'rsqrt.approx.f64 %fd, %f;'
probe rsqrt-constant                     ok  'rsqrt.approx.f32 %f, 2.0;'
probe rsqrt-hex-constant                 ok  'rsqrt.approx.f32 %f, 0f40000000;'
probe rsqrt-double-constant              ok  'rsqrt.approx.ftz.f32 %f, 0d4000000000000000;'
probe rsqrt-integer-constant             err 'rsqrt.approx.f32 %f, 2;'
# STRICTER: a single-precision constant where a double is expected; such a constant keeps its 32-bit value (4.5.2)
probe rsqrt-single-constant-f64          ok  'rsqrt.approx.f64 %fd, 0f40000000;'
probe rsqrt-constant-f64                 ok  'rsqrt.approx.f64 %fd, 2.0;'
probe rsqrt-hex-constant-f64             ok  'rsqrt.approx.f64 %fd, 0d4000000000000000;'
probe rsqrt-component-source             ok  'rsqrt.approx.f32 %f, %vf.x;'
probe rsqrt-component-destination        ok  'rsqrt.approx.f32 %vf.y, %f;'
probe rsqrt-component-destination-v4     ok  'rsqrt.approx.ftz.f32 %vf.w, %f;'
probe rsqrt-bits-component-destination   ok  'rsqrt.approx.ftz.f32 %vb.y, %br;'
probe rsqrt-f64-component-destination    ok  'rsqrt.approx.f64 %vd.y, %fd;'
probe rsqrt-f64-component-source         ok  'rsqrt.approx.f64 %fd, %vd.x;'
# DEVICE: D1. Under a guard that does not hold the device writes the first component into the second (`scripts/probes/rsqrt.py`).
probe rsqrt-component-destination-guard  ok  '@%p rsqrt.approx.f32 %vf.y, %f;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
probe rsqrt-component-destination-guard-first ok '@!%p rsqrt.approx.ftz.f32 %vf.x, %f;'
# DEVICE: D1
probe rsqrt-f64-component-destination-guard ok '@%p rsqrt.approx.f64 %vd.y, %fd;'
probe rsqrt-vector                       err 'rsqrt.approx.f32 %f, %vf;'
probe rsqrt-bucket                       err 'rsqrt.approx.f32 _, %f;'
probe rsqrt-f64-bucket                   err 'rsqrt.approx.f64 _, %fd;'
probe rsqrt-special-register             err 'rsqrt.approx.f32 %f, %laneid;'
probe rsqrt-special-bits-register        err 'rsqrt.approx.f32 %f, %envreg0;'
probe rsqrt-one-operand                  err 'rsqrt.approx.f32 %f;'
probe rsqrt-three-operands               err 'rsqrt.approx.f32 %f, %f, %f;'
probe rsqrt-address-operand              err 'rsqrt.approx.f32 %f, [g];'
probe rsqrt-variable                     err 'rsqrt.approx.f32 %f, g;'
# STRICTER: the name of a device function as a source; the spec has it in `call` and `mov` (6.4.4)
probe rsqrt-function                     ok  'rsqrt.approx.f32 %f, inc;'
# STRICTER
probe rsqrt-f64-function                 ok  'rsqrt.approx.f64 %fd, inc;'
# STRICTER: the name of the kernel
probe rsqrt-kernel                       ok  'rsqrt.approx.f64 %fd, k;'
probe rsqrt-guard                        ok  '@%p rsqrt.approx.f64 %fd, %fd;'
probe rsqrt-negated-guard                ok  '@!%p rsqrt.approx.ftz.f32 %f, %f;'

## rsqrt.approx.ftz.f64 (9.7.3.17); examples in Tests/Instructions/RsqrtApproxFtzF64.lean
# The form of the syntax, and a component as destination, is in the section of `rsqrt` above
# (`rsqrt-approx-ftz-f64`, `-component`).
# STRICTER: the syntax of the section is `rsqrt.approx.ftz.f64`, in this order
probe rsqrtf64-ftz-approx                ok  'rsqrt.ftz.approx.f64 %fd, %fd;'
# STRICTER
probe rsqrtf64-type-first                ok  'rsqrt.f64.approx.ftz %fd, %fd;'
# STRICTER
probe rsqrtf64-ftz-after-type            ok  'rsqrt.approx.f64.ftz %fd, %fd;'
# STRICTER: the syntax has `.approx` once
probe rsqrtf64-approx-twice              ok  'rsqrt.approx.approx.ftz.f64 %fd, %fd;'
probe rsqrtf64-ftz-twice                 err 'rsqrt.approx.ftz.ftz.f64 %fd, %fd;'
# STRICTER: `.pred` as a modifier, which the syntax does not have
probe rsqrtf64-pred-modifier             ok  'rsqrt.approx.ftz.pred.f64 %fd, %fd;'
probe rsqrtf64-ftz-only                  err 'rsqrt.ftz.f64 %fd, %fd;'
probe rsqrtf64-sat                       err 'rsqrt.approx.ftz.sat.f64 %fd, %fd;'
probe rsqrtf64-rounded                   err 'rsqrt.rn.approx.ftz.f64 %fd, %fd;'
probe rsqrtf64-two-types                 err 'rsqrt.approx.ftz.f32.f64 %fd, %fd;'
probe rsqrtf64-bits-type                 err 'rsqrt.approx.ftz.b64 %fd, %fd;'
probe rsqrtf64-guard                     ok  '@%p rsqrt.approx.ftz.f64 %fd, %fd;'
probe rsqrtf64-negated-guard             ok  '@!%p rsqrt.approx.ftz.f64 %fd, %fd;'
probe rsqrtf64-bits                      ok  'rsqrt.approx.ftz.f64 %bd, %bd;'
probe rsqrtf64-bits-source               ok  'rsqrt.approx.ftz.f64 %fd, %bd;'
probe rsqrtf64-integer-source            err 'rsqrt.approx.ftz.f64 %fd, %d;'
probe rsqrtf64-integer-destination       err 'rsqrt.approx.ftz.f64 %d, %fd;'
probe rsqrtf64-single-source             err 'rsqrt.approx.ftz.f64 %fd, %f;'
probe rsqrtf64-constant                  ok  'rsqrt.approx.ftz.f64 %fd, 2.0;'
probe rsqrtf64-double-constant           ok  'rsqrt.approx.ftz.f64 %fd, 0d4000000000000000;'
probe rsqrtf64-negative-constant         ok  'rsqrt.approx.ftz.f64 %fd, -2.5;'
probe rsqrtf64-integer-constant          err 'rsqrt.approx.ftz.f64 %fd, 2;'
probe rsqrtf64-hex-integer-constant      err 'rsqrt.approx.ftz.f64 %fd, 0x4000000000000000;'
# STRICTER: a single-precision constant where a double is expected; such a constant keeps its 32-bit value (4.5.2)
probe rsqrtf64-single-constant           ok  'rsqrt.approx.ftz.f64 %fd, 0f40000000;'
probe rsqrtf64-component-source          ok  'rsqrt.approx.ftz.f64 %fd, %vd.y;'
probe rsqrtf64-components                ok  'rsqrt.approx.ftz.f64 %vd.y, %vd.x;'
probe rsqrtf64-single-component          err 'rsqrt.approx.ftz.f64 %vf.x, %fd;'
# DEVICE: D1. Under a guard that does not hold the device writes the first component into the second (`scripts/probes/rsqrt-approx-ftz-f64.py`).
probe rsqrtf64-guard-component           ok  '@%p rsqrt.approx.ftz.f64 %vd.y, %fd;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
probe rsqrtf64-guard-first-component     ok  '@!%p rsqrt.approx.ftz.f64 %vd.x, %fd;'
probe rsqrtf64-guard-component-source    ok  '@%p rsqrt.approx.ftz.f64 %fd, %vd.x;'
probe rsqrtf64-vector                    err 'rsqrt.approx.ftz.f64 %fd, %vd;'
probe rsqrtf64-bucket                    err 'rsqrt.approx.ftz.f64 _, %fd;'
# STRICTER: the name of a device function or of the kernel as the source (6.4.4)
probe rsqrtf64-function                  ok  'rsqrt.approx.ftz.f64 %fd, inc;'
# STRICTER
probe rsqrtf64-kernel                    ok  'rsqrt.approx.ftz.f64 %fd, k;'
probe rsqrtf64-special-register          err 'rsqrt.approx.ftz.f64 %fd, %clock64;'
probe rsqrtf64-three-operands            err 'rsqrt.approx.ftz.f64 %fd, %fd, %fd;'
probe rsqrtf64-one-operand               err 'rsqrt.approx.ftz.f64 %fd;'
probe rsqrtf64-variable                  err 'rsqrt.approx.ftz.f64 %fd, g;'

## sin (9.7.3.18); examples in Tests/Instructions/Sin.lean

probe sin-approx                         ok  'sin.approx.f32 %f, %f;'
probe sin-approx-ftz                     ok  'sin.approx.ftz.f32 %f, %f;'
# STRICTER: the syntax of the section has the modifiers in the order `.approx`, `.2pi`, `.ftz`, the type
probe sin-ftz-first                      ok  'sin.ftz.approx.f32 %f, %f;'
# STRICTER
probe sin-type-first                     ok  'sin.f32.approx %f, %f;'
# STRICTER
probe sin-ftz-after-type                 ok  'sin.approx.f32.ftz %f, %f;'
# STRICTER
probe sin-reversed                       ok  'sin.f32.ftz.approx %f, %f;'
# STRICTER: the syntax of the section has `.approx` once
probe sin-approx-twice                   ok  'sin.approx.approx.f32 %f, %f;'
# STRICTER
probe sin-approx-ftz-approx              ok  'sin.approx.ftz.approx.f32 %f, %f;'
probe sin-ftz-twice                      err 'sin.approx.ftz.ftz.f32 %f, %f;'
probe sin-no-approx                      err 'sin.f32 %f, %f;'
probe sin-ftz-no-approx                  err 'sin.ftz.f32 %f, %f;'
probe sin-rn                             err 'sin.rn.f32 %f, %f;'
probe sin-approx-rn                      err 'sin.approx.rn.f32 %f, %f;'
probe sin-sat                            err 'sin.approx.sat.f32 %f, %f;'
probe sin-relu                           err 'sin.approx.relu.f32 %f, %f;'
probe sin-full                           err 'sin.full.f32 %f, %f;'
probe sin-cc                             err 'sin.approx.cc.f32 %f, %f;'
probe sin-satfinite                      err 'sin.approx.satfinite.f32 %f, %f;'
probe sin-f64                            err 'sin.approx.f64 %fd, %fd;'
probe sin-ftz-f64                        err 'sin.approx.ftz.f64 %fd, %fd;'
probe sin-f32x2                          err 'sin.approx.f32x2 %bd, %bd;'
probe sin-integer-type                   err 'sin.approx.u32 %r, %r;'
probe sin-bits-type                      err 'sin.approx.b32 %br, %br;'
probe sin-type-twice                     err 'sin.approx.f32.f32 %f, %f;'
probe sin-single-and-half                err 'sin.approx.f32.f16 %f, %f;'
probe sin-bits-registers                 ok  'sin.approx.f32 %br, %br;'
probe sin-bits-source                    ok  'sin.approx.ftz.f32 %f, %br;'
probe sin-integer-destination            err 'sin.approx.f32 %r, %f;'
probe sin-integer-source                 err 'sin.approx.f32 %f, %r;'
probe sin-signed-source                  err 'sin.approx.f32 %f, %s;'
probe sin-double-source                  err 'sin.approx.f32 %f, %fd;'
probe sin-double-destination             err 'sin.approx.f32 %fd, %f;'
probe sin-wide-bits-destination          err 'sin.approx.f32 %bd, %f;'
probe sin-narrow-bits-source             err 'sin.approx.f32 %f, %bh;'
probe sin-constant                       ok  'sin.approx.f32 %f, 2.0;'
probe sin-negative-constant              ok  'sin.approx.ftz.f32 %f, -2.0;'
probe sin-hex-constant                   ok  'sin.approx.f32 %f, 0f40000000;'
probe sin-double-constant                ok  'sin.approx.f32 %f, 0d4000000000000000;'
probe sin-integer-constant               err 'sin.approx.f32 %f, 2;'
probe sin-hex-integer-constant           err 'sin.approx.f32 %f, 0x40000000;'
probe sin-component-source               ok  'sin.approx.f32 %f, %vf.x;'
probe sin-component-destination          ok  'sin.approx.f32 %vf.y, %f;'
probe sin-component-destination-v4       ok  'sin.approx.ftz.f32 %vf.w, %f;'
probe sin-bits-component-destination     ok  'sin.approx.f32 %vb.y, %br;'
probe sin-components                     ok  'sin.approx.f32 %vf.x, %vf.y;'
# DEVICE: D1. Under a guard that does not hold the device writes the first component into the second (`scripts/probes/sin.py`).
probe sin-component-destination-guard    ok  '@%p sin.approx.f32 %vf.y, %f;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
probe sin-component-destination-guard-first ok '@!%p sin.approx.ftz.f32 %vf.x, %f;'
probe sin-vector                         err 'sin.approx.f32 %f, %vf;'
probe sin-bucket                         err 'sin.approx.f32 _, %f;'
probe sin-special-register               err 'sin.approx.f32 %f, %laneid;'
probe sin-special-bits-register          err 'sin.approx.f32 %f, %envreg0;'
probe sin-one-operand                    err 'sin.approx.f32 %f;'
probe sin-three-operands                 err 'sin.approx.f32 %f, %f, %f;'
probe sin-address-operand                err 'sin.approx.f32 %f, [g];'
probe sin-variable                       err 'sin.approx.f32 %f, g;'
probe sin-variable-offset                err 'sin.approx.f32 %f, g+4;'
probe sin-not-predicate                  err 'sin.approx.f32 %f, !%p;'
# STRICTER: the name of a device function as a source; the spec has it in `call` and `mov` (6.4.4)
probe sin-function                       ok  'sin.approx.f32 %f, inc;'
# STRICTER: the name of the kernel
probe sin-kernel                         ok  'sin.approx.ftz.f32 %f, k;'
# STRICTER: `.pred` as a modifier, which the syntax does not have
probe sin-pred-modifier                  ok  'sin.approx.pred.f32 %f, %f;'
# STRICTER
probe sin-pred-after-type                ok  'sin.approx.f32.pred %f, %f;'
probe sin-guard                          ok  '@%p sin.approx.f32 %f, %f;'
probe sin-negated-guard                  ok  '@!%p sin.approx.ftz.f32 %f, %f;'
# NEWER: `.2pi` is from PTX 9.5; the ptxas of CUDA 13.2 does not parse it ("Parsing error near 'pi'"); the decoder follows the spec
probe sin-2pi                            err 'sin.approx.2pi.ftz.f32 %f, %f;'
probe sin-2pi-no-ftz                     err 'sin.approx.2pi.f32 %f, %f;'
probe sin-ftz-2pi                        err 'sin.approx.ftz.2pi.f32 %f, %f;'
probe sin-2pi-first                      err 'sin.2pi.approx.ftz.f32 %f, %f;'
probe sin-2pi-twice                      err 'sin.approx.2pi.2pi.ftz.f32 %f, %f;'
probe sin-2pi-no-approx                  err 'sin.2pi.ftz.f32 %f, %f;'
probe sin-2pi-f64                        err 'sin.approx.2pi.ftz.f64 %fd, %fd;'
probe sin-f16                            err 'sin.approx.f16 %fh, %fh;'
probe sin-ftz-f16                        err 'sin.approx.ftz.f16 %fh, %fh;'
probe sin-bf16                           err 'sin.approx.bf16 %bh, %bh;'
probe sin-f16x2                          err 'sin.approx.f16x2 %hx, %hx;'

## cos (9.7.3.19); examples in Tests/Instructions/Cos.lean

probe cos-approx                         ok  'cos.approx.f32 %f, %f;'
probe cos-approx-ftz                     ok  'cos.approx.ftz.f32 %f, %f;'
# STRICTER: the syntax of the section has the modifiers in the order `.approx`, `.2pi`, `.ftz`, the type
probe cos-ftz-first                      ok  'cos.ftz.approx.f32 %f, %f;'
# STRICTER
probe cos-type-first                     ok  'cos.f32.approx %f, %f;'
# STRICTER
probe cos-ftz-after-type                 ok  'cos.approx.f32.ftz %f, %f;'
# STRICTER
probe cos-reversed                       ok  'cos.f32.ftz.approx %f, %f;'
# STRICTER: the syntax of the section has `.approx` once
probe cos-approx-twice                   ok  'cos.approx.approx.f32 %f, %f;'
# STRICTER
probe cos-approx-ftz-approx              ok  'cos.approx.ftz.approx.f32 %f, %f;'
probe cos-ftz-twice                      err 'cos.approx.ftz.ftz.f32 %f, %f;'
probe cos-no-approx                      err 'cos.f32 %f, %f;'
probe cos-ftz-no-approx                  err 'cos.ftz.f32 %f, %f;'
probe cos-rn                             err 'cos.rn.f32 %f, %f;'
probe cos-approx-rn                      err 'cos.approx.rn.f32 %f, %f;'
probe cos-sat                            err 'cos.approx.sat.f32 %f, %f;'
probe cos-relu                           err 'cos.approx.relu.f32 %f, %f;'
probe cos-full                           err 'cos.full.f32 %f, %f;'
probe cos-cc                             err 'cos.approx.cc.f32 %f, %f;'
probe cos-satfinite                      err 'cos.approx.satfinite.f32 %f, %f;'
probe cos-f64                            err 'cos.approx.f64 %fd, %fd;'
probe cos-ftz-f64                        err 'cos.approx.ftz.f64 %fd, %fd;'
probe cos-f32x2                          err 'cos.approx.f32x2 %bd, %bd;'
probe cos-integer-type                   err 'cos.approx.u32 %r, %r;'
probe cos-bits-type                      err 'cos.approx.b32 %br, %br;'
probe cos-type-twice                     err 'cos.approx.f32.f32 %f, %f;'
probe cos-single-and-half                err 'cos.approx.f32.f16 %f, %f;'
probe cos-bits-registers                 ok  'cos.approx.f32 %br, %br;'
probe cos-bits-source                    ok  'cos.approx.ftz.f32 %f, %br;'
probe cos-integer-destination            err 'cos.approx.f32 %r, %f;'
probe cos-integer-source                 err 'cos.approx.f32 %f, %r;'
probe cos-signed-source                  err 'cos.approx.f32 %f, %s;'
probe cos-double-source                  err 'cos.approx.f32 %f, %fd;'
probe cos-double-destination             err 'cos.approx.f32 %fd, %f;'
probe cos-wide-bits-destination          err 'cos.approx.f32 %bd, %f;'
probe cos-narrow-bits-source             err 'cos.approx.f32 %f, %bh;'
probe cos-constant                       ok  'cos.approx.f32 %f, 2.0;'
probe cos-negative-constant              ok  'cos.approx.ftz.f32 %f, -2.0;'
probe cos-hex-constant                   ok  'cos.approx.f32 %f, 0f40000000;'
probe cos-double-constant                ok  'cos.approx.f32 %f, 0d4000000000000000;'
probe cos-integer-constant               err 'cos.approx.f32 %f, 2;'
probe cos-hex-integer-constant           err 'cos.approx.f32 %f, 0x40000000;'
probe cos-component-source               ok  'cos.approx.f32 %f, %vf.x;'
probe cos-component-destination          ok  'cos.approx.f32 %vf.y, %f;'
probe cos-component-destination-v4       ok  'cos.approx.ftz.f32 %vf.w, %f;'
probe cos-bits-component-destination     ok  'cos.approx.f32 %vb.y, %br;'
probe cos-components                     ok  'cos.approx.f32 %vf.x, %vf.y;'
# DEVICE: D1. Under a guard that does not hold the device writes the first component into the second (`scripts/probes/cos.py`).
probe cos-component-destination-guard    ok  '@%p cos.approx.f32 %vf.y, %f;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
probe cos-component-destination-guard-first ok '@!%p cos.approx.ftz.f32 %vf.x, %f;'
probe cos-vector                         err 'cos.approx.f32 %f, %vf;'
probe cos-bucket                         err 'cos.approx.f32 _, %f;'
probe cos-special-register               err 'cos.approx.f32 %f, %laneid;'
probe cos-special-bits-register          err 'cos.approx.f32 %f, %envreg0;'
probe cos-one-operand                    err 'cos.approx.f32 %f;'
probe cos-three-operands                 err 'cos.approx.f32 %f, %f, %f;'
probe cos-address-operand                err 'cos.approx.f32 %f, [g];'
probe cos-variable                       err 'cos.approx.f32 %f, g;'
probe cos-variable-offset                err 'cos.approx.f32 %f, g+4;'
probe cos-not-predicate                  err 'cos.approx.f32 %f, !%p;'
# STRICTER: the name of a device function as a source; the spec has it in `call` and `mov` (6.4.4)
probe cos-function                       ok  'cos.approx.f32 %f, inc;'
# STRICTER: the name of the kernel
probe cos-kernel                         ok  'cos.approx.ftz.f32 %f, k;'
# STRICTER: `.pred` as a modifier, which the syntax does not have
probe cos-pred-modifier                  ok  'cos.approx.pred.f32 %f, %f;'
# STRICTER
probe cos-pred-after-type                ok  'cos.approx.f32.pred %f, %f;'
probe cos-guard                          ok  '@%p cos.approx.f32 %f, %f;'
probe cos-negated-guard                  ok  '@!%p cos.approx.ftz.f32 %f, %f;'
# NEWER: `.2pi` is from PTX 9.5; the ptxas of CUDA 13.2 does not parse it ("Parsing error near 'pi'"); the decoder follows the spec
probe cos-2pi                            err 'cos.approx.2pi.ftz.f32 %f, %f;'
probe cos-2pi-no-ftz                     err 'cos.approx.2pi.f32 %f, %f;'
probe cos-ftz-2pi                        err 'cos.approx.ftz.2pi.f32 %f, %f;'
probe cos-2pi-first                      err 'cos.2pi.approx.ftz.f32 %f, %f;'
probe cos-2pi-twice                      err 'cos.approx.2pi.2pi.ftz.f32 %f, %f;'
probe cos-2pi-no-approx                  err 'cos.2pi.ftz.f32 %f, %f;'
probe cos-2pi-f64                        err 'cos.approx.2pi.ftz.f64 %fd, %fd;'
probe cos-f16                            err 'cos.approx.f16 %fh, %fh;'
probe cos-ftz-f16                        err 'cos.approx.ftz.f16 %fh, %fh;'
probe cos-bf16                           err 'cos.approx.bf16 %bh, %bh;'
probe cos-f16x2                          err 'cos.approx.f16x2 %hx, %hx;'

## lg2 (9.7.3.20); examples in Tests/Instructions/Lg2.lean

probe lg2-approx                         ok  'lg2.approx.f32 %f, %f;'
probe lg2-approx-ftz                     ok  'lg2.approx.ftz.f32 %f, %f;'
# STRICTER: the syntax of the section has the modifiers in the order `.approx`, `.ftz`, the type
probe lg2-ftz-first                      ok  'lg2.ftz.approx.f32 %f, %f;'
# STRICTER
probe lg2-type-first                     ok  'lg2.f32.approx %f, %f;'
# STRICTER
probe lg2-ftz-after-type                 ok  'lg2.approx.f32.ftz %f, %f;'
# STRICTER
probe lg2-reversed                       ok  'lg2.f32.ftz.approx %f, %f;'
# STRICTER: the syntax of the section has `.approx` once
probe lg2-approx-twice                   ok  'lg2.approx.approx.f32 %f, %f;'
# STRICTER
probe lg2-approx-ftz-approx              ok  'lg2.approx.ftz.approx.f32 %f, %f;'
probe lg2-ftz-twice                      err 'lg2.approx.ftz.ftz.f32 %f, %f;'
probe lg2-no-approx                      err 'lg2.f32 %f, %f;'
probe lg2-ftz-no-approx                  err 'lg2.ftz.f32 %f, %f;'
probe lg2-rn                             err 'lg2.rn.f32 %f, %f;'
probe lg2-approx-rn                      err 'lg2.approx.rn.f32 %f, %f;'
probe lg2-sat                            err 'lg2.approx.sat.f32 %f, %f;'
probe lg2-relu                           err 'lg2.approx.relu.f32 %f, %f;'
probe lg2-full                           err 'lg2.full.f32 %f, %f;'
probe lg2-cc                             err 'lg2.approx.cc.f32 %f, %f;'
probe lg2-satfinite                      err 'lg2.approx.satfinite.f32 %f, %f;'
probe lg2-f64                            err 'lg2.approx.f64 %fd, %fd;'
probe lg2-ftz-f64                        err 'lg2.approx.ftz.f64 %fd, %fd;'
probe lg2-f32x2                          err 'lg2.approx.f32x2 %bd, %bd;'
probe lg2-integer-type                   err 'lg2.approx.u32 %r, %r;'
probe lg2-bits-type                      err 'lg2.approx.b32 %br, %br;'
probe lg2-type-twice                     err 'lg2.approx.f32.f32 %f, %f;'
probe lg2-single-and-half                err 'lg2.approx.f32.f16 %f, %f;'
probe lg2-f16                            err 'lg2.approx.f16 %fh, %fh;'
probe lg2-f16x2                          err 'lg2.approx.f16x2 %hx, %hx;'
probe lg2-bf16                           err 'lg2.approx.ftz.bf16 %bh, %bh;'
probe lg2-bf16x2                         err 'lg2.approx.ftz.bf16x2 %br, %br;'
probe lg2-bits-registers                 ok  'lg2.approx.f32 %br, %br;'
probe lg2-bits-source                    ok  'lg2.approx.ftz.f32 %f, %br;'
probe lg2-integer-destination            err 'lg2.approx.f32 %r, %f;'
probe lg2-integer-source                 err 'lg2.approx.f32 %f, %r;'
probe lg2-signed-source                  err 'lg2.approx.f32 %f, %s;'
probe lg2-double-source                  err 'lg2.approx.f32 %f, %fd;'
probe lg2-double-destination             err 'lg2.approx.f32 %fd, %f;'
probe lg2-wide-bits-destination          err 'lg2.approx.f32 %bd, %f;'
probe lg2-narrow-bits-source             err 'lg2.approx.f32 %f, %bh;'
probe lg2-constant                       ok  'lg2.approx.f32 %f, 2.0;'
probe lg2-negative-constant              ok  'lg2.approx.ftz.f32 %f, -2.0;'
probe lg2-hex-constant                   ok  'lg2.approx.f32 %f, 0f40000000;'
probe lg2-double-constant                ok  'lg2.approx.f32 %f, 0d4000000000000000;'
probe lg2-integer-constant               err 'lg2.approx.f32 %f, 2;'
probe lg2-hex-integer-constant           err 'lg2.approx.f32 %f, 0x40000000;'
probe lg2-component-source               ok  'lg2.approx.f32 %f, %vf.x;'
probe lg2-component-destination          ok  'lg2.approx.f32 %vf.y, %f;'
probe lg2-component-destination-v4       ok  'lg2.approx.ftz.f32 %vf.w, %f;'
probe lg2-bits-component-destination     ok  'lg2.approx.f32 %vb.y, %br;'
probe lg2-components                     ok  'lg2.approx.f32 %vf.x, %vf.y;'
# DEVICE: D1. Under a guard that does not hold the device writes the first component into the second (`scripts/probes/lg2.py`).
probe lg2-component-destination-guard    ok  '@%p lg2.approx.f32 %vf.y, %f;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
probe lg2-component-destination-guard-first ok '@!%p lg2.approx.ftz.f32 %vf.x, %f;'
probe lg2-vector                         err 'lg2.approx.f32 %f, %vf;'
probe lg2-bucket                         err 'lg2.approx.f32 _, %f;'
probe lg2-special-register               err 'lg2.approx.f32 %f, %laneid;'
probe lg2-special-bits-register          err 'lg2.approx.f32 %f, %envreg0;'
probe lg2-one-operand                    err 'lg2.approx.f32 %f;'
probe lg2-three-operands                 err 'lg2.approx.f32 %f, %f, %f;'
probe lg2-address-operand                err 'lg2.approx.f32 %f, [g];'
probe lg2-variable                       err 'lg2.approx.f32 %f, g;'
probe lg2-variable-offset                err 'lg2.approx.f32 %f, g+4;'
probe lg2-not-predicate                  err 'lg2.approx.f32 %f, !%p;'
# STRICTER: the name of a device function as a source; the spec has it in `call` and `mov` (6.4.4)
probe lg2-function                       ok  'lg2.approx.f32 %f, inc;'
# STRICTER: the name of the kernel
probe lg2-kernel                         ok  'lg2.approx.ftz.f32 %f, k;'
# STRICTER: `.pred` as a modifier, which the syntax does not have
probe lg2-pred-modifier                  ok  'lg2.approx.pred.f32 %f, %f;'
# STRICTER
probe lg2-pred-after-type                ok  'lg2.approx.f32.pred %f, %f;'
probe lg2-guard                          ok  '@%p lg2.approx.f32 %f, %f;'
probe lg2-negated-guard                  ok  '@!%p lg2.approx.ftz.f32 %f, %f;'

## ex2 (9.7.3.21); examples in Tests/Instructions/Ex2.lean

probe ex2-approx                         ok  'ex2.approx.f32 %f, %f;'
probe ex2-approx-ftz                     ok  'ex2.approx.ftz.f32 %f, %f;'
# STRICTER: the syntax of the section has the modifiers in the order `.approx`, `.ftz`, the type
probe ex2-ftz-first                      ok  'ex2.ftz.approx.f32 %f, %f;'
# STRICTER
probe ex2-type-first                     ok  'ex2.f32.approx %f, %f;'
# STRICTER
probe ex2-ftz-after-type                 ok  'ex2.approx.f32.ftz %f, %f;'
# STRICTER
probe ex2-reversed                       ok  'ex2.f32.ftz.approx %f, %f;'
# STRICTER: the syntax of the section has `.approx` once
probe ex2-approx-twice                   ok  'ex2.approx.approx.f32 %f, %f;'
# STRICTER
probe ex2-approx-ftz-approx              ok  'ex2.approx.ftz.approx.f32 %f, %f;'
probe ex2-ftz-twice                      err 'ex2.approx.ftz.ftz.f32 %f, %f;'
probe ex2-no-approx                      err 'ex2.f32 %f, %f;'
probe ex2-ftz-no-approx                  err 'ex2.ftz.f32 %f, %f;'
probe ex2-rn                             err 'ex2.rn.f32 %f, %f;'
probe ex2-approx-rn                      err 'ex2.approx.rn.f32 %f, %f;'
probe ex2-sat                            err 'ex2.approx.sat.f32 %f, %f;'
probe ex2-relu                           err 'ex2.approx.relu.f32 %f, %f;'
probe ex2-full                           err 'ex2.full.f32 %f, %f;'
probe ex2-cc                             err 'ex2.approx.cc.f32 %f, %f;'
probe ex2-satfinite                      err 'ex2.approx.satfinite.f32 %f, %f;'
probe ex2-f64                            err 'ex2.approx.f64 %fd, %fd;'
probe ex2-ftz-f64                        err 'ex2.approx.ftz.f64 %fd, %fd;'
probe ex2-f32x2                          err 'ex2.approx.f32x2 %bd, %bd;'
probe ex2-integer-type                   err 'ex2.approx.u32 %r, %r;'
probe ex2-bits-type                      err 'ex2.approx.b32 %br, %br;'
probe ex2-type-twice                     err 'ex2.approx.f32.f32 %f, %f;'
probe ex2-single-and-half                err 'ex2.approx.f32.f16 %f, %f;'
# half precision (9.7.4.10, `Instructions/Ex2Half.lean`)
probe ex2-f16                            ok  'ex2.approx.f16 %fh, %fh;'
# half precision; the section lists `.f16x2` registers for `.f16x2`
probe ex2-f16x2                          ok  'ex2.approx.f16x2 %hx, %hx;'
# half precision
probe ex2-bf16                           ok  'ex2.approx.ftz.bf16 %bh, %bh;'
# half precision
probe ex2-bf16x2                         ok  'ex2.approx.ftz.bf16x2 %br, %br;'
probe ex2-bits-registers                 ok  'ex2.approx.f32 %br, %br;'
probe ex2-bits-source                    ok  'ex2.approx.ftz.f32 %f, %br;'
probe ex2-integer-destination            err 'ex2.approx.f32 %r, %f;'
probe ex2-integer-source                 err 'ex2.approx.f32 %f, %r;'
probe ex2-signed-source                  err 'ex2.approx.f32 %f, %s;'
probe ex2-double-source                  err 'ex2.approx.f32 %f, %fd;'
probe ex2-double-destination             err 'ex2.approx.f32 %fd, %f;'
probe ex2-wide-bits-destination          err 'ex2.approx.f32 %bd, %f;'
probe ex2-narrow-bits-source             err 'ex2.approx.f32 %f, %bh;'
probe ex2-constant                       ok  'ex2.approx.f32 %f, 2.0;'
probe ex2-negative-constant              ok  'ex2.approx.ftz.f32 %f, -2.0;'
probe ex2-hex-constant                   ok  'ex2.approx.f32 %f, 0f40000000;'
probe ex2-double-constant                ok  'ex2.approx.f32 %f, 0d4000000000000000;'
probe ex2-integer-constant               err 'ex2.approx.f32 %f, 2;'
probe ex2-hex-integer-constant           err 'ex2.approx.f32 %f, 0x40000000;'
probe ex2-component-source               ok  'ex2.approx.f32 %f, %vf.x;'
probe ex2-component-destination          ok  'ex2.approx.f32 %vf.y, %f;'
probe ex2-component-destination-v4       ok  'ex2.approx.ftz.f32 %vf.w, %f;'
probe ex2-bits-component-destination     ok  'ex2.approx.f32 %vb.y, %br;'
probe ex2-components                     ok  'ex2.approx.f32 %vf.x, %vf.y;'
# DEVICE: D1. Under a guard that does not hold the device writes the first component into the second (`scripts/probes/ex2.py`).
probe ex2-component-destination-guard    ok  '@%p ex2.approx.f32 %vf.y, %f;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
probe ex2-component-destination-guard-first ok '@!%p ex2.approx.ftz.f32 %vf.x, %f;'
probe ex2-vector                         err 'ex2.approx.f32 %f, %vf;'
probe ex2-bucket                         err 'ex2.approx.f32 _, %f;'
probe ex2-special-register               err 'ex2.approx.f32 %f, %laneid;'
probe ex2-special-bits-register          err 'ex2.approx.f32 %f, %envreg0;'
probe ex2-one-operand                    err 'ex2.approx.f32 %f;'
probe ex2-three-operands                 err 'ex2.approx.f32 %f, %f, %f;'
probe ex2-address-operand                err 'ex2.approx.f32 %f, [g];'
probe ex2-variable                       err 'ex2.approx.f32 %f, g;'
probe ex2-variable-offset                err 'ex2.approx.f32 %f, g+4;'
probe ex2-not-predicate                  err 'ex2.approx.f32 %f, !%p;'
# STRICTER: the name of a device function as a source; the spec has it in `call` and `mov` (6.4.4)
probe ex2-function                       ok  'ex2.approx.f32 %f, inc;'
# STRICTER: the name of the kernel
probe ex2-kernel                         ok  'ex2.approx.ftz.f32 %f, k;'
# STRICTER: `.pred` as a modifier, which the syntax does not have
probe ex2-pred-modifier                  ok  'ex2.approx.pred.f32 %f, %f;'
# STRICTER
probe ex2-pred-after-type                ok  'ex2.approx.f32.pred %f, %f;'
probe ex2-guard                          ok  '@%p ex2.approx.f32 %f, %f;'
probe ex2-negated-guard                  ok  '@!%p ex2.approx.ftz.f32 %f, %f;'

## ex2: half precision (9.7.4.10); examples in Tests/Instructions/Ex2Half.lean

# the examples of the section: `ex2.approx.f16 h1, h0;`, `ex2.approx.f16x2 hd1, hd0;`, `ex2.approx.ftz.bf16 b1, b2;`, `ex2.approx.ftz.bf16x2 hb1, hb2;`
probeh ex2h-f16                             ok  'ex2.approx.f16 %fh, %fh;'
probeh ex2h-f16x2                           ok  'ex2.approx.f16x2 %br, %br;'
probeh ex2h-bf16                            ok  'ex2.approx.ftz.bf16 %bh, %bh;'
probeh ex2h-bf16x2                          ok  'ex2.approx.ftz.bf16x2 %br, %br;'
# "For .f16 instruction type, operands d and a have .f16 or .b16 type"
probeh ex2h-f16-bits                        ok  'ex2.approx.f16 %bh, %bh;'
probeh ex2h-f16-mixed                       ok  'ex2.approx.f16 %fh, %bh;'
# "For .f16x2 instruction type, operands d and a have .f16x2 or .b32 type"
probeh ex2h-f16x2-register                  ok  'ex2.approx.f16x2 %hx, %hx;'
# not in the syntax: `.ftz` is in the line of `.btype` only; `ptxas`: "Illegal modifier '.ftz' for instruction 'ex2'"
probeh ex2h-ftz-f16                         err 'ex2.approx.ftz.f16 %fh, %fh;'
probeh ex2h-ftz-f16x2                       err 'ex2.approx.ftz.f16x2 %br, %br;'
# not in the syntax: the line of `.btype` has `.ftz`; `ptxas`: ".ftz modifier required for instruction 'ex2.bf16'"
probeh ex2h-bf16-no-ftz                     err 'ex2.approx.bf16 %bh, %bh;'
probeh ex2h-bf16x2-no-ftz                   err 'ex2.approx.bf16x2 %br, %br;'
# `ptxas`: ".approx modifier required for instruction 'ex2'"
probeh ex2h-no-approx                       err 'ex2.f16 %fh, %fh;'
probeh ex2h-ftz-no-approx                   err 'ex2.ftz.bf16 %bh, %bh;'
# `ptxas`: "Duplicate .ftz modifier"
probeh ex2h-ftz-twice                       err 'ex2.approx.ftz.ftz.bf16 %bh, %bh;'
# STRICTER: the syntax of 9.7.4.10 has `.approx` once
probeh ex2h-approx-twice                    ok  'ex2.approx.approx.f16 %fh, %fh;'
# STRICTER: the syntax of 9.7.4.10 has `.approx`, then `.ftz`, then the type
probeh ex2h-ftz-first                       ok  'ex2.ftz.approx.bf16 %bh, %bh;'
# STRICTER
probeh ex2h-ftz-after-type                  ok  'ex2.approx.bf16.ftz %bh, %bh;'
# STRICTER
probeh ex2h-type-first                      ok  'ex2.f16.approx %fh, %fh;'
# STRICTER
probeh ex2h-bf16x2-type-first               ok  'ex2.bf16x2.approx.ftz %br, %br;'
# STRICTER: the syntax of 9.7.4.10 has no modifier but `.approx`, `.ftz` and the type
probeh ex2h-pred-modifier                   ok  'ex2.approx.pred.f16 %fh, %fh;'
# STRICTER
probeh ex2h-pred-after                      ok  'ex2.approx.ftz.bf16x2.pred %br, %br;'
# STRICTER: the name of the kernel as the source; the operands of 9.7.4.10 are registers (6.4.4)
probeh ex2h-kernel                          ok  'ex2.approx.f16 %fh, k;'
# STRICTER: the name of a device function as the source
probeh ex2h-function                        ok  'ex2.approx.ftz.bf16 %bh, inc;'
# `ptxas`: "Unexpected instruction types specified for 'ex2'"
probeh ex2h-type-twice                      err 'ex2.approx.f16.f16 %fh, %fh;'
probeh ex2h-two-types                       err 'ex2.approx.ftz.bf16.bf16x2 %br, %br;'
probeh ex2h-half-and-bits                   err 'ex2.approx.f16.b16 %fh, %fh;'
# `ptxas`: "Illegal modifier 'rounding' for instruction 'ex2'"
probeh ex2h-rn                              err 'ex2.approx.rn.f16 %fh, %fh;'
# `ptxas`: "Illegal modifier '.sat' for instruction 'ex2'"
probeh ex2h-sat                             err 'ex2.approx.sat.f16 %fh, %fh;'
probeh ex2h-relu                            err 'ex2.approx.relu.f16x2 %br, %br;'
probeh ex2h-full                            err 'ex2.full.f16 %fh, %fh;'
# `ptxas` takes no constant for any of the four types: "Arguments mismatch for instruction 'ex2'"
probeh ex2h-constant                        err 'ex2.approx.f16 %fh, 0x3c00;'
probeh ex2h-single-constant                 err 'ex2.approx.f16 %fh, 0f3f800000;'
probeh ex2h-decimal-constant                err 'ex2.approx.f16 %fh, 1.0;'
probeh ex2h-f16x2-constant                  err 'ex2.approx.f16x2 %br, 0x3c003c00;'
probeh ex2h-bf16-constant                   err 'ex2.approx.ftz.bf16 %bh, 0x3f80;'
probeh ex2h-bf16x2-constant                 err 'ex2.approx.ftz.bf16x2 %br, 0x3f803f80;'
probeh ex2h-bucket                          err 'ex2.approx.f16 _, %fh;'
probeh ex2h-special-register                err 'ex2.approx.f16x2 %br, %laneid;'
probeh ex2h-three-operands                  err 'ex2.approx.f16 %fh, %fh, %fh;'
probeh ex2h-component-source                ok  'ex2.approx.f16 %fh, %vh.y;'
probeh ex2h-component-destination           ok  'ex2.approx.f16x2 %vb.y, %br;'
probeh ex2h-bf16-components                 ok  'ex2.approx.ftz.bf16 %vh.x, %vh.y;'
probeh ex2h-f16x2-components                ok  'ex2.approx.f16x2 %vhx.y, %vhx.x;'
probeh ex2h-guard                           ok  '@%p ex2.approx.f16 %fh, %fh;'
probeh ex2h-guard-component-source          ok  '@!%p ex2.approx.ftz.bf16x2 %br, %vb.y;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/ex2-half.py`)
probeh ex2h-guard-component                 ok  '@%p ex2.approx.f16 %vh.y, %fh;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others
probeh ex2h-guard-first-component           ok  '@!%p ex2.approx.f16x2 %vb.x, %br;'
# DEVICE: D1
probeh ex2h-guard-bf16-component            ok  '@%p ex2.approx.ftz.bf16 %vh.x, %bh;'
# the modifiers and the operands are checked before the guard
probeh ex2h-guard-not-ptx                   err '@%p ex2.approx.bf16 %vh.y, %bh;'
# the matrix: a register declared `.f16`, `.b16`, `.u16`, `.b32`, `.f16x2`, `.b64`, and a component of a `.v2` register of `.f16`, `.b16`, `.b32`, `.f16x2`, `.b64`, `.u32`, against the four types, as the source and as the destination; `ptxas` takes what the section lists and nothing else
probeh ex2h-m-f16-f16-src                   ok  'ex2.approx.f16 %fh, %fh;'
probeh ex2h-m-f16-f16-dst                   ok  'ex2.approx.f16 %fh, %fh;'
probeh ex2h-m-f16-b16-src                   ok  'ex2.approx.f16 %fh, %bh;'
probeh ex2h-m-f16-b16-dst                   ok  'ex2.approx.f16 %bh, %fh;'
probeh ex2h-m-f16-u16-src                   err 'ex2.approx.f16 %fh, %h;'
probeh ex2h-m-f16-u16-dst                   err 'ex2.approx.f16 %h, %fh;'
probeh ex2h-m-f16-b32-src                   err 'ex2.approx.f16 %fh, %br;'
probeh ex2h-m-f16-b32-dst                   err 'ex2.approx.f16 %br, %fh;'
probeh ex2h-m-f16-f16x2-src                 err 'ex2.approx.f16 %fh, %hx;'
probeh ex2h-m-f16-f16x2-dst                 err 'ex2.approx.f16 %hx, %fh;'
probeh ex2h-m-f16-b64-src                   err 'ex2.approx.f16 %fh, %bd;'
probeh ex2h-m-f16-b64-dst                   err 'ex2.approx.f16 %bd, %fh;'
probeh ex2h-m-f16-vf16-src                  ok  'ex2.approx.f16 %fh, %vfh.y;'
probeh ex2h-m-f16-vf16-dst                  ok  'ex2.approx.f16 %vfh.y, %fh;'
probeh ex2h-m-f16-vb16-src                  ok  'ex2.approx.f16 %fh, %vh.y;'
probeh ex2h-m-f16-vb16-dst                  ok  'ex2.approx.f16 %vh.y, %fh;'
probeh ex2h-m-f16-vb32-src                  err 'ex2.approx.f16 %fh, %vb.y;'
probeh ex2h-m-f16-vb32-dst                  err 'ex2.approx.f16 %vb.y, %fh;'
probeh ex2h-m-f16-vf16x2-src                err 'ex2.approx.f16 %fh, %vhx.y;'
probeh ex2h-m-f16-vf16x2-dst                err 'ex2.approx.f16 %vhx.y, %fh;'
probeh ex2h-m-f16-vb64-src                  err 'ex2.approx.f16 %fh, %vd.y;'
probeh ex2h-m-f16-vb64-dst                  err 'ex2.approx.f16 %vd.y, %fh;'
probeh ex2h-m-f16-vu32-src                  err 'ex2.approx.f16 %fh, %w.y;'
probeh ex2h-m-f16-vu32-dst                  err 'ex2.approx.f16 %w.y, %fh;'
probeh ex2h-m-f16x2-f16-src                 err 'ex2.approx.f16x2 %br, %fh;'
probeh ex2h-m-f16x2-f16-dst                 err 'ex2.approx.f16x2 %fh, %br;'
probeh ex2h-m-f16x2-b16-src                 err 'ex2.approx.f16x2 %br, %bh;'
probeh ex2h-m-f16x2-b16-dst                 err 'ex2.approx.f16x2 %bh, %br;'
probeh ex2h-m-f16x2-u16-src                 err 'ex2.approx.f16x2 %br, %h;'
probeh ex2h-m-f16x2-u16-dst                 err 'ex2.approx.f16x2 %h, %br;'
probeh ex2h-m-f16x2-b32-src                 ok  'ex2.approx.f16x2 %br, %br;'
probeh ex2h-m-f16x2-b32-dst                 ok  'ex2.approx.f16x2 %br, %br;'
probeh ex2h-m-f16x2-f16x2-src               ok  'ex2.approx.f16x2 %br, %hx;'
probeh ex2h-m-f16x2-f16x2-dst               ok  'ex2.approx.f16x2 %hx, %br;'
probeh ex2h-m-f16x2-b64-src                 err 'ex2.approx.f16x2 %br, %bd;'
probeh ex2h-m-f16x2-b64-dst                 err 'ex2.approx.f16x2 %bd, %br;'
probeh ex2h-m-f16x2-vf16-src                err 'ex2.approx.f16x2 %br, %vfh.y;'
probeh ex2h-m-f16x2-vf16-dst                err 'ex2.approx.f16x2 %vfh.y, %br;'
probeh ex2h-m-f16x2-vb16-src                err 'ex2.approx.f16x2 %br, %vh.y;'
probeh ex2h-m-f16x2-vb16-dst                err 'ex2.approx.f16x2 %vh.y, %br;'
probeh ex2h-m-f16x2-vb32-src                ok  'ex2.approx.f16x2 %br, %vb.y;'
probeh ex2h-m-f16x2-vb32-dst                ok  'ex2.approx.f16x2 %vb.y, %br;'
probeh ex2h-m-f16x2-vf16x2-src              ok  'ex2.approx.f16x2 %br, %vhx.y;'
probeh ex2h-m-f16x2-vf16x2-dst              ok  'ex2.approx.f16x2 %vhx.y, %br;'
probeh ex2h-m-f16x2-vb64-src                err 'ex2.approx.f16x2 %br, %vd.y;'
probeh ex2h-m-f16x2-vb64-dst                err 'ex2.approx.f16x2 %vd.y, %br;'
probeh ex2h-m-f16x2-vu32-src                err 'ex2.approx.f16x2 %br, %w.y;'
probeh ex2h-m-f16x2-vu32-dst                err 'ex2.approx.f16x2 %w.y, %br;'
probeh ex2h-m-bf16-f16-src                  err 'ex2.approx.ftz.bf16 %bh, %fh;'
probeh ex2h-m-bf16-f16-dst                  err 'ex2.approx.ftz.bf16 %fh, %bh;'
probeh ex2h-m-bf16-b16-src                  ok  'ex2.approx.ftz.bf16 %bh, %bh;'
probeh ex2h-m-bf16-b16-dst                  ok  'ex2.approx.ftz.bf16 %bh, %bh;'
probeh ex2h-m-bf16-u16-src                  err 'ex2.approx.ftz.bf16 %bh, %h;'
probeh ex2h-m-bf16-u16-dst                  err 'ex2.approx.ftz.bf16 %h, %bh;'
probeh ex2h-m-bf16-b32-src                  err 'ex2.approx.ftz.bf16 %bh, %br;'
probeh ex2h-m-bf16-b32-dst                  err 'ex2.approx.ftz.bf16 %br, %bh;'
probeh ex2h-m-bf16-f16x2-src                err 'ex2.approx.ftz.bf16 %bh, %hx;'
probeh ex2h-m-bf16-f16x2-dst                err 'ex2.approx.ftz.bf16 %hx, %bh;'
probeh ex2h-m-bf16-b64-src                  err 'ex2.approx.ftz.bf16 %bh, %bd;'
probeh ex2h-m-bf16-b64-dst                  err 'ex2.approx.ftz.bf16 %bd, %bh;'
probeh ex2h-m-bf16-vf16-src                 err 'ex2.approx.ftz.bf16 %bh, %vfh.y;'
probeh ex2h-m-bf16-vf16-dst                 err 'ex2.approx.ftz.bf16 %vfh.y, %bh;'
probeh ex2h-m-bf16-vb16-src                 ok  'ex2.approx.ftz.bf16 %bh, %vh.y;'
probeh ex2h-m-bf16-vb16-dst                 ok  'ex2.approx.ftz.bf16 %vh.y, %bh;'
probeh ex2h-m-bf16-vb32-src                 err 'ex2.approx.ftz.bf16 %bh, %vb.y;'
probeh ex2h-m-bf16-vb32-dst                 err 'ex2.approx.ftz.bf16 %vb.y, %bh;'
probeh ex2h-m-bf16-vf16x2-src               err 'ex2.approx.ftz.bf16 %bh, %vhx.y;'
probeh ex2h-m-bf16-vf16x2-dst               err 'ex2.approx.ftz.bf16 %vhx.y, %bh;'
probeh ex2h-m-bf16-vb64-src                 err 'ex2.approx.ftz.bf16 %bh, %vd.y;'
probeh ex2h-m-bf16-vb64-dst                 err 'ex2.approx.ftz.bf16 %vd.y, %bh;'
probeh ex2h-m-bf16-vu32-src                 err 'ex2.approx.ftz.bf16 %bh, %w.y;'
probeh ex2h-m-bf16-vu32-dst                 err 'ex2.approx.ftz.bf16 %w.y, %bh;'
probeh ex2h-m-bf16x2-f16-src                err 'ex2.approx.ftz.bf16x2 %br, %fh;'
probeh ex2h-m-bf16x2-f16-dst                err 'ex2.approx.ftz.bf16x2 %fh, %br;'
probeh ex2h-m-bf16x2-b16-src                err 'ex2.approx.ftz.bf16x2 %br, %bh;'
probeh ex2h-m-bf16x2-b16-dst                err 'ex2.approx.ftz.bf16x2 %bh, %br;'
probeh ex2h-m-bf16x2-u16-src                err 'ex2.approx.ftz.bf16x2 %br, %h;'
probeh ex2h-m-bf16x2-u16-dst                err 'ex2.approx.ftz.bf16x2 %h, %br;'
probeh ex2h-m-bf16x2-b32-src                ok  'ex2.approx.ftz.bf16x2 %br, %br;'
probeh ex2h-m-bf16x2-b32-dst                ok  'ex2.approx.ftz.bf16x2 %br, %br;'
probeh ex2h-m-bf16x2-f16x2-src              err 'ex2.approx.ftz.bf16x2 %br, %hx;'
probeh ex2h-m-bf16x2-f16x2-dst              err 'ex2.approx.ftz.bf16x2 %hx, %br;'
probeh ex2h-m-bf16x2-b64-src                err 'ex2.approx.ftz.bf16x2 %br, %bd;'
probeh ex2h-m-bf16x2-b64-dst                err 'ex2.approx.ftz.bf16x2 %bd, %br;'
probeh ex2h-m-bf16x2-vf16-src               err 'ex2.approx.ftz.bf16x2 %br, %vfh.y;'
probeh ex2h-m-bf16x2-vf16-dst               err 'ex2.approx.ftz.bf16x2 %vfh.y, %br;'
probeh ex2h-m-bf16x2-vb16-src               err 'ex2.approx.ftz.bf16x2 %br, %vh.y;'
probeh ex2h-m-bf16x2-vb16-dst               err 'ex2.approx.ftz.bf16x2 %vh.y, %br;'
probeh ex2h-m-bf16x2-vb32-src               ok  'ex2.approx.ftz.bf16x2 %br, %vb.y;'
probeh ex2h-m-bf16x2-vb32-dst               ok  'ex2.approx.ftz.bf16x2 %vb.y, %br;'
probeh ex2h-m-bf16x2-vf16x2-src             err 'ex2.approx.ftz.bf16x2 %br, %vhx.y;'
probeh ex2h-m-bf16x2-vf16x2-dst             err 'ex2.approx.ftz.bf16x2 %vhx.y, %br;'
probeh ex2h-m-bf16x2-vb64-src               err 'ex2.approx.ftz.bf16x2 %br, %vd.y;'
probeh ex2h-m-bf16x2-vb64-dst               err 'ex2.approx.ftz.bf16x2 %vd.y, %br;'
probeh ex2h-m-bf16x2-vu32-src               err 'ex2.approx.ftz.bf16x2 %br, %w.y;'
probeh ex2h-m-bf16x2-vu32-dst               err 'ex2.approx.ftz.bf16x2 %w.y, %br;'

## tanh (9.7.3.22); examples in Tests/Instructions/Tanh.lean

probe tanh-approx                        ok  'tanh.approx.f32 %f, %f;'
# STRICTER: the syntax of the section has `.approx` before the type
probe tanh-type-first                    ok  'tanh.f32.approx %f, %f;'
# STRICTER: the syntax of the section has `.approx` once
probe tanh-approx-twice                  ok  'tanh.approx.approx.f32 %f, %f;'
probe tanh-ftz                           err  'tanh.approx.ftz.f32 %f, %f;'
probe tanh-ftz-first                     err  'tanh.ftz.approx.f32 %f, %f;'
probe tanh-no-approx                     err 'tanh.f32 %f, %f;'
probe tanh-rn                            err 'tanh.rn.f32 %f, %f;'
probe tanh-approx-rn                     err 'tanh.approx.rn.f32 %f, %f;'
probe tanh-sat                           err 'tanh.approx.sat.f32 %f, %f;'
probe tanh-relu                          err 'tanh.approx.relu.f32 %f, %f;'
probe tanh-full                          err 'tanh.full.f32 %f, %f;'
probe tanh-cc                            err 'tanh.approx.cc.f32 %f, %f;'
probe tanh-satfinite                     err 'tanh.approx.satfinite.f32 %f, %f;'
probe tanh-f64                           err 'tanh.approx.f64 %fd, %fd;'
probe tanh-f32x2                         err 'tanh.approx.f32x2 %bd, %bd;'
probe tanh-integer-type                  err 'tanh.approx.u32 %r, %r;'
probe tanh-bits-type                     err 'tanh.approx.b32 %br, %br;'
probe tanh-type-twice                    err 'tanh.approx.f32.f32 %f, %f;'
probe tanh-single-and-half               err 'tanh.approx.f32.f16 %f, %f;'
# half-precision `tanh` (9.7.4.9), an instruction of its own (`Tests/Instructions/TanhHalf.lean`)
probe tanh-f16                           ok  'tanh.approx.f16 %fh, %fh;'
probe tanh-f16x2                         ok  'tanh.approx.f16x2 %hx, %hx;'
probe tanh-bf16                          ok  'tanh.approx.bf16 %bh, %bh;'
probe tanh-bf16x2                        ok  'tanh.approx.bf16x2 %br, %br;'
probe tanh-bits-registers                ok  'tanh.approx.f32 %br, %br;'
probe tanh-bits-source                   ok  'tanh.approx.f32 %f, %br;'
probe tanh-integer-destination           err 'tanh.approx.f32 %r, %f;'
probe tanh-integer-source                err 'tanh.approx.f32 %f, %r;'
probe tanh-signed-source                 err 'tanh.approx.f32 %f, %s;'
probe tanh-double-source                 err 'tanh.approx.f32 %f, %fd;'
probe tanh-double-destination            err 'tanh.approx.f32 %fd, %f;'
probe tanh-wide-bits-destination         err 'tanh.approx.f32 %bd, %f;'
probe tanh-narrow-bits-source            err 'tanh.approx.f32 %f, %bh;'
probe tanh-constant                      ok  'tanh.approx.f32 %f, 0.5;'
probe tanh-negative-constant             ok  'tanh.approx.f32 %f, -2.0;'
probe tanh-hex-constant                  ok  'tanh.approx.f32 %f, 0f3f000000;'
probe tanh-double-constant               ok  'tanh.approx.f32 %f, 0d3fe0000000000000;'
probe tanh-integer-constant              err 'tanh.approx.f32 %f, 2;'
probe tanh-hex-integer-constant          err 'tanh.approx.f32 %f, 0x3f000000;'
probe tanh-component-source              ok  'tanh.approx.f32 %f, %vf.x;'
probe tanh-component-destination         ok  'tanh.approx.f32 %vf.y, %f;'
probe tanh-component-destination-v4      ok  'tanh.approx.f32 %vf.w, %f;'
probe tanh-bits-component-destination    ok  'tanh.approx.f32 %vb.y, %br;'
probe tanh-components                    ok  'tanh.approx.f32 %vf.x, %vf.y;'
# DEVICE: D1. Every guarded write to a component of a vector register is refused (`scripts/probes/tanh.py` records what the device does).
probe tanh-component-destination-guard   ok  '@%p tanh.approx.f32 %vf.y, %f;'
# DEVICE: D1. The first component is refused with the others (`Sem.guardSafe`).
probe tanh-component-destination-guard-first ok '@!%p tanh.approx.f32 %vf.x, %f;'
probe tanh-vector                        err 'tanh.approx.f32 %f, %vf;'
probe tanh-bucket                        err 'tanh.approx.f32 _, %f;'
probe tanh-special-register              err 'tanh.approx.f32 %f, %laneid;'
probe tanh-special-bits-register         err 'tanh.approx.f32 %f, %envreg0;'
probe tanh-one-operand                   err 'tanh.approx.f32 %f;'
probe tanh-three-operands                err 'tanh.approx.f32 %f, %f, %f;'
probe tanh-address-operand               err 'tanh.approx.f32 %f, [g];'
probe tanh-variable                      err 'tanh.approx.f32 %f, g;'
probe tanh-variable-offset               err 'tanh.approx.f32 %f, g+4;'
probe tanh-not-predicate                 err 'tanh.approx.f32 %f, !%p;'
# STRICTER: the name of a device function as a source; the spec has it in `call` and `mov` (6.4.4)
probe tanh-function                      ok  'tanh.approx.f32 %f, inc;'
# STRICTER: the name of the kernel
probe tanh-kernel                        ok  'tanh.approx.f32 %f, k;'
# STRICTER: `.pred` as a modifier, which the syntax does not have
probe tanh-pred-modifier                 ok  'tanh.approx.pred.f32 %f, %f;'
# STRICTER
probe tanh-pred-after-type               ok  'tanh.approx.f32.pred %f, %f;'
probe tanh-guard                         ok  '@%p tanh.approx.f32 %f, %f;'
probe tanh-negated-guard                 ok  '@!%p tanh.approx.f32 %f, %f;'

## mul, floating point (9.7.3.5)

# without a rounding modifier: its product may be fused with a later addition
probe mul-f32                            ok  'mul.f32 %f, %f, %f;'
probe mul-f64                            ok  'mul.f64 %fd, %fd, %fd;'
probe mul-rn                             ok  'mul.rn.f32 %f, %f, %f;'
probe mul-rz                             ok  'mul.rz.f32 %f, %f, %f;'
probe mul-rm                             ok  'mul.rm.f32 %f, %f, %f;'
probe mul-rp                             ok  'mul.rp.f32 %f, %f, %f;'
# STRICTER: the rounding modifier after the type; the syntax has the modifiers before it, in
# the order .rnd, .ftz, .sat
probe mul-modifier-order                 ok  'mul.f32.rn %f, %f, %f;'
probe mul-ftz                            ok  'mul.ftz.f32 %f, %f, %f;'
probe mul-sat                            ok  'mul.sat.f32 %f, %f, %f;'
probe mul-modifiers                      ok  'mul.rz.ftz.sat.f32 %f, %f, %f;'
probe mul-rounded-f64                    ok  'mul.rm.f64 %fd, %fd, %fd;'
probe mul-f64-ftz                        err 'mul.ftz.f64 %fd, %fd, %fd;'
probe mul-f64-sat                        err 'mul.rn.sat.f64 %fd, %fd, %fd;'
probe mul-bits-register                  ok  'mul.rn.f32 %br, %br, %br;'
probe mul-bits-and-float                 ok  'mul.f32 %f, %br, %f;'
probe mul-integer-register               err 'mul.rn.f32 %r, %r, %r;'
probe mul-double-register                err 'mul.rn.f32 %f, %fd, %f;'
probe mul-constant                       ok  'mul.rn.f32 %f, %f, 0f3f800000;'
probe mul-decimal-constant               ok  'mul.f32 %f, %f, 1.5;'
probe mul-double-constant                ok  'mul.rn.f32 %f, %f, 0d3ff8000000000000;'
probe mul-integer-constant               err 'mul.rn.f32 %f, %f, 2;'
probe mul-constants                      ok  'mul.rn.f32 %f, 1.5, 2.5;'
# STRICTER: a single-precision constant where a double is expected
probe mul-single-constant-f64            ok  'mul.rn.f64 %fd, %fd, 0f3f800000;'
probe mul-component-source               ok  'mul.f32 %f, %vb.x, %vb.y;'
probe mul-component-destination          ok  'mul.f32 %vb.x, %f, %f;'
probe mul-vector                         err 'mul.f32 %f, %vb, %f;'
probe mul-special-register               err 'mul.rn.f32 %f, %f, %laneid;'
probe mul-bucket                         err 'mul.rn.f32 _, %f, %f;'
probe mul-rounding-twice                 err 'mul.rn.rn.f32 %f, %f, %f;'
probe mul-two-roundings                  err 'mul.rn.rz.f32 %f, %f, %f;'
probe mul-ftz-twice                      err 'mul.ftz.ftz.f32 %f, %f, %f;'
# STRICTER: the syntax of the spec has `.sat` once
probe mul-sat-twice                      ok  'mul.sat.sat.f32 %f, %f, %f;'
probe mul-guard                          ok  '@%p mul.f32 %f, %f, %f;'
probe mul-two-operands                   err 'mul.rn.f32 %f, %f;'
# modifiers a floating-point `mul` does not have: those of the integer one, and others
probe mul-hi-float                       err 'mul.hi.f32 %f, %f, %f;'
probe mul-wide-float                     err 'mul.wide.f64 %fd, %fd, %fd;'
probe mul-cc                             err 'mul.cc.f32 %f, %f, %f;'
probe mul-satfinite                      err 'mul.rn.satfinite.f32 %f, %f, %f;'
probe mul-approx                         err 'mul.approx.f32 %f, %f, %f;'
probe mul-predicate                      err 'mul.rn.f32 %f, %f, %p;'
probe mul-f32x2                          ok  'mul.rn.f32x2 %bd, %bd, %bd;'
probe mul-f32x2-ftz                      ok  'mul.ftz.f32x2 %bd, %bd, %bd;'
probe mul-f32x2-sat                      err 'mul.rn.sat.f32x2 %bd, %bd, %bd;'
probe mul-f32x2-component                ok  'mul.f32x2 %vd.x, %vd.y, %bd;'
probe mul-f32x2-narrow                   err 'mul.f32x2 %bd, %br, %bd;'
probe mul-f32x2-constant                 err 'mul.f32x2 %bd, %bd, 1.0;'
# integer `mul` (`Tests/Instructions/MulInt.lean`)
probe mul-lo                             ok  'mul.lo.u32 %r, %r, %r2;'
# integer `mul`
probe mul-wide                           ok  'mul.wide.u32 %d, %r, %r2;'
# half-precision `mul` (`Tests/Instructions/MulHalf.lean`)
probe mul-f16                            ok  'mul.f16 %fh, %fh, %fh;'
probe mulf-component-destination-second  ok  'mul.rz.ftz.f32 %vb.y, %f, %f;'
probe mulf-v4-component-destination      ok  'mul.rp.f32 %vf.w, %vf.z, %f;'
probe mulf-f64-component-destination     ok  'mul.rm.f64 %vd.y, %fd, %fd;'
# DEVICE: under a guard that does not hold the device writes the first component into the
# second (D1)
probe mulf-component-destination-guard   ok  '@%p mul.rn.f32 %vb.y, %f, %f;'
# DEVICE: refused with the others (D1)
probe mulf-component-destination-guard-first ok '@!%p mul.rn.f32 %vb.x, %f, %f;'
# DEVICE: (D1)
probe mulf-f64-component-guard           ok  '@%p mul.f64 %vd.y, %fd, %fd;'
# DEVICE: `.sat` does not clamp a result written to a component (D2)
probe mulf-sat-component                 ok  'mul.rn.sat.f32 %vb.y, %f, %f;'
# DEVICE: (D2)
probe mulf-sat-component-unrounded       ok  'mul.ftz.sat.f32 %vb.x, %f, %f;'
probe mulf-sat-component-source          ok  'mul.rn.sat.f32 %f, %vb.x, %vb.y;'
probe mulf-f32x2-rz                      ok  'mul.rz.f32x2 %bd, %bd, %bd;'
probe mulf-f32x2-rm-ftz                  ok  'mul.rm.ftz.f32x2 %bd, %bd, %bd;'
probe mulf-f32x2-rp                      ok  'mul.rp.f32x2 %bd, %bd, %bd;'
probe mulf-f32x2-unrounded               ok  'mul.f32x2 %bd, %bd, %bd;'
# STRICTER
probe mulf-f32x2-modifier-order          ok  'mul.f32x2.rn %bd, %bd, %bd;'
# STRICTER
probe mulf-sat-after-type                ok  'mul.rn.f32.sat %f, %f, %f;'
# STRICTER
probe mulf-ftz-after-type                ok  'mul.f32.ftz %f, %f, %f;'
# STRICTER
probe mulf-f64-rounding-after-type       ok  'mul.f64.rz %fd, %fd, %fd;'
# STRICTER: the rounding modifier after .ftz
probe mulf-ftz-before-rounding           ok  'mul.ftz.rn.f32 %f, %f, %f;'
# STRICTER: the rounding modifier after .sat
probe mulf-sat-before-rounding           ok  'mul.sat.rz.f32 %f, %f, %f;'
# STRICTER
probe mulf-f32x2-ftz-before-rounding     ok  'mul.ftz.rm.f32x2 %bd, %bd, %bd;'
# STRICTER: .ftz after .sat
probe mulf-sat-before-ftz                ok  'mul.rn.sat.ftz.f32 %f, %f, %f;'
probe mulf-f64-ftz-after-type            err 'mul.rn.f64.ftz %fd, %fd, %fd;'
# STRICTER: the order of the syntax reversed
probe mulf-reversed                      ok  'mul.f32.sat.ftz.rn %f, %f, %f;'
# STRICTER
probe mulf-f32x2-reversed                ok  'mul.f32x2.ftz.rz %bd, %bd, %bd;'
probe mulf-f32x2-guard                   ok  '@%p mul.rn.f32x2 %bd, %bd, %bd;'
probe mulf-f32x2-component-destination   ok  'mul.rz.f32x2 %vd.y, %bd, %bd;'
# DEVICE: (D1)
probe mulf-f32x2-component-guard         ok  '@%p mul.rn.f32x2 %vd.y, %bd, %bd;'
probe mulf-f32x2-u64-register            err 'mul.rn.f32x2 %bd, %bd, %d;'
probe mulf-f32x2-f32-register            err 'mul.rn.f32x2 %bd, %f, %bd;'
probe mulf-f32x2-double-constant         err 'mul.rn.f32x2 %bd, %bd, 0d3ff0000000000000;'
probe mulf-f32x2-rounding-twice          err 'mul.rn.rz.f32x2 %bd, %bd, %bd;'
probe mulf-f32x2-ftz-twice               err 'mul.rn.ftz.ftz.f32x2 %bd, %bd, %bd;'
probe mulf-f32x2-cc                      err 'mul.rn.cc.f32x2 %bd, %bd, %bd;'
probe mulf-f32x2-bucket                  err 'mul.rn.f32x2 _, %bd, %bd;'
probe mulf-f32x2-two-operands            err 'mul.rn.f32x2 %bd, %bd;'
# STRICTER: a single-precision constant where a double is expected; the device reads its 32
# bits extended with zeros (scripts/probes/mul-float.py)
probe mulf-single-constant-f64-unrounded ok  'mul.f64 %fd, 0f3f800000, %fd;'
probe mulf-f64-double-constant           ok  'mul.rz.f64 %fd, %fd, 0d3ff0000000000000;'
probe mulf-f64-decimal-constant          ok  'mul.f64 %fd, 1.5, %fd;'
probe mulf-f64-bits-register             ok  'mul.rn.f64 %bd, %bd, %bd;'
# STRICTER: the name of a device function or of the kernel as a source (6.4.4: a function
# name is an operand of call and mov)
probe mulf-function                      ok  'mul.rn.f32 %f, %f, inc;'
# STRICTER
probe mulf-kernel                        ok  'mul.f64 %fd, k, %fd;'
# STRICTER
probe mulf-f32x2-function                ok  'mul.rn.f32x2 %bd, %bd, inc;'
# STRICTER: `.pred` as a modifier, which the syntax of 9.7.3.5 does not have
probe mulf-pred-modifier                 ok  'mul.rn.pred.f32 %f, %f, %f;'
# STRICTER
probe mulf-f32x2-pred-modifier           ok  'mul.f32x2.pred %bd, %bd, %bd;'
# two types: no `mul` of the spec has two (mixed-precision `mul` has three)
probe mulf-two-types                     err 'mul.f32.f32 %f, %f, %f;'
probe mulf-bits-type                     err 'mul.rn.b32.f32 %f, %f, %f;'
probe mulf-half-and-single               err 'mul.f16.f32 %f, %f, %f;'
probe mulf-f64-and-f32x2                 err 'mul.f64.f32x2 %fd, %fd, %fd;'

## mul: half precision (9.7.4.3); examples in Tests/Instructions/MulHalf.lean
probe mulh-bits-register                 ok  'mul.f16 %bh, %bh, %bh;'
probe mulh-bits-destination              ok  'mul.f16 %bh, %fh, %fh;'
probe mulh-rn                            ok  'mul.rn.f16 %fh, %fh, %fh;'
probe mulh-modifiers                     ok  'mul.rn.ftz.sat.f16 %fh, %fh, %fh;'
# `.rn` is the only rounding mode
probe mulh-rz                            err 'mul.rz.f16 %fh, %fh, %fh;'
probe mulh-rm                            err 'mul.rm.ftz.f16 %fh, %fh, %fh;'
probe mulh-rp-bf16x2                     err 'mul.rp.bf16x2 %br, %br, %br;'
probe mulh-single-register               err 'mul.f16 %fh, %fh, %f;'
probe mulh-single-destination            err 'mul.f16 %f, %fh, %fh;'
probe mulh-u16-register                  err 'mul.f16 %fh, %h, %fh;'
probe mulh-s16-register                  err 'mul.f16 %fh, %sh, %fh;'
probe mulh-b32-register                  err 'mul.f16 %fh, %br, %fh;'
# no constant of any kind is an operand of the four types
probe mulh-constant                      err 'mul.f16 %fh, %fh, 1.0;'
probe mulh-constant-single               err 'mul.f16 %fh, %fh, 0f3f800000;'
probe mulh-constant-double               err 'mul.f16 %fh, 0d3ff0000000000000, %fh;'
probe mulh-constant-hex                  err 'mul.f16 %fh, %fh, 0x3c00;'
probe mulh-constant-integer              err 'mul.f16 %fh, %fh, 1;'
probe mulh-component-source              ok  'mul.f16 %fh, %vh.x, %vh.y;'
probe mulh-component-destination         ok  'mul.f16 %vh.x, %fh, %fh;'
probe mulh-component-destination-rounded ok  'mul.rn.ftz.f16 %vh.y, %fh, %fh;'
# DEVICE: under a guard that does not hold the device writes the first component into the
# second (D1); the first is refused with the others
probe mulh-component-destination-guard   ok  '@%p mul.f16 %vh.y, %fh, %fh;'
# DEVICE (D1)
probe mulh-component-destination-guard-first ok '@!%p mul.rn.f16 %vh.x, %fh, %fh;'
# DEVICE: `.sat` does not clamp a result written to a component (D2)
probe mulh-sat-component                 ok  'mul.sat.f16 %vh.y, %fh, %fh;'
# DEVICE (D2)
probe mulh-sat-component-rounded         ok  'mul.rn.ftz.sat.f16 %vh.x, %fh, %fh;'
probe mulh-sat-component-source          ok  'mul.sat.f16 %fh, %vh.x, %vh.y;'
probe mulh-wide-component                err 'mul.f16 %fh, %vb.x, %fh;'
probe mulh-special-register              err 'mul.f16 %fh, %fh, %laneid;'
probe mulh-bucket                        err 'mul.f16 _, %fh, %fh;'
probe mulh-cc                            err 'mul.cc.f16 %fh, %fh, %fh;'
probe mulh-satfinite                     err 'mul.rn.satfinite.f16 %fh, %fh, %fh;'
# modifiers a half-precision `mul` does not have: the modes of integer `mul`, `.approx`
probe mulh-hi                            err 'mul.hi.f16 %fh, %fh, %fh;'
probe mulh-lo-packed                     err 'mul.lo.f16x2 %br, %br, %br;'
probe mulh-wide                          err 'mul.wide.bf16 %bh, %bh, %bh;'
probe mulh-approx                        err 'mul.approx.f16 %fh, %fh, %fh;'
probe mulh-satfinite-bf16x2              err 'mul.satfinite.bf16x2 %br, %br, %br;'
# STRICTER: the syntax of the spec has `.sat` once
probe mulh-sat-twice                     ok  'mul.sat.sat.f16 %fh, %fh, %fh;'
# STRICTER
probe mulh-f16x2-sat-twice               ok  'mul.rn.sat.sat.f16x2 %br, %br, %br;'
probe mulh-ftz-twice                     err 'mul.ftz.ftz.f16x2 %br, %br, %br;'
probe mulh-rn-twice                      err 'mul.rn.rn.f16x2 %br, %br, %br;'
# STRICTER: the syntax of the spec has `{.rnd}{.ftz}{.sat}` before the type, in that order
probe mulh-modifier-order                ok  'mul.sat.ftz.f16x2.rn %br, %br, %br;'
# STRICTER
probe mulh-rn-after-type                 ok  'mul.f16.rn %fh, %fh, %fh;'
# STRICTER
probe mulh-sat-after-type                ok  'mul.rn.f16x2.sat %br, %br, %br;'
# STRICTER
probe mulh-ftz-before-rounding           ok  'mul.ftz.rn.f16 %fh, %fh, %fh;'
# STRICTER
probe mulh-sat-before-rounding           ok  'mul.sat.rn.f16x2 %br, %br, %br;'
# STRICTER
probe mulh-sat-before-ftz                ok  'mul.sat.ftz.f16 %fh, %fh, %fh;'
# STRICTER
probe mulh-reversed                      ok  'mul.f16.sat.ftz.rn %fh, %fh, %fh;'
# STRICTER
probe mulh-bf16-rn-after-type            ok  'mul.bf16.rn %bh, %bh, %bh;'
# STRICTER
probe mulh-bf16x2-rn-after-type          ok  'mul.bf16x2.rn %br, %br, %br;'
# STRICTER: `.pred` as a modifier, which the syntax does not have
probe mulh-pred-modifier                 ok  'mul.rn.pred.f16 %fh, %fh, %fh;'
# STRICTER
probe mulh-bf16x2-pred-modifier          ok  'mul.bf16x2.pred %br, %br, %br;'
# two types: no `mul` of the spec has two (mixed-precision `mul` has three)
probe mulh-two-half-types                err 'mul.bf16.f16 %bh, %bh, %bh;'
probe mulh-type-twice                    err 'mul.f16.f16 %fh, %fh, %fh;'
probe mulh-half-and-bits                 err 'mul.f16x2.b32 %br, %br, %br;'
# STRICTER: the name of a device function or of the kernel as a source; the spec has a
# function name as an operand of `call` and `mov` only (6.4.4)
probe mulh-function                      ok  'mul.f16 %fh, %fh, inc;'
# STRICTER
probe mulh-kernel                        ok  'mul.bf16 %bh, k, %bh;'
# STRICTER
probe mulh-f16x2-function                ok  'mul.rn.f16x2 %br, inc, %br;'
probe mulh-guard                         ok  '@%p mul.f16x2 %br, %br, %br;'
probe mulh-f16x2                         ok  'mul.f16x2 %br, %br, %br;'
probe mulh-f16x2-modifiers               ok  'mul.rn.ftz.sat.f16x2 %br, %br, %br;'
# STRICTER: the operands of `.f16x2` "have `.b32` type" (9.7.4.3); ptxas takes an `.f16x2`
# register too (as for half-precision `add`; the pilot accepted it)
probe mulh-f16x2-register                ok  'mul.f16x2 %hx, %hx, %hx;'
# STRICTER
probe mulh-f16x2-register-mixed          ok  'mul.f16x2 %br, %hx, %br;'
# STRICTER
probe mulh-f16x2-register-destination    ok  'mul.f16x2 %hx, %br, %br;'
probe mulh-f16x2-half-register           err 'mul.f16x2 %br, %fh, %br;'
probe mulh-f16x2-single-register         err 'mul.f16x2 %br, %f, %br;'
probe mulh-f16x2-u32-register            err 'mul.f16x2 %br, %r, %br;'
probe mulh-f16x2-u32-destination         err 'mul.f16x2 %r, %br, %br;'
probe mulh-f16x2-wide                    err 'mul.f16x2 %br, %bd, %br;'
probe mulh-f16x2-wide-destination        err 'mul.f16x2 %bd, %br, %br;'
probe mulh-f16x2-narrow                  err 'mul.f16x2 %br, %bh, %br;'
probe mulh-f16x2-constant                err 'mul.f16x2 %br, %br, 1;'
probe mulh-f16x2-constant-single         err 'mul.f16x2 %br, %br, 0f3f800000;'
probe mulh-f16x2-constant-double         err 'mul.f16x2 %br, 0d3ff0000000000000, %br;'
probe mulh-f16x2-constant-decimal        err 'mul.f16x2 %br, %br, 1.0;'
probe mulh-f16x2-constant-hex            err 'mul.f16x2 %br, %br, 0x3c003c00;'
probe mulh-f16x2-rz                      err 'mul.rz.f16x2 %br, %br, %br;'
probe mulh-f16x2-bucket                  err 'mul.f16x2 _, %br, %br;'
probe mulh-f16x2-special-register        err 'mul.f16x2 %br, %br, %laneid;'
probe mulh-f16x2-cc                      err 'mul.cc.f16x2 %br, %br, %br;'
probe mulh-f16x2-component               ok  'mul.f16x2 %br, %vb.x, %br;'
probe mulh-f16x2-integer-component       err 'mul.f16x2 %br, %w.x, %br;'
probe mulh-f16x2-component-destination   ok  'mul.f16x2 %vb.x, %br, %br;'
probe mulh-f16x2-ftz-component-destination ok 'mul.rn.ftz.f16x2 %vb.y, %br, %br;'
# DEVICE (D1)
probe mulh-f16x2-component-guard         ok  '@%p mul.f16x2 %vb.y, %br, %br;'
# DEVICE (D2)
probe mulh-f16x2-sat-component           ok  'mul.sat.f16x2 %vb.x, %br, %br;'
probe mulh-f16-packed-register           err 'mul.f16 %fh, %hx, %fh;'
probe mulh-bf16                          ok  'mul.bf16 %bh, %bh, %bh;'
probe mulh-bf16-f16-register             err 'mul.bf16 %bh, %fh, %bh;'
probe mulh-bf16-f16-destination          err 'mul.bf16 %fh, %bh, %bh;'
probe mulh-bf16-u16-register             err 'mul.bf16 %bh, %h, %bh;'
probe mulh-bf16-sat                      err 'mul.rn.sat.bf16 %bh, %bh, %bh;'
probe mulh-bf16-ftz                      err 'mul.rn.ftz.bf16 %bh, %bh, %bh;'
probe mulh-bf16-rz                       err 'mul.rz.bf16 %bh, %bh, %bh;'
probe mulh-bf16-constant                 err 'mul.bf16 %bh, %bh, 0x3f80;'
probe mulh-bf16-constant-single          err 'mul.bf16 %bh, %bh, 0f3f800000;'
probe mulh-bf16-constant-double          err 'mul.bf16 %bh, 0d3ff0000000000000, %bh;'
probe mulh-bf16-constant-decimal         err 'mul.bf16 %bh, %bh, 1.0;'
probe mulh-bf16-constant-integer         err 'mul.bf16 %bh, %bh, 1;'
probe mulh-bf16-packed-register          err 'mul.bf16 %bh, %hx, %bh;'
probe mulh-bf16-wide                     err 'mul.bf16 %bh, %br, %bh;'
probe mulh-bf16-component-destination    ok  'mul.bf16 %vh.x, %bh, %bh;'
# DEVICE (D1)
probe mulh-bf16-component-guard          ok  '@%p mul.bf16 %vh.y, %bh, %bh;'
probe mulh-bf16x2                        ok  'mul.rn.bf16x2 %br, %br, %br;'
probe mulh-bf16x2-wide                   err 'mul.bf16x2 %br, %bd, %br;'
probe mulh-bf16x2-wide-component         err 'mul.bf16x2 %br, %vd.x, %br;'
probe mulh-bf16x2-u32-register           err 'mul.bf16x2 %br, %r, %br;'
probe mulh-bf16x2-sat                    err 'mul.sat.bf16x2 %br, %br, %br;'
probe mulh-bf16x2-constant               err 'mul.bf16x2 %br, %br, 0x3f803f80;'
probe mulh-bf16x2-constant-single        err 'mul.bf16x2 %br, %br, 0f3f800000;'
probe mulh-bf16x2-constant-double        err 'mul.bf16x2 %br, 0d3ff0000000000000, %br;'
probe mulh-bf16x2-constant-decimal       err 'mul.bf16x2 %br, %br, 1.0;'
probe mulh-bf16x2-constant-integer       err 'mul.bf16x2 %br, %br, 1;'
probe mulh-bf16x2-half-register          err 'mul.bf16x2 %br, %fh, %br;'
# a `.bf16x2` operand is a `.b32` register only
probe mulh-bf16x2-packed-register        err 'mul.bf16x2 %br, %hx, %br;'
probe mulh-bf16x2-packed-destination     err 'mul.bf16x2 %hx, %br, %br;'
probe mulh-bf16x2-component-destination  ok  'mul.rn.bf16x2 %vb.y, %br, %br;'
# The declared type of each operand against the instruction type, for a register and for
# a component of a `.v2` register of each element type, as the second source and as the
# destination (as for half-precision `add`). The section allows `.f16` and `.b16` for `.f16`,
# `.b32` for `.f16x2`, `.b16` for `.bf16`, `.b32` for `.bf16x2`; there is no `.bf16` or
# `.bf16x2` register type.
probeh mulh-m-f16-f16-src                 ok  'mul.f16 %fh, %fh, %fh;'
probeh mulh-m-f16-f16-dst                 ok  'mul.f16 %fh, %fh, %fh;'
probeh mulh-m-f16-b16-src                 ok  'mul.f16 %fh, %fh, %bh;'
probeh mulh-m-f16-b16-dst                 ok  'mul.f16 %bh, %fh, %fh;'
probeh mulh-m-f16-u16-src                 err 'mul.f16 %fh, %fh, %h;'
probeh mulh-m-f16-u16-dst                 err 'mul.f16 %h, %fh, %fh;'
probeh mulh-m-f16-b32-src                 err 'mul.f16 %fh, %fh, %br;'
probeh mulh-m-f16-b32-dst                 err 'mul.f16 %br, %fh, %fh;'
probeh mulh-m-f16-f16x2-src               err 'mul.f16 %fh, %fh, %hx;'
probeh mulh-m-f16-f16x2-dst               err 'mul.f16 %hx, %fh, %fh;'
probeh mulh-m-f16-b64-src                 err 'mul.f16 %fh, %fh, %bd;'
probeh mulh-m-f16-b64-dst                 err 'mul.f16 %bd, %fh, %fh;'
probeh mulh-m-f16-vf16-src                ok  'mul.f16 %fh, %fh, %vfh.y;'
probeh mulh-m-f16-vf16-dst                ok  'mul.f16 %vfh.y, %fh, %fh;'
probeh mulh-m-f16-vb16-src                ok  'mul.f16 %fh, %fh, %vh.y;'
probeh mulh-m-f16-vb16-dst                ok  'mul.f16 %vh.y, %fh, %fh;'
probeh mulh-m-f16-vb32-src                err 'mul.f16 %fh, %fh, %vb.y;'
probeh mulh-m-f16-vb32-dst                err 'mul.f16 %vb.y, %fh, %fh;'
probeh mulh-m-f16-vf16x2-src              err 'mul.f16 %fh, %fh, %vhx.y;'
probeh mulh-m-f16-vf16x2-dst              err 'mul.f16 %vhx.y, %fh, %fh;'
probeh mulh-m-f16-vb64-src                err 'mul.f16 %fh, %fh, %vd.y;'
probeh mulh-m-f16-vb64-dst                err 'mul.f16 %vd.y, %fh, %fh;'
probeh mulh-m-f16-vu32-src                err 'mul.f16 %fh, %fh, %w.y;'
probeh mulh-m-f16-vu32-dst                err 'mul.f16 %w.y, %fh, %fh;'
probeh mulh-m-f16x2-f16-src               err 'mul.f16x2 %br, %br, %fh;'
probeh mulh-m-f16x2-f16-dst               err 'mul.f16x2 %fh, %br, %br;'
probeh mulh-m-f16x2-b16-src               err 'mul.f16x2 %br, %br, %bh;'
probeh mulh-m-f16x2-b16-dst               err 'mul.f16x2 %bh, %br, %br;'
probeh mulh-m-f16x2-u16-src               err 'mul.f16x2 %br, %br, %h;'
probeh mulh-m-f16x2-u16-dst               err 'mul.f16x2 %h, %br, %br;'
probeh mulh-m-f16x2-b32-src               ok  'mul.f16x2 %br, %br, %br;'
probeh mulh-m-f16x2-b32-dst               ok  'mul.f16x2 %br, %br, %br;'
# STRICTER: not a type the section names for the operands
probeh mulh-m-f16x2-f16x2-src             ok  'mul.f16x2 %br, %br, %hx;'
# STRICTER: not a type the section names for the operands
probeh mulh-m-f16x2-f16x2-dst             ok  'mul.f16x2 %hx, %br, %br;'
probeh mulh-m-f16x2-b64-src               err 'mul.f16x2 %br, %br, %bd;'
probeh mulh-m-f16x2-b64-dst               err 'mul.f16x2 %bd, %br, %br;'
probeh mulh-m-f16x2-vf16-src              err 'mul.f16x2 %br, %br, %vfh.y;'
probeh mulh-m-f16x2-vf16-dst              err 'mul.f16x2 %vfh.y, %br, %br;'
probeh mulh-m-f16x2-vb16-src              err 'mul.f16x2 %br, %br, %vh.y;'
probeh mulh-m-f16x2-vb16-dst              err 'mul.f16x2 %vh.y, %br, %br;'
probeh mulh-m-f16x2-vb32-src              ok  'mul.f16x2 %br, %br, %vb.y;'
probeh mulh-m-f16x2-vb32-dst              ok  'mul.f16x2 %vb.y, %br, %br;'
# STRICTER: not a type the section names for the operands
probeh mulh-m-f16x2-vf16x2-src            ok  'mul.f16x2 %br, %br, %vhx.y;'
# STRICTER: not a type the section names for the operands
probeh mulh-m-f16x2-vf16x2-dst            ok  'mul.f16x2 %vhx.y, %br, %br;'
probeh mulh-m-f16x2-vb64-src              err 'mul.f16x2 %br, %br, %vd.y;'
probeh mulh-m-f16x2-vb64-dst              err 'mul.f16x2 %vd.y, %br, %br;'
probeh mulh-m-f16x2-vu32-src              err 'mul.f16x2 %br, %br, %w.y;'
probeh mulh-m-f16x2-vu32-dst              err 'mul.f16x2 %w.y, %br, %br;'
probeh mulh-m-bf16-f16-src                err 'mul.bf16 %bh, %bh, %fh;'
probeh mulh-m-bf16-f16-dst                err 'mul.bf16 %fh, %bh, %bh;'
probeh mulh-m-bf16-b16-src                ok  'mul.bf16 %bh, %bh, %bh;'
probeh mulh-m-bf16-b16-dst                ok  'mul.bf16 %bh, %bh, %bh;'
probeh mulh-m-bf16-u16-src                err 'mul.bf16 %bh, %bh, %h;'
probeh mulh-m-bf16-u16-dst                err 'mul.bf16 %h, %bh, %bh;'
probeh mulh-m-bf16-b32-src                err 'mul.bf16 %bh, %bh, %br;'
probeh mulh-m-bf16-b32-dst                err 'mul.bf16 %br, %bh, %bh;'
probeh mulh-m-bf16-f16x2-src              err 'mul.bf16 %bh, %bh, %hx;'
probeh mulh-m-bf16-f16x2-dst              err 'mul.bf16 %hx, %bh, %bh;'
probeh mulh-m-bf16-b64-src                err 'mul.bf16 %bh, %bh, %bd;'
probeh mulh-m-bf16-b64-dst                err 'mul.bf16 %bd, %bh, %bh;'
probeh mulh-m-bf16-vf16-src               err 'mul.bf16 %bh, %bh, %vfh.y;'
probeh mulh-m-bf16-vf16-dst               err 'mul.bf16 %vfh.y, %bh, %bh;'
probeh mulh-m-bf16-vb16-src               ok  'mul.bf16 %bh, %bh, %vh.y;'
probeh mulh-m-bf16-vb16-dst               ok  'mul.bf16 %vh.y, %bh, %bh;'
probeh mulh-m-bf16-vb32-src               err 'mul.bf16 %bh, %bh, %vb.y;'
probeh mulh-m-bf16-vb32-dst               err 'mul.bf16 %vb.y, %bh, %bh;'
probeh mulh-m-bf16-vf16x2-src             err 'mul.bf16 %bh, %bh, %vhx.y;'
probeh mulh-m-bf16-vf16x2-dst             err 'mul.bf16 %vhx.y, %bh, %bh;'
probeh mulh-m-bf16-vb64-src               err 'mul.bf16 %bh, %bh, %vd.y;'
probeh mulh-m-bf16-vb64-dst               err 'mul.bf16 %vd.y, %bh, %bh;'
probeh mulh-m-bf16-vu32-src               err 'mul.bf16 %bh, %bh, %w.y;'
probeh mulh-m-bf16-vu32-dst               err 'mul.bf16 %w.y, %bh, %bh;'
probeh mulh-m-bf16x2-f16-src              err 'mul.bf16x2 %br, %br, %fh;'
probeh mulh-m-bf16x2-f16-dst              err 'mul.bf16x2 %fh, %br, %br;'
probeh mulh-m-bf16x2-b16-src              err 'mul.bf16x2 %br, %br, %bh;'
probeh mulh-m-bf16x2-b16-dst              err 'mul.bf16x2 %bh, %br, %br;'
probeh mulh-m-bf16x2-u16-src              err 'mul.bf16x2 %br, %br, %h;'
probeh mulh-m-bf16x2-u16-dst              err 'mul.bf16x2 %h, %br, %br;'
probeh mulh-m-bf16x2-b32-src              ok  'mul.bf16x2 %br, %br, %br;'
probeh mulh-m-bf16x2-b32-dst              ok  'mul.bf16x2 %br, %br, %br;'
probeh mulh-m-bf16x2-f16x2-src            err 'mul.bf16x2 %br, %br, %hx;'
probeh mulh-m-bf16x2-f16x2-dst            err 'mul.bf16x2 %hx, %br, %br;'
probeh mulh-m-bf16x2-b64-src              err 'mul.bf16x2 %br, %br, %bd;'
probeh mulh-m-bf16x2-b64-dst              err 'mul.bf16x2 %bd, %br, %br;'
probeh mulh-m-bf16x2-vf16-src             err 'mul.bf16x2 %br, %br, %vfh.y;'
probeh mulh-m-bf16x2-vf16-dst             err 'mul.bf16x2 %vfh.y, %br, %br;'
probeh mulh-m-bf16x2-vb16-src             err 'mul.bf16x2 %br, %br, %vh.y;'
probeh mulh-m-bf16x2-vb16-dst             err 'mul.bf16x2 %vh.y, %br, %br;'
probeh mulh-m-bf16x2-vb32-src             ok  'mul.bf16x2 %br, %br, %vb.y;'
probeh mulh-m-bf16x2-vb32-dst             ok  'mul.bf16x2 %vb.y, %br, %br;'
probeh mulh-m-bf16x2-vf16x2-src           err 'mul.bf16x2 %br, %br, %vhx.y;'
probeh mulh-m-bf16x2-vf16x2-dst           err 'mul.bf16x2 %vhx.y, %br, %br;'
probeh mulh-m-bf16x2-vb64-src             err 'mul.bf16x2 %br, %br, %vd.y;'
probeh mulh-m-bf16x2-vb64-dst             err 'mul.bf16x2 %vd.y, %br, %br;'
probeh mulh-m-bf16x2-vu32-src             err 'mul.bf16x2 %br, %br, %w.y;'
probeh mulh-m-bf16x2-vu32-dst             err 'mul.bf16x2 %w.y, %br, %br;'
# TARGET: half-precision arithmetic needs sm_53 ("f16 arithemetic and compare
# instructions", as ptxas spells it); an `.f16` register does not
probet mulh-f16-target                   err sm_52 'mul.f16 %bh, %bh, %bh;'
probet mulh-f16x2-target                 err sm_52 'mul.f16x2 %br, %br, %br;'
probet mulh-f16-target-53                ok  sm_53 'mul.f16 %bh, %bh, %bh;'
probet mulh-f16x2-target-53              ok  sm_53 'mul.f16x2 %br, %br, %br;'
probet mulh-f16-register-only            ok  sm_52 'mov.b16 %bh, %fh;'
# TARGET: `mul.bf16` and `mul.bf16x2` are from PTX 7.8 and need sm_90
TARGET=sm_80 probe mulh-bf16-target      err 'mul.bf16 %bh, %bh, %bh;'
TARGET=sm_86 probe mulh-bf16x2-target    err 'mul.bf16x2 %br, %br, %br;'

## mul, mixed precision (9.7.5.4): from PTX 9.4, which this ptxas does not know; examples
## in Tests/Instructions/MulMixed.lean
# NEWER: in the spec from PTX 9.4 (9.7.5.4); the ptxas of CUDA 13.2 does not know it
probe mulm-down-bf16                     err 'mul.rz.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
# NEWER
probe mulm-down-bf16-component           err 'mul.rz.bf16x2.f32x2.f32x2 %vb.y, %vd.x, %vd.y;'
# NEWER
probe mulm-down-bf16-guard               err '@%p mul.rz.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
# NEWER: a guarded write to a component (D1)
probe mulm-down-bf16-guarded-component   err '@%p mul.rz.bf16x2.f32x2.f32x2 %vb.x, %bd, %bd;'
# PART: the section does not say what `.ftz` does here
probe mulm-down-f16                      err 'mul.ftz.rz.f16x2.f32x2.f32x2 %br, %bd, %bd;'
# PART
probe mulm-down-f16-register             err 'mul.ftz.rz.f16x2.f32x2.f32x2 %hx, %bd, %bd;'
# PART: the section gives no rounding for the conversion of `c` nor for the product
probe mulm-convert-bf16                  err 'mul.bf16x2.bf16x2.f16x2 %br, %br, %hx;'
# PART
probe mulm-convert-f16                   err 'mul.f16x2.f16x2.bf16x2 %hx, %hx, %br;'
# PART
probe mulm-convert-f16-bits              err 'mul.f16x2.f16x2.bf16x2 %br, %br, %br;'
probe mulm-convert-bf16-half-register    err 'mul.bf16x2.bf16x2.f16x2 %hx, %br, %hx;'
probe mulm-down-f16-add-order            err 'mul.rz.ftz.f16x2.f32x2.f32x2 %br, %bd, %bd;'
probe mulm-down-f16-no-ftz               err 'mul.rz.f16x2.f32x2.f32x2 %br, %bd, %bd;'
probe mulm-down-f16-rn                   err 'mul.ftz.rn.f16x2.f32x2.f32x2 %br, %bd, %bd;'
probe mulm-down-f16-unrounded            err 'mul.ftz.f16x2.f32x2.f32x2 %br, %bd, %bd;'
probe mulm-down-bf16-ftz                 err 'mul.ftz.rz.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
probe mulm-down-bf16-rn                  err 'mul.rn.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
probe mulm-down-bf16-unrounded           err 'mul.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
probe mulm-down-bf16-sat                 err 'mul.rz.sat.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
probe mulm-down-bf16-satfinite           err 'mul.rz.satfinite.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
probe mulm-down-bf16-order               err 'mul.bf16x2.f32x2.f32x2.rz %br, %bd, %bd;'
probe mulm-down-bf16-rounding-twice      err 'mul.rz.rz.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
probe mulm-down-bf16-pred-modifier       err 'mul.rz.pred.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
probe mulm-down-bf16-approx              err 'mul.approx.rz.bf16x2.f32x2.f32x2 %br, %bd, %bd;'
probe mulm-down-bf16-wide-destination    err 'mul.rz.bf16x2.f32x2.f32x2 %bd, %bd, %bd;'
probe mulm-down-bf16-half-register       err 'mul.rz.bf16x2.f32x2.f32x2 %hx, %bd, %bd;'
probe mulm-down-bf16-narrow-source       err 'mul.rz.bf16x2.f32x2.f32x2 %br, %br, %bd;'
probe mulm-down-bf16-constant            err 'mul.rz.bf16x2.f32x2.f32x2 %br, %bd, 0d3ff0000000000000;'
probe mulm-down-bf16-bucket              err 'mul.rz.bf16x2.f32x2.f32x2 _, %bd, %bd;'
probe mulm-down-bf16-two-operands        err 'mul.rz.bf16x2.f32x2.f32x2 %br, %bd;'
probe mulm-convert-rounded               err 'mul.rn.bf16x2.bf16x2.f16x2 %br, %br, %hx;'
probe mulm-convert-rz                    err 'mul.rz.f16x2.f16x2.bf16x2 %hx, %hx, %br;'
probe mulm-convert-ftz                   err 'mul.ftz.f16x2.f16x2.bf16x2 %hx, %hx, %br;'
probe mulm-convert-swapped               err 'mul.bf16x2.f16x2.bf16x2 %br, %hx, %br;'
probe mulm-convert-same                  err 'mul.f16x2.f16x2.f16x2 %hx, %hx, %hx;'
# the conversion up of mixed-precision `add` (9.7.5.1); `mul` has none
probe mulm-up                            err 'mul.rn.f32x2.f16x2.f32x2 %bd, %br, %bd;'
probe mulm-four-types                    err 'mul.rz.bf16x2.f32x2.f32x2.f32x2 %br, %bd, %bd;'
probe mulm-single-three-types            err 'mul.rn.f32.f32.f32 %f, %f, %f;'
# PART: `mul` on the alternate formats (9.7.6.3), an instruction of its own
probe mulm-alternate-formats             err 'mul.rn.e5m2x4.e4m3x4.e4m3x4 %br, %br, %br;'

## add.cc and addc (9.7.2.1, 9.7.2.2); examples in Tests/Instructions/Addc.lean

probe add-cc                             ok  'add.cc.u32 %r, %r, %r2;'
probe add-cc-u16                         err 'add.cc.u16 %h, %h, %h;'
probe add-cc-sat                         err 'add.cc.sat.s32 %s, %s, %s;'
probe add-cc-float                       err 'add.cc.f32 %f, %f, %f;'
probe add-cc-constant                    ok  'add.cc.u32 %r, %r, 1;'
probe add-cc-constants                   ok  'add.cc.u32 %r, 1, 2;'
probe add-cc-single-register             err 'add.cc.u32 %r, %r, %f;'
probe add-cc-single-destination          err 'add.cc.u32 %f, %r, %r;'
probe add-cc-wide-register               err 'add.cc.u32 %r, %d, %r;'
probe add-cc-signed                      ok  'add.cc.s32 %r, %s, %r;'
probe add-cc-bits                        ok  'add.cc.u32 %r, %br, %r;'
probe add-cc-component                   ok  'add.cc.u32 %v.x, %r, %v.y;'
probe add-cc-bucket                      err 'add.cc.u32 _, %r, %r;'
probe add-cc-special-register            err 'add.cc.u32 %r, %r, %laneid;'
probe add-cc-u64                         ok  'add.cc.u64 %d, %d, %d;'
probe add-cc-u64-narrow                  err 'add.cc.s64 %d, %d, %r;'
probe add-cc-guard                       ok  '@%p add.cc.u32 %r, %r, %r;'
# STRICTER: the syntax of the spec has `.cc` once (9.7.2.1)
probe add-cc-twice                       ok  'add.cc.cc.u32 %r, %r, %r;'
# PART: a guarded write to a component of a vector register (`docs/deviations.md`)
probe add-cc-guard-component             ok  '@%p add.cc.u32 %v.x, %r, %r;'
# STRICTER: the syntax of 9.7.2.1 is `add.cc.type`
probe add-cc-after-type                  ok  'add.u32.cc %r, %r, %r2;'
probe add-cc-after-type-u64              ok  'add.u64.cc %d, %d, %d;'
probe add-cc-s64-negative                ok  'add.cc.s64 %d, %d, -1;'
probe add-cc-u64-constant                ok  'add.cc.u64 %d, %d, 0xffffffffffffffff;'
probe add-cc-no-type                     err 'add.cc %r, %r, %r;'
probe add-cc-two-types                   err 'add.cc.u32.s32 %r, %r, %r;'
probe add-cc-two-operands                err 'add.cc.u32 %r, %r;'
probe add-cc-four-operands               err 'add.cc.u32 %r, %r, %r, %r;'
probe add-cc-rounding                    err 'add.cc.rn.u32 %r, %r, %r;'
probe add-cc-float-constant              err 'add.cc.u32 %r, %r, 1.0;'
probe add-cc-pred                        err 'add.cc.u32 %r, %p, %r;'
probe add-cc-variable                    err 'add.cc.u32 %r, %r, g;'
# STRICTER: the syntax of 9.7.2.1 has no modifier but `.cc` and the type
probe add-cc-pred-modifier               ok  'add.cc.pred.u32 %r, %r, %r;'
# STRICTER: the spec has a function name in call and in mov only (6.4.4), and an address
# as an operand of the memory instructions and of mov (6.4.1)
probe add-cc-variable-offset             ok  'add.cc.u32 %r, %r, g+4;'
probe add-cc-function                    ok  'add.cc.u32 %r, %r, inc;'
probe add-cc-kernel                      ok  'add.cc.u32 %r, k, %r;'
probe addc-u32                           ok  'addc.u32 %r, %r, %r2;'
probe addc-cc                            ok  'addc.cc.u32 %r, %r, %r2;'
# STRICTER: the syntax of 9.7.2.2 is `addc{.cc}.type`
probe addc-cc-after-type                 ok  'addc.u32.cc %r, %r, %r2;'
probe addc-s32                           ok  'addc.s32 %s, %s, %r;'
probe addc-u64                           ok  'addc.u64 %d, %d, %d;'
probe addc-cc-s64                        ok  'addc.cc.s64 %d, %d, %d;'
# STRICTER: the types of `addc` are `.u32`, `.s32`, `.u64` and `.s64` (9.7.2.2)
probe addc-u16                           ok  'addc.u16 %h, %h, %h;'
probe addc-b32                           err 'addc.b32 %br, %br, %br;'
probe addc-f32                           err 'addc.f32 %f, %f, %f;'
# STRICTER: the spec has no saturation for `addc` (9.7.2.2)
probe addc-sat                           ok  'addc.sat.s32 %s, %s, %s;'
# STRICTER: the syntax of the spec has `.cc` once (9.7.2.2)
probe addc-cc-twice                      ok  'addc.cc.cc.u32 %r, %r, %r;'
probe addc-no-type                       err 'addc %r, %r, %r;'
probe addc-two-types                     err 'addc.u32.s32 %r, %r, %r;'
probe addc-constant                      ok  'addc.u32 %r, %r, 1;'
probe addc-constants                     ok  'addc.cc.u32 %r, 1, 2;'
probe addc-negative                      ok  'addc.s32 %s, %s, -1;'
probe addc-float-constant                err 'addc.u32 %r, %r, 1.0;'
probe addc-bits                          ok  'addc.u32 %br, %br, %r;'
probe addc-float-register                err 'addc.u32 %r, %f, %r;'
probe addc-wide-register                 err 'addc.u32 %r, %d, %r;'
probe addc-narrow-register               err 'addc.u64 %d, %d, %r;'
probe addc-component                     ok  'addc.u32 %v.x, %r, %v.y;'
# PART: a guarded write to a component of a vector register (`docs/deviations.md`)
probe addc-guard-component               ok  '@%p addc.u32 %v.x, %r, %r;'
probe addc-bucket                        err 'addc.u32 _, %r, %r;'
probe addc-special-register              err 'addc.u32 %r, %r, %laneid;'
probe addc-guard                         ok  '@%p addc.cc.u32 %r, %r, %r;'
probe addc-two-operands                  err 'addc.u32 %r, %r;'
probe addc-four-operands                 err 'addc.u32 %r, %r, %r, %r;'
probe addc-rounding                      err 'addc.rn.u32 %r, %r, %r;'
probe addc-pred                          err 'addc.u32 %r, %p, %r;'
# addc (9.7.2.2), more; examples in Tests/Instructions/AddcForms.lean
probe addc-s64                         ok  'addc.s64 %d, %d, %d;'
probe addc-cc-s32                      ok  'addc.cc.s32 %s, %s, %s;'
probe addc-cc-u64                      ok  'addc.cc.u64 %d, %d, %bd;'
probe addc-cc-u64-constant             ok  'addc.cc.u64 %d, %d, 0xffffffffffffffff;'
probe addc-s64-negative                ok  'addc.s64 %d, %d, -1;'
probe addc-cc-component                ok  'addc.cc.u32 %w.y, %r, %w.x;'
probe addc-cc-bucket                   err 'addc.cc.u32 _, %r, %r;'
probe addc-u64-bucket                  err 'addc.u64 _, %d, %d;'
probe addc-cc-u64-bucket               err 'addc.cc.u64 _, %d, %d;'
probe addc-cc-u16                      err 'addc.cc.u16 %h, %h, %h;'
probe addc-cc-float                    err 'addc.cc.f32 %f, %f, %f;'
probe addc-cc-narrow-register          err 'addc.cc.s64 %d, %d, %r;'
probe addc-variable                    err 'addc.u32 %r, %r, g;'
# PART: a guarded write to a component of a vector register (`docs/deviations.md`)
probe addc-cc-guard-component          ok  '@%p addc.cc.u32 %v.y, %r, %r;'
# STRICTER: the syntax of 9.7.2.2 is `addc{.cc}.type`
probe addc-cc-after-type-u64           ok  'addc.u64.cc %d, %d, %d;'
# STRICTER: the syntax of 9.7.2.2 has no `.sat`, and its notes say "No saturation"
probe addc-sat-after-type              ok  'addc.s32.sat %s, %s, %s;'
# STRICTER: the spec has a function name in call and in mov only (6.4.4), and an address
# as an operand of the memory instructions and of mov (6.4.1)
probe addc-variable-offset             ok  'addc.u32 %r, %r, g+4;'
probe addc-function                    ok  'addc.u32 %r, %r, inc;'
probe addc-kernel                      ok  'addc.cc.u32 %r, k, %r;'


## sub, integer (9.7.1.2); examples in Tests/Instructions/Sub.lean

probe sub-u16                            ok  'sub.u16 %h, %h, %h;'
probe sub-u32                            ok  'sub.u32 %r, %r, %r2;'
probe sub-u64                            ok  'sub.u64 %d, %d, 1;'
probe sub-s16                            ok  'sub.s16 %sh, %sh, %sh;'
probe sub-s32                            ok  'sub.s32 %s, %s, 1;'
probe sub-s64                            ok  'sub.s64 %d, %d, %d;'
probe sub-u8                             err 'sub.u8 %b, %b, %b;'
probe sub-bits-type                      err 'sub.b32 %br, %br, %br;'
probe sub-pred                           err 'sub.pred %p, %p, %p2;'
probe sub-sat-s32                        ok  'sub.sat.s32 %s, %s, 1;'
probe sub-s32-sat                        ok  'sub.s32.sat %s, %s, 1;'
# defined, unlike `add.sat.s32` of two constants (D14): scripts/probes/sub.py
probe sub-sat-constants                  ok  'sub.sat.s32 %s, -2147483648, 1;'
# `.sat` "applies only to .s32, .u8x4, .s8x4 types"
probe sub-sat-u32                        err 'sub.sat.u32 %r, %r, %r2;'
probe sub-sat-s16                        err 'sub.sat.s16 %sh, %sh, %sh;'
probe sub-sat-s64                        err 'sub.sat.s64 %d, %d, %d;'
probe sub-sat-u16                        err 'sub.sat.u16 %h, %h, %h;'
probe sub-sat-u64                        err 'sub.sat.u64 %d, %d, %d;'
# STRICTER: the syntax of the spec has `.sat` once
probe sub-sat-twice                      ok  'sub.sat.sat.s32 %s, %s, %s;'
# STRICTER: ptxas accepts `.pred` as a modifier; the syntax has none but `.sat`
probe sub-pred-modifier                  ok  'sub.pred.u32 %r, %r, %r;'
# STRICTER: the types of 9.7.1.2 do not have `.u16x2` and `.s16x2`, which `add` has
probe sub-u16x2                          ok  'sub.u16x2 %br, %br, %br;'
probe sub-s16x2                          ok  'sub.s16x2 %br, %br, %br;'
probe sub-sat-s16x2                      err 'sub.sat.s16x2 %br, %br, %br;'
probe sub-bits-register                  ok  'sub.u32 %br, %br, %r;'
probe sub-signed-unsigned                ok  'sub.s32 %r, %r, %s;'
probe sub-constants                      ok  'sub.u32 %r, 1, 2;'
probe sub-negative-constant              ok  'sub.u16 %h, %h, -1;'
probe sub-constant-too-big               ok  'sub.u16 %h, %h, 70000;'
probe sub-component-source               ok  'sub.u32 %r, %v.x, %v.y;'
probe sub-component-destination          ok  'sub.u32 %v.x, %r, %r2;'
probe sub-wider-source                   err 'sub.u32 %r, %d, %r;'
probe sub-wider-destination              err 'sub.u32 %d, %r, %r;'
probe sub-narrower-type                  err 'sub.u16 %h, %r, %h;'
probe sub-float-constant                 err 'sub.u32 %r, %r, 1.0;'
probe sub-float-register                 err 'sub.u32 %r, %f, %r;'
probe sub-bucket                         err 'sub.u32 _, %r, %r;'
probe sub-special-register               err 'sub.u32 %r, %r, %laneid;'
probe sub-two-operands                   err 'sub.u32 %r, %r;'
probe sub-four-operands                  err 'sub.u32 %r, %r, %r, %r;'
probe sub-address-operand                err 'sub.u32 %r, [%r], %r;'
probe sub-vector-operand                 err 'sub.u32 %r, {%r, %r2}, %r;'
probe sub-no-type                        err 'sub %r, %r, %r;'
probe sub-two-types                      err 'sub.u32.s32 %r, %r, %r;'
probe sub-rounded                        err 'sub.rn.u32 %r, %r, %r2;'
probe sub-ftz                            err 'sub.ftz.u32 %r, %r, %r2;'
probe sub-guard                          ok  '@%p sub.u32 %r, %r, 1;'
probe sub-guard-negated                  ok  '@!%p sub.sat.s32 %s, %s, 1;'
# DEVICE: D1
probe sub-guard-component                ok  '@%p sub.u32 %v.y, %r, 1;'
# refused with the other components (Sem.guardSafe), though the device keeps its value
probe sub-guard-first-component          ok  '@%p sub.u32 %v.x, %r, 1;'
# DEVICE: D2
probe sub-sat-component                  ok  'sub.sat.s32 %v.y, %s, 1;'
probe sub-sat-first-component            ok  'sub.sat.s32 %v.x, %s, 1;'
# the packed types: PTX 9.2, on sm_120f and higher in its family
TARGET=sm_120f probe subp-u8x4           ok  'sub.u8x4 %br, %br, %br;'
TARGET=sm_120f probe subp-s8x4           ok  'sub.s8x4 %br, %br, %br;'
TARGET=sm_120f probe subp-sat-u8x4       ok  'sub.sat.u8x4 %br, %br, %br;'
TARGET=sm_120f probe subp-sat-s8x4       ok  'sub.sat.s8x4 %br, %br, %br;'
TARGET=sm_120f probe subp-u8x4-sat       ok  'sub.u8x4.sat %br, %br, %br;'
# TARGET: the decoder accepts it, and the feature table decides
probe subp-base-target                   err 'sub.s8x4 %br, %br, %br;'
# the operands of a packed type are `.b32` registers
TARGET=sm_120f probe subp-u32-register   err 'sub.u8x4 %r, %r, %r2;'
TARGET=sm_120f probe subp-s32-register   err 'sub.s8x4 %s, %s, %s;'
TARGET=sm_120f probe subp-u32-destination err 'sub.u8x4 %r, %br, %br;'
TARGET=sm_120f probe subp-single-register err 'sub.u8x4 %br, %f, %br;'
TARGET=sm_120f probe subp-narrow         err 'sub.u8x4 %br, %bh, %br;'
TARGET=sm_120f probe subp-wide           err 'sub.u8x4 %br, %bd, %br;'
TARGET=sm_120f probe subp-constant       err 'sub.u8x4 %br, %br, 1;'
TARGET=sm_120f probe subp-component      ok  'sub.u8x4 %vb.x, %vb.y, %br;'
TARGET=sm_120f probe subp-integer-component err 'sub.u8x4 %br, %v.x, %v.y;'
TARGET=sm_120f probe subp-bucket         err 'sub.u8x4 _, %br, %br;'
TARGET=sm_120f probe subp-special-register err 'sub.u8x4 %br, %laneid, %br;'
TARGET=sm_120f probe subp-rounded        err 'sub.rn.u8x4 %br, %br, %br;'
TARGET=sm_120f probe subp-cc             err 'sub.cc.u8x4 %br, %br, %br;'
# STRICTER
TARGET=sm_120f probe subp-sat-twice      ok  'sub.sat.sat.u8x4 %br, %br, %br;'
TARGET=sm_120f probe subp-guard          ok  '@%p sub.sat.u8x4 %br, %br, %br;'
# DEVICE: D1
TARGET=sm_120f probe subp-guard-component ok '@%p sub.u8x4 %vb.y, %br, %br;'
# DEVICE: D2
TARGET=sm_120f probe subp-sat-component  ok  'sub.sat.u8x4 %vb.y, %br, %br;'
TARGET=sm_120f probe subp-sat-first-component ok 'sub.sat.u8x4 %vb.x, %br, %br;'
# refused with the other components (Sem.guardSafe), though the device keeps its value
TARGET=sm_120f probe subp-guard-first-component ok '@%p sub.s8x4 %vb.x, %br, %br;'
# the other instructions with the opcode: floating point (9.7.3.4, Tests/Instructions/SubFloat.lean)
probe sub-f32                            ok  'sub.f32 %f, %f, %f;'
# half precision (9.7.4.2, Tests/Instructions/SubHalf.lean)
probe sub-f16                            ok  'sub.f16 %fh, %fh, %fh;'
# mixed precision (9.7.5.2, Tests/Instructions/SubMixed.lean)
probe sub-mixed-precision                ok  'sub.rn.f32.f16 %f, %fh, %f;'
# not PTX: a floating-point type of 9.7.3.4 with an integer type (Instructions/SubFloat.lean)
probe sub-float-and-integer              err 'sub.f32.s32 %s, %s, %s;'

## sub, floating point (9.7.3.4); examples in Tests/Instructions/SubFloat.lean
# STRICTER: the rounding modifier after the type; the syntax has the modifiers before it, in
# the order .rnd, .ftz, .sat
probe subf-modifier-order            ok  'sub.f32.rn %f, %f, %f;'
probe subf-f64                       ok  'sub.rm.f64 %fd, %fd, %fd;'
probe subf-f64-sat                   err 'sub.rn.sat.f64 %fd, %fd, %fd;'
probe subf-f64-rounded-ftz           err 'sub.rn.ftz.f64 %fd, %fd, %fd;'
probe subf-bits-register             ok  'sub.rn.f32 %br, %br, %br;'
probe subf-bits-and-float            ok  'sub.rn.f32 %f, %br, %f;'
probe subf-integer-register          err 'sub.rn.f32 %r, %r, %r;'
probe subf-double-register           err 'sub.rn.f32 %f, %fd, %f;'
probe subf-constant                  ok  'sub.rn.f32 %f, %f, 0f3f800000;'
probe subf-decimal-constant          ok  'sub.rn.f32 %f, %f, 1.5;'
probe subf-double-constant           ok  'sub.rn.f32 %f, %f, 0d3ff8000000000000;'
probe subf-integer-constant          err 'sub.rn.f32 %f, %f, 1;'
probe subf-constants                 ok  'sub.rn.f32 %f, 1.5, 2.5;'
# STRICTER: a single-precision constant where a double is expected
probe subf-single-constant-f64       ok  'sub.rn.f64 %fd, %fd, 0f3f800000;'
probe subf-component-source          ok  'sub.rn.f32 %f, %vb.x, %vb.y;'
probe subf-component-destination     ok  'sub.rn.f32 %vb.x, %f, %f;'
probe subf-special-register          err 'sub.rn.f32 %f, %f, %laneid;'
probe subf-bucket                    err 'sub.rn.f32 _, %f, %f;'
probe subf-rounding-twice            err 'sub.rn.rn.f32 %f, %f, %f;'
probe subf-ftz-twice                 err 'sub.rn.ftz.ftz.f32 %f, %f, %f;'
# STRICTER: the syntax of the spec has `.sat` once
probe subf-sat-twice                 ok  'sub.rn.sat.sat.f32 %f, %f, %f;'
probe subf-cc                        err 'sub.rn.cc.f32 %f, %f, %f;'
probe subf-unrounded-ftz             ok  'sub.ftz.f32 %f, %f, %f;'
probe subf-unrounded-f64             ok  'sub.f64 %fd, %fd, %fd;'
probe subf-guard                     ok  '@%p sub.rn.f32 %f, %f, %f;'
probe subf-two-operands              err 'sub.rn.f32 %f, %f;'
probe subf-predicate                 err 'sub.rn.f32 %f, %f, %p;'
probe subf-component-destination-second ok 'sub.rz.ftz.f32 %vb.y, %f, %f;'
probe subf-v4-component-destination  ok  'sub.rp.f32 %vf.w, %vf.z, %f;'
probe subf-f64-component-destination ok  'sub.rm.f64 %vd.y, %fd, %fd;'
# DEVICE: under a guard that does not hold the device writes the first component into the
# second (D1)
probe subf-component-destination-guard ok '@%p sub.rn.f32 %vb.y, %f, %f;'
# DEVICE: refused with the others (D1)
probe subf-component-destination-guard-first ok '@!%p sub.rn.f32 %vb.x, %f, %f;'
# DEVICE: (D1)
probe subf-f64-component-guard       ok  '@%p sub.f64 %vd.y, %fd, %fd;'
# DEVICE: `.sat` does not clamp a result written to a component (D2)
probe subf-sat-component             ok  'sub.rn.sat.f32 %vb.y, %f, %f;'
# DEVICE: (D2)
probe subf-sat-component-unrounded   ok  'sub.ftz.sat.f32 %vb.x, %f, %f;'
probe subf-sat-component-source      ok  'sub.rn.sat.f32 %f, %vb.x, %vb.y;'
probe subf-f32x2-rz                  ok  'sub.rz.f32x2 %bd, %bd, %bd;'
probe subf-f32x2-rm-ftz              ok  'sub.rm.ftz.f32x2 %bd, %bd, %bd;'
probe subf-f32x2-rp                  ok  'sub.rp.f32x2 %bd, %bd, %bd;'
# STRICTER
probe subf-f32x2-modifier-order      ok  'sub.f32x2.rn %bd, %bd, %bd;'
# STRICTER
probe subf-sat-after-type            ok  'sub.rn.f32.sat %f, %f, %f;'
# STRICTER
probe subf-f64-rounding-after-type   ok  'sub.f64.rz %fd, %fd, %fd;'
# STRICTER: the rounding modifier after .ftz
probe subf-ftz-before-rounding       ok  'sub.ftz.rn.f32 %f, %f, %f;'
# STRICTER: the rounding modifier after .sat
probe subf-sat-before-rounding       ok  'sub.sat.rz.f32 %f, %f, %f;'
# STRICTER
probe subf-f32x2-ftz-before-rounding ok  'sub.ftz.rm.f32x2 %bd, %bd, %bd;'
# STRICTER: .ftz after .sat
probe subf-sat-before-ftz            ok  'sub.rn.sat.ftz.f32 %f, %f, %f;'
probe subf-f64-ftz-after-type        err 'sub.rn.f64.ftz %fd, %fd, %fd;'
# STRICTER: the order of the syntax reversed
probe subf-reversed                  ok  'sub.f32.sat.ftz.rn %f, %f, %f;'
# STRICTER
probe subf-f32x2-reversed            ok  'sub.f32x2.ftz.rz %bd, %bd, %bd;'
probe subf-f32x2-guard               ok  '@%p sub.rn.f32x2 %bd, %bd, %bd;'
# DEVICE: (D1)
probe subf-f32x2-component-guard     ok  '@%p sub.rn.f32x2 %vd.y, %bd, %bd;'
probe subf-f32x2-u64-register        err 'sub.rn.f32x2 %bd, %bd, %d;'
probe subf-f32x2-f32-register        err 'sub.rn.f32x2 %bd, %f, %bd;'
probe subf-f32x2-double-constant     err 'sub.rn.f32x2 %bd, %bd, 0d3ff0000000000000;'
probe subf-f32x2-rounding-twice      err 'sub.rn.rz.f32x2 %bd, %bd, %bd;'
probe subf-f32x2-ftz-twice           err 'sub.rn.ftz.ftz.f32x2 %bd, %bd, %bd;'
probe subf-f32x2-cc                  err 'sub.rn.cc.f32x2 %bd, %bd, %bd;'
probe subf-f32x2-bucket              err 'sub.rn.f32x2 _, %bd, %bd;'
probe subf-f32x2-two-operands        err 'sub.rn.f32x2 %bd, %bd;'
# STRICTER: a single-precision constant where a double is expected; the device reads its 32
# bits extended with zeros (scripts/probes/sub-float.py)
probe subf-single-constant-f64-unrounded ok 'sub.f64 %fd, 0f3f800000, %fd;'
probe subf-f64-double-constant       ok  'sub.rz.f64 %fd, %fd, 0d3ff0000000000000;'
probe subf-f64-decimal-constant      ok  'sub.f64 %fd, 1.5, %fd;'
probe subf-f64-bits-register         ok  'sub.rn.f64 %bd, %bd, %bd;'
# STRICTER: the name of a device function or of the kernel as a source (6.4.4: a function
# name is an operand of call and mov)
probe subf-function                  ok  'sub.rn.f32 %f, %f, inc;'
# STRICTER
probe subf-kernel                    ok  'sub.f64 %fd, k, %fd;'
# STRICTER
probe subf-f32x2-function            ok  'sub.rn.f32x2 %bd, %bd, inc;'
# STRICTER: `.pred` as a modifier, which the syntax of 9.7.3.4 does not have
probe subf-pred-modifier             ok  'sub.rn.pred.f32 %f, %f, %f;'
# STRICTER
probe subf-f32x2-pred-modifier       ok  'sub.f32x2.pred %bd, %bd, %bd;'

# a floating-point type of the section with another type that is not half precision
probe subf-f32-f64                   err 'sub.f32.f64 %f, %f, %f;'
probe subf-f32x2-f32                 err 'sub.f32x2.f32 %bd, %bd, %bd;'
probe subf-satfinite                 err 'sub.rn.satfinite.f32 %f, %f, %f;'
# the examples of the section
probe subf-example                   ok  'sub.f32 %f, %f, %br;'
probe subf-example-ftz               ok  'sub.rn.ftz.f32 %f, %f, %f;'
probe subf-same-register             ok  'sub.rm.f64 %fd, %fd, %fd;'

## sub.cc and subc (9.7.2.3, 9.7.2.4); examples in Tests/Instructions/Subc.lean

probe sub-cc                               ok  'sub.cc.u32 %r, %r, %r2;'
probe sub-cc-u16                           err 'sub.cc.u16 %h, %h, %h;'
probe sub-cc-sat                           err 'sub.cc.sat.s32 %s, %s, %s;'
probe sub-cc-float                         err 'sub.cc.f32 %f, %f, %f;'
probe sub-cc-constant                      ok  'sub.cc.u32 %r, %r, 1;'
probe sub-cc-constants                     ok  'sub.cc.u32 %r, 1, 2;'
probe sub-cc-single-register               err 'sub.cc.u32 %r, %r, %f;'
probe sub-cc-single-destination            err 'sub.cc.u32 %f, %r, %r;'
probe sub-cc-wide-register                 err 'sub.cc.u32 %r, %d, %r;'
probe sub-cc-signed                        ok  'sub.cc.s32 %r, %s, %r;'
probe sub-cc-bits                          ok  'sub.cc.u32 %r, %br, %r;'
probe sub-cc-component                     ok  'sub.cc.u32 %v.x, %r, %v.y;'
probe sub-cc-bucket                        err 'sub.cc.u32 _, %r, %r;'
probe sub-cc-special-register              err 'sub.cc.u32 %r, %r, %laneid;'
probe sub-cc-u64                           ok  'sub.cc.u64 %d, %d, %d;'
probe sub-cc-u64-narrow                    err 'sub.cc.s64 %d, %d, %r;'
probe sub-cc-guard                         ok  '@%p sub.cc.u32 %r, %r, %r;'
# STRICTER: the syntax of the spec has `.cc` once (9.7.2.3)
probe sub-cc-twice                         ok  'sub.cc.cc.u32 %r, %r, %r;'
# PART: a guarded write to a component of a vector register (`docs/deviations.md`)
probe sub-cc-guard-component               ok  '@%p sub.cc.u32 %v.x, %r, %r;'
probe subc-u32                             ok  'subc.u32 %r, %r, %r2;'
probe subc-cc                              ok  'subc.cc.u32 %r, %r, %r2;'
probe subc-cc-after-type                   ok  'subc.u32.cc %r, %r, %r2;'
probe subc-s32                             ok  'subc.s32 %s, %s, %r;'
probe subc-u64                             ok  'subc.u64 %d, %d, %d;'
probe subc-cc-s64                          ok  'subc.cc.s64 %d, %d, %d;'
# STRICTER: the types of `subc` are `.u32`, `.s32`, `.u64` and `.s64` (9.7.2.4)
probe subc-u16                             ok  'subc.u16 %h, %h, %h;'
probe subc-b32                             err 'subc.b32 %br, %br, %br;'
probe subc-f32                             err 'subc.f32 %f, %f, %f;'
# STRICTER: the spec has no saturation for `subc` (9.7.2.4)
probe subc-sat                             ok  'subc.sat.s32 %s, %s, %s;'
# STRICTER: the syntax of the spec has `.cc` once (9.7.2.4)
probe subc-cc-twice                        ok  'subc.cc.cc.u32 %r, %r, %r;'
probe subc-no-type                         err 'subc %r, %r, %r;'
probe subc-two-types                       err 'subc.u32.s32 %r, %r, %r;'
probe subc-constant                        ok  'subc.u32 %r, %r, 1;'
probe subc-constants                       ok  'subc.cc.u32 %r, 1, 2;'
probe subc-negative                        ok  'subc.s32 %s, %s, -1;'
probe subc-float-constant                  err 'subc.u32 %r, %r, 1.0;'
probe subc-bits                            ok  'subc.u32 %br, %br, %r;'
probe subc-float-register                  err 'subc.u32 %r, %f, %r;'
probe subc-wide-register                   err 'subc.u32 %r, %d, %r;'
probe subc-narrow-register                 err 'subc.u64 %d, %d, %r;'
probe subc-component                       ok  'subc.u32 %v.x, %r, %v.y;'
# PART: a guarded write to a component of a vector register (`docs/deviations.md`)
probe subc-guard-component                 ok  '@%p subc.u32 %v.x, %r, %r;'
probe subc-bucket                          err 'subc.u32 _, %r, %r;'
probe subc-special-register                err 'subc.u32 %r, %r, %laneid;'
probe subc-guard                           ok  '@%p subc.cc.u32 %r, %r, %r;'
probe subc-two-operands                    err 'subc.u32 %r, %r;'
probe subc-four-operands                   err 'subc.u32 %r, %r, %r, %r;'
probe subc-rounding                        err 'subc.rn.u32 %r, %r, %r;'
probe subc-pred                            err 'subc.u32 %r, %p, %r;'
# `sub` without `.cc` is integer `sub` (9.7.1.2), above
probe sub-plain                            ok  'sub.u32 %r, %r, %r2;'
probe sub-plain-s64                        ok  'sub.s64 %d, %d, %d;'


## bar and barrier (9.7.15.1); examples in Tests/Instructions/Bar.lean

probe bar-sync                             ok  'bar.sync 0;'
probe bar-sync-count                       ok  'bar.sync 0, 32;'
probe bar-sync-register                    ok  'bar.sync %r;'
probe bar-sync-registers                   ok  'bar.sync %r, %r2;'
probe bar-sync-constant-register           ok  'bar.sync 3, %r;'
probe bar-cta-sync                         ok  'bar.cta.sync 1;'
probe bar-sync-cta                         err 'bar.sync.cta 1;'
probe barrier-sync                         ok  'barrier.sync 0;'
probe barrier-sync-aligned                 ok  'barrier.sync.aligned 0;'
probe barrier-cta-sync-aligned             ok  'barrier.cta.sync.aligned 0, 64;'
# STRICTER: the syntax of the spec has `.sync{.aligned}`, in this order (9.7.15.1)
probe barrier-aligned-sync                 ok  'barrier.aligned.sync 0;'
probe barrier-sync-register                ok  'barrier.sync %r, %r2;'
probe bar-sync-aligned                     err 'bar.sync.aligned 0;'
probe bar-sync-16                          err 'bar.sync 16;'
probe bar-sync-15                          ok  'bar.sync 15;'
probe bar-sync-count-33                    err 'bar.sync 0, 33;'
probe bar-sync-count-0                     ok  'bar.sync 0, 0;'
probe bar-sync-three                       err 'bar.sync 0, 32, 1;'
probe bar-sync-none                        err 'bar.sync;'
probe bar-none                             err 'bar 0;'
probe barrier-none                         err 'barrier 0;'
probe bar-sync-u64-register                err 'bar.sync %d;'
probe bar-sync-s32-register                ok  'bar.sync %s;'
probe bar-sync-b32-register                ok  'bar.sync %br;'
probe bar-sync-float-register              err 'bar.sync %f;'
probe bar-sync-u16-register                err 'bar.sync %h;'
probe bar-sync-pred                        err 'bar.sync %p;'
probe bar-sync-negative                    err 'bar.sync -1;'
probe bar-sync-float-constant              err 'bar.sync 1.0;'
probe bar-sync-component                   ok  'bar.sync %v.x;'
probe bar-sync-special                     err 'bar.sync %laneid;'
probe bar-sync-bucket                      err 'bar.sync _;'
# PART: an aligned barrier under a guard is not defined yet
probe bar-sync-guard                       ok  '@%p bar.sync 0;'
probe barrier-sync-guard                   ok  '@%p barrier.sync 0;'
# PART: an aligned barrier under a guard is not defined yet
probe barrier-sync-aligned-guard           ok  '@%p barrier.sync.aligned 0;'
# STRICTER: the syntax of the spec has `.sync` once
probe bar-sync-twice                       ok  'bar.sync.sync 0;'
probe bar-sync-type                        err 'bar.sync.u32 0;'
probe bar-cta-twice                        err 'bar.cta.cta.sync 0;'
probe bar-arrive                           ok  'bar.arrive 0, 32;'
probe bar-arrive-no-count                  err 'bar.arrive 0;'
probe bar-arrive-zero                      err 'bar.arrive 0, 0;'
probe bar-arrive-31                        err 'bar.arrive 0, 31;'
probe bar-arrive-registers                 ok  'bar.arrive %r, %r2;'
probe bar-arrive-16                        err 'bar.arrive 16, 32;'
probe bar-cta-arrive                       ok  'bar.cta.arrive 0, 32;'
probe barrier-arrive                       ok  'barrier.arrive 0, 32;'
probe barrier-arrive-aligned               ok  'barrier.arrive.aligned 0, 32;'
probe barrier-cta-arrive-aligned           ok  'barrier.cta.arrive.aligned 0, 32;'
probe bar-arrive-aligned                   err 'bar.arrive.aligned 0, 32;'
# PART: an aligned barrier under a guard
probe bar-arrive-guard                     ok  '@%p bar.arrive 0, 32;'
probe barrier-arrive-guard                 ok  '@%p barrier.arrive 0, 32;'
probe bar-arrive-three                     err 'bar.arrive 0, 32, 1;'
probe bar-red-popc                         ok  'bar.red.popc.u32 %r, 0, %p;'
probe bar-red-popc-not                     ok  'bar.red.popc.u32 %r, 0, !%p;'
probe bar-red-popc-count                   ok  'bar.red.popc.u32 %r, 0, 32, %p;'
probe bar-red-popc-registers               ok  'bar.red.popc.u32 %r, %r2, %r2, %p;'
probe bar-red-popc-u64-register            err 'bar.red.popc.u32 %d, 0, %p;'
probe bar-red-popc-s32-register            ok  'bar.red.popc.u32 %s, 0, %p;'
probe bar-red-popc-b32-register            ok  'bar.red.popc.u32 %br, 0, %p;'
probe bar-red-popc-u16-register            err 'bar.red.popc.u32 %h, 0, %p;'
probe bar-red-popc-f32-register            err 'bar.red.popc.u32 %f, 0, %p;'
# PART: a component of a vector register as destination
probe bar-red-popc-component               ok  'bar.red.popc.u32 %v.x, 0, %p;'
probe bar-red-popc-bucket                  err 'bar.red.popc.u32 _, 0, %p;'
probe bar-red-popc-u32-source              err 'bar.red.popc.u32 %r, 0, %r2;'
probe bar-red-popc-constant-source         ok  'bar.red.popc.u32 %r, 0, 1;'
probe bar-red-popc-no-source               err 'bar.red.popc.u32 %r, 0;'
probe bar-red-popc-16                      err 'bar.red.popc.u32 %r, 16, %p;'
probe bar-red-popc-31                      err 'bar.red.popc.u32 %r, 0, 31, %p;'
probe bar-red-popc-zero                    ok  'bar.red.popc.u32 %r, 0, 0, %p;'
probe bar-red-popc-pred                    err 'bar.red.popc.pred %p2, 0, %p;'
probe bar-red-popc-s32                     err 'bar.red.popc.s32 %s, 0, %p;'
probe bar-red-popc-no-type                 err 'bar.red.popc %r, 0, %p;'
# STRICTER: the syntax of the spec has `.red.popc.u32`, in this order
probe bar-red-type-first                   ok  'bar.red.u32.popc %r, 0, %p;'
probe bar-cta-red-popc                     ok  'bar.cta.red.popc.u32 %r, 0, %p;'
probe bar-red-cta-popc                     err 'bar.red.cta.popc.u32 %r, 0, %p;'
probe bar-red-and                          ok  'bar.red.and.pred %p2, 0, %p;'
probe bar-red-or                           ok  'bar.red.or.pred %p2, 0, %p;'
probe bar-red-and-not                      ok  'bar.red.and.pred %p2, 0, !%p;'
probe bar-red-and-count                    ok  'bar.red.and.pred %p2, 0, 32, %p;'
probe bar-red-and-same                     ok  'bar.red.and.pred %p, 0, %p;'
probe bar-red-and-u32-register             err 'bar.red.and.pred %r, 0, %p;'
probe bar-red-and-bucket                   err 'bar.red.and.pred _, 0, %p;'
probe bar-red-and-u32                      err 'bar.red.and.u32 %r, 0, %p;'
probe bar-red-xor                          err 'bar.red.xor.pred %p2, 0, %p;'
probe bar-red-and-no-type                  err 'bar.red.and %p2, 0, %p;'
probe bar-red-no-op                        err 'bar.red.pred %p2, 0, %p;'
probe bar-red-and-five                     err 'bar.red.and.pred %p2, 0, %p, 1;'
probe barrier-red-popc                     ok  'barrier.red.popc.u32 %r, 0, %p;'
probe barrier-red-popc-aligned             ok  'barrier.red.popc.aligned.u32 %r, 0, %p;'
# STRICTER: the syntax of the spec has `.red.popc{.aligned}.u32`, in this order
probe barrier-red-aligned-popc             ok  'barrier.red.aligned.popc.u32 %r, 0, %p;'
# STRICTER: the syntax of the spec has `.red.popc{.aligned}.u32`, in this order
probe barrier-red-popc-u32-aligned         ok  'barrier.red.popc.u32.aligned %r, 0, %p;'
probe barrier-cta-red-popc-aligned         ok  'barrier.cta.red.popc.aligned.u32 %r, 0, %p;'
probe barrier-red-and                      ok  'barrier.red.and.pred %p2, 0, %p;'
probe barrier-red-or-aligned               ok  'barrier.red.or.aligned.pred %p2, 0, %p;'
probe bar-red-popc-aligned                 err 'bar.red.popc.aligned.u32 %r, 0, %p;'
# PART: an aligned barrier under a guard
probe bar-red-guard                        ok  '@%p bar.red.popc.u32 %r, 0, %p2;'
probe barrier-red-guard                    ok  '@%p barrier.red.popc.u32 %r, 0, %p2;'
# PART: an aligned barrier under a guard
probe barrier-red-aligned-guard            ok  '@%p barrier.red.popc.aligned.u32 %r, 0, %p2;'
probe bar-red-not-u32                      err 'bar.red.popc.u32 %r, 0, !%r2;'
probe bar-sync-red                         err 'bar.sync.red.popc.u32 %r, 0, %p;'
probe bar-arrive-red                       err 'bar.arrive.red.popc.u32 %r, 0, %p;'
probe barrier-red-or                       ok  'barrier.red.or.pred %p2, 0, 32, %p;'
probe bar-sync-arrive                      err 'bar.sync.arrive 0, 32;'
# PART: `bar.warp.sync` (9.7.15.2) is not defined yet
probe bar-warp-sync                        ok  'bar.warp.sync 0xffffffff;'
probe barrier-cluster-sync                 err 'barrier.cluster.sync;'
probe barrier-cluster-arrive               ok  'barrier.cluster.arrive;'

## shfl.sync (9.7.10.6); examples in Tests/Instructions/Shfl.lean

probe shfl-up                            ok  'shfl.sync.up.b32 %br, %br, 1, 0, 0xffffffff;'
probe shfl-pair                          ok  'shfl.sync.down.b32 %br|%p, %br, %r, %r2, %br;'
probe shfl-registers                     ok  'shfl.sync.bfly.b32 %r, %s, 1, 0x1f, %r2;'
probe shfl-float-registers               ok  'shfl.sync.idx.b32 %f, %f, %s, %s, %s;'
probe shfl-constant-source               ok  'shfl.sync.up.b32 %br, 7, 1, 0, 0xffffffff;'
probe shfl-wide-source                   err 'shfl.sync.up.b32 %br, %bd, 1, 0, 0xffffffff;'
probe shfl-wide-destination              err 'shfl.sync.up.b32 %bd, %br, 1, 0, 0xffffffff;'
probe shfl-narrow-source                 err 'shfl.sync.up.b32 %br, %h, 1, 0, 0xffffffff;'
probe shfl-wide-b                        err 'shfl.sync.up.b32 %br, %br, %bd, 0, 0xffffffff;'
probe shfl-narrow-b                      err 'shfl.sync.up.b32 %br, %br, %h, 0, 0xffffffff;'
probe shfl-float-c                       ok  'shfl.sync.up.b32 %br, %br, 1, %f, 0xffffffff;'
probe shfl-float-mask                    err 'shfl.sync.up.b32 %br, %br, 1, 0, %f;'
probe shfl-wide-mask                     err 'shfl.sync.up.b32 %br, %br, 1, 0, %bd;'
probe shfl-pred-mask                     err 'shfl.sync.up.b32 %br, %br, 1, 0, %p;'
probe shfl-bucket                        err 'shfl.sync.up.b32 _, %br, 1, 0, 0xffffffff;'
probe shfl-bucket-pair                   err 'shfl.sync.up.b32 _|%p, %br, 1, 0, 0xffffffff;'
probe shfl-pair-bucket                   ok  'shfl.sync.up.b32 %br|_, %br, 1, 0, 0xffffffff;'
probe shfl-pair-not-pred                 err 'shfl.sync.up.b32 %br|%r, %br, 1, 0, 0xffffffff;'
probe shfl-component-source              ok  'shfl.sync.up.b32 %br, %vb.y, 1, 0, 0xffffffff;'
# PART: a write to a component was not compared with the device for this instruction
probe shfl-component-destination         ok  'shfl.sync.up.b32 %vb.x, %br, 1, 0, 0xffffffff;'
probe shfl-packed-register               ok  'shfl.sync.up.b32 %br, %hx, 1, 0, 0xffffffff;'
probe shfl-four-operands                 err 'shfl.sync.up.b32 %br, %br, 1, 0;'
probe shfl-type                          err 'shfl.sync.up.u32 %r, %r, 1, 0, 0xffffffff;'
probe shfl-type-wide                     err 'shfl.sync.up.b64 %bd, %bd, 1, 0, 0xffffffff;'
probe shfl-no-mode                       err 'shfl.sync.b32 %br, %br, 1, 0, 0xffffffff;'
probe shfl-two-modes                     err 'shfl.sync.up.down.b32 %br, %br, 1, 0, 0xffffffff;'
# modifiers come in any order
probe shfl-modifier-order                ok  'shfl.up.sync.b32 %br, %br, 1, 0, 0xffffffff;'
probe shfl-mode-last                     ok  'shfl.sync.b32.up %br, %br, 1, 0, 0xffffffff;'
# GATED: the deprecated `shfl`, with four operands. This ptxas rejects it for its targets:
# "without '.sync' is not supported on .target sm_70 and higher from PTX ISA version 6.4".
# The decoder has the form, and the feature table says where it is PTX (gating.py).
probe shfl-no-sync                       err 'shfl.up.b32 %br, %br, 1, 0;'
probe shfl-no-sync-mask                  err 'shfl.up.b32 %br, %br, 1, 0, 0xffffffff;'
probe shfl-guard                         ok  '@%p shfl.sync.up.b32 %br, %br, 1, 0, 0xffffffff;'
probe shfl-special-mask                  err 'shfl.sync.up.b32 %br, %br, 1, 0, %laneid;'
probe shfl-special-b                     err 'shfl.sync.up.b32 %br, %br, %laneid, 0, 0xffffffff;'
probe shfl-negative                      ok  'shfl.sync.up.b32 %br, %br, -1, 0, 0xffffffff;'
probe shfl-decimal                       err 'shfl.sync.up.b32 %br, %br, 1.0, 0, 0xffffffff;'

## mma.sync (9.7.16.5.14): the integer form of shape .m16n8k16; examples in Tests/Instructions/Mma.lean

probe mma-s8                             ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-u8                             ok  'mma.sync.aligned.m16n8k16.row.col.s32.u8.u8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-s8-u8                          ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.u8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-u8-s8                          ok  'mma.sync.aligned.m16n8k16.row.col.s32.u8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-satfinite                      ok  'mma.sync.aligned.m16n8k16.row.col.satfinite.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-satfinite-last                 ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32.satfinite {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-satfinite-first                ok  'mma.satfinite.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
# STRICTER: the syntax of the spec has `.satfinite` once (9.7.16.5.14)
probe mma-satfinite-twice                ok  'mma.sync.aligned.m16n8k16.row.col.satfinite.satfinite.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
# STRICTER: the syntax of the spec has `.sync` once
probe mma-sync-twice                     ok  'mma.sync.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-sat                            err 'mma.sync.aligned.m16n8k16.row.col.sat.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-rounding                       err 'mma.sync.aligned.m16n8k16.row.col.rn.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-unknown-modifier               err 'mma.sync.aligned.m16n8k16.row.col.wide.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-in-place                       ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-guard                          ok  '@%p mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-d-b32                          ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%br,%br,%br,%br}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-c-b32                          ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%br,%br,%br,%br};'
probe mma-d-u32                          ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%r,%r,%r,%r}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-c-u32                          ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%r,%r,%r,%r};'
probe mma-d-f32                          err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%f,%f,%f,%f}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-c-f32                          err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%f,%f,%f,%f};'
probe mma-d-u64                          err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%d,%d,%d,%d}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-c-u64                          err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%d,%d,%d,%d};'
probe mma-d-u16                          err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%h,%h,%h,%h}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-c-u16                          err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%h,%h,%h,%h};'
probe mma-d-float-among                  err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%br,%r,%f}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-c-float-among                  err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%br,%r,%f};'
probe mma-d-mixed-integers               ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%r,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-c-mixed-integers               ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%r,%s,%s};'
probe mma-d-three                        err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
# PART: the bit bucket as a destination
probe mma-d-bucket                       ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {_,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
# PART: a write to a component was not compared with the device for this instruction
probe mma-d-component                    ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%vb.x,%vb.y,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-d-constant                     err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {1,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
# PART: a whole vector register in place of a list of registers
probe mma-d-vector                       ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 %v, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-d-plain                        err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 %s, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-a-u32                          ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%r,%r}, {%br}, {%s,%s,%s,%s};'
probe mma-a-s32                          ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%s,%s}, {%br}, {%s,%s,%s,%s};'
probe mma-a-f32                          ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%f,%f}, {%br}, {%s,%s,%s,%s};'
probe mma-a-b64                          err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%bd,%bd}, {%br}, {%s,%s,%s,%s};'
probe mma-a-u16                          err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%h,%h}, {%br}, {%s,%s,%s,%s};'
probe mma-a-packed                       ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%hx,%hx}, {%br}, {%s,%s,%s,%s};'
# STRICTER: the spec has `.b32` registers for the elements; a predicate register has one bit
probe mma-a-pred                         ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%p,%p}, {%br}, {%s,%s,%s,%s};'
probe mma-a-mixed                        ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%f}, {%br}, {%s,%s,%s,%s};'
probe mma-a-constant                     err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {1,2}, {%br}, {%s,%s,%s,%s};'
probe mma-a-component                    ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%vb.x,%vb.y}, {%br}, {%s,%s,%s,%s};'
probe mma-a-one                          err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br}, {%br}, {%s,%s,%s,%s};'
probe mma-a-three                        err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br,%br}, {%br}, {%s,%s,%s,%s};'
# PART: a whole vector register in place of a list of registers
probe mma-a-vector                       ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, %vb, {%br}, {%s,%s,%s,%s};'
probe mma-a-bucket                       err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {_,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-b-plain                        err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, %br, {%s,%s,%s,%s};'
probe mma-b-u32                          ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%r}, {%s,%s,%s,%s};'
probe mma-b-f32                          ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%f}, {%s,%s,%s,%s};'
probe mma-b-constant                     err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {1}, {%s,%s,%s,%s};'
probe mma-b-plain-constant               err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, 1, {%s,%s,%s,%s};'
probe mma-b-two                          err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br,%br}, {%s,%s,%s,%s};'
probe mma-b-b64                          err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%bd}, {%s,%s,%s,%s};'
probe mma-b-component                    ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%vb.y}, {%s,%s,%s,%s};'
probe mma-c-constants                    ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {0,0,0,0};'
probe mma-c-constant-among               ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,0,%s,%s};'
probe mma-c-constant-negative            ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {-1,0,0,0};'
probe mma-c-constant-wide                ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {0x100000000,0,0,0};'
probe mma-c-constant-float               err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {1.0,0,0,0};'
probe mma-c-three                        err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s};'
# PART: a whole vector register in place of a list of registers
probe mma-c-vector                       ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, %v;'
probe mma-c-component                    ok  'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%v.x,%v.y,%v.z,%v.w};'
probe mma-three-operands                 err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br};'
probe mma-five-operands                  err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s}, {%s,%s,%s,%s};'
probe mma-no-sync                        err 'mma.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-no-aligned                     err 'mma.sync.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-col-row                        err 'mma.sync.aligned.m16n8k16.col.row.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-row-row                        err 'mma.sync.aligned.m16n8k16.row.row.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-no-layout                      err 'mma.sync.aligned.m16n8k16.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-one-layout                     err 'mma.sync.aligned.m16n8k16.row.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-layout-apart                   err 'mma.sync.aligned.m16n8k16.col.s32.s8.s8.s32.row {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-no-shape                       err 'mma.sync.aligned.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-two-shapes                     err 'mma.sync.aligned.m16n8k16.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-order-aligned-first            ok  'mma.aligned.sync.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-order-shape-last               ok  'mma.sync.aligned.row.col.s32.s8.s8.s32.m16n8k16 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-order-types-first              ok  'mma.s32.s8.s8.s32.sync.aligned.m16n8k16.row.col {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-types-u32-s8-s8-s32            err 'mma.sync.aligned.m16n8k16.row.col.u32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-types-s32-s8-s8-u32            err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.u32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-types-s32-s16-s8-s32           err 'mma.sync.aligned.m16n8k16.row.col.s32.s16.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-types-s32-s8-s8                err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-types-s8-s8-s32                err 'mma.sync.aligned.m16n8k16.row.col.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-types-s32-s8-s8-s32-s32        err 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-types-b32-s8-s8-b32            err 'mma.sync.aligned.m16n8k16.row.col.b32.s8.s8.b32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-types-s8-s32-s32-s8            err 'mma.sync.aligned.m16n8k16.row.col.s8.s32.s32.s8 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-types-s32-s32-s8-s32           err 'mma.sync.aligned.m16n8k16.row.col.s32.s32.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-satfinite-float                err 'mma.sync.aligned.m16n8k16.row.col.satfinite.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
# the other shapes and types
# PART: another shape or type of `mma`, not defined yet
probe mma-m8n8k16                        ok  'mma.sync.aligned.m8n8k16.row.col.s32.s8.s8.s32 {%s,%s}, {%br}, {%br}, {%s,%s};'
# PART: another shape or type of `mma`, not defined yet
probe mma-m16n8k32                       ok  'mma.sync.aligned.m16n8k32.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br,%br,%br}, {%br,%br}, {%s,%s,%s,%s};'
# PART: another shape or type of `mma`, not defined yet
probe mma-u4                             ok  'mma.sync.aligned.m16n8k32.row.col.s32.u4.u4.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-f16                            ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
# PART: another shape or type of `mma`, not defined yet
probe mma-f16-f16                        ok  'mma.sync.aligned.m16n8k16.row.col.f16.f16.f16.f16 {%br,%br}, {%br,%br,%br,%br}, {%br,%br}, {%br,%br};'
# PART: another shape or type of `mma`, not defined yet
probe mma-bf16                           ok  'mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
# PART: another shape or type of `mma`, not defined yet
probe mma-f16-m16n8k8                    ok  'mma.sync.aligned.m16n8k8.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br}, {%br}, {%f,%f,%f,%f};'
# PART: another shape or type of `mma`, not defined yet
probe mma-tf32                           ok  'mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
# PART: another shape or type of `mma`, not defined yet
probe mma-f64                            ok  'mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64 {%fd,%fd}, {%fd}, {%fd}, {%fd,%fd};'
# PART: another shape or type of `mma`, not defined yet
probe mma-f64-rz                         ok  'mma.sync.aligned.m8n8k4.row.col.rz.f64.f64.f64.f64 {%fd,%fd}, {%fd}, {%fd}, {%fd,%fd};'
# PART: another shape or type of `mma`, not defined yet
probe mma-b1                             ok  'mma.sync.aligned.m16n8k128.row.col.s32.b1.b1.s32.xor.popc {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
# PART: another shape or type of `mma`, not defined yet
probe mma-e4m3                           ok  'mma.sync.aligned.m16n8k16.row.col.f32.e4m3.e4m3.f32 {%f,%f,%f,%f}, {%br,%br}, {%br}, {%f,%f,%f,%f};'
# PART: another shape or type of `mma`, not defined yet
probe mma-sp                             ok  'mma.sp.sync.aligned.m16n8k32.row.col.s32.u8.u8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br,%br}, {%s,%s,%s,%s}, %r, 0x1;'
# COARSE: a form of another shape is not looked at further; this one has the operands of `.m16n8k16`
probe mma-m16n8k16-wrong-count           err 'mma.sync.aligned.m8n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};'
probe mma-f16-wrong-count                err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br}, {%br}, {%f,%f,%f,%f};'
# TARGET: the shape .m16n8k16 needs sm_80
probet mma-target-75                     err sm_75 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%br,%br,%br,%br}, {%br,%br}, {%br}, {%br,%br,%br,%br};'
probet mma-target-80                     ok  sm_80 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%br,%br,%br,%br}, {%br,%br}, {%br}, {%br,%br,%br,%br};'

## mma.sync: the form .f32.f16.f16.f32 of shape .m16n8k16; examples in Tests/Instructions/MmaFloat.lean

probe mmaf-f16                           ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-in-place                      ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-guard                         ok  '@%p mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-d-b32                         ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%br,%br,%br,%br}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-c-b32                         ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%br,%br,%br,%br};'
probe mmaf-d-u32                         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%r,%r,%r,%r}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-c-u32                         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%r,%r,%r,%r};'
probe mmaf-d-s32                         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%s,%s,%s,%s}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-c-s32                         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%s,%s,%s,%s};'
probe mmaf-d-f16x2                       err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%hx,%hx,%hx,%hx}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-c-f16x2                       err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%hx,%hx,%hx,%hx};'
probe mmaf-d-f64                         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%fd,%fd,%fd,%fd}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-c-f64                         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%fd,%fd,%fd,%fd};'
probe mmaf-d-mixed                       ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%br,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-c-mixed                       ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%br,%f,%f};'
# PART: a whole vector register in place of a list of registers
probe mmaf-d-vector                      ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 %vf, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
# PART: a whole vector register in place of a list of registers
probe mmaf-c-vector                      ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, %vf;'
# PART: a write to a component was not compared with the device for this instruction
probe mmaf-d-component                   ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%vf.x,%vf.y,%vf.z,%vf.w}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-c-component                   ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%vf.x,%vf.y,%vf.z,%vf.w};'
probe mmaf-d-two                         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-c-two                         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f};'
# PART: the bit bucket as a destination
probe mmaf-d-bucket                      ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {_,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
# PART: a constant as an accumulator
probe mmaf-c-constant-single             ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {0f3F800000,%f,%f,%f};'
probe mmaf-c-constant-decimal            err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {1.0,0.0,0.0,0.0};'
probe mmaf-c-constant-integer            err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {0,0,0,0};'
probe mmaf-a-f16x2                       ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%hx,%hx,%hx,%hx}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-a-u32                         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%r,%r,%r,%r}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-a-f32                         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%f,%f,%f,%f}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-a-b16                         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%bh,%bh,%bh,%bh}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-a-f16                         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%fh,%fh,%fh,%fh}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-a-b64                         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%bd,%bd,%bd,%bd}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-a-two                         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-a-constant                    err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {1,2,3,4}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-a-vector                      err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, %v, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-a-mixed                       ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%hx,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-a-component                   ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%vb.x,%vb.y,%vb.x,%vb.y}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-a-pred                        err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%p,%p,%p,%p}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-b-f16x2                       ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%hx,%hx}, {%f,%f,%f,%f};'
probe mmaf-b-u32                         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%r,%r}, {%f,%f,%f,%f};'
probe mmaf-b-one                         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br}, {%f,%f,%f,%f};'
probe mmaf-b-four                        err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br,%br,%br}, {%f,%f,%f,%f};'
# PART: a whole vector register in place of a list of registers
probe mmaf-b-vector                      ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, %vb, {%f,%f,%f,%f};'
probe mmaf-b-b16                         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%bh,%bh}, {%f,%f,%f,%f};'
probe mmaf-b-constant                    err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {1,2}, {%f,%f,%f,%f};'
probe mmaf-b-other-type                  ok  'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%hx,%hx}, {%f,%f,%f,%f};'
probe mmaf-satfinite                     err 'mma.sync.aligned.m16n8k16.row.col.satfinite.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-rounding                      err 'mma.sync.aligned.m16n8k16.row.col.rn.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-col-row                       err 'mma.sync.aligned.m16n8k16.col.row.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-no-sync                       err 'mma.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
# STRICTER: the syntax of the spec has `.sync` once
probe mmaf-sync-twice                    ok  'mma.sync.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-order                         ok  'mma.f32.f16.f16.f32.aligned.sync.row.col.m16n8k16 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
probe mmaf-three-operands                err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br};'
# COARSE: a form of another type is not looked at further; these types do not go together
probe mmaf-types-f16-f16-f16-f32         err 'mma.sync.aligned.m16n8k16.row.col.f16.f16.f16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
# COARSE: a form of another type is not looked at further; these types do not go together
probe mmaf-types-f32-f16-f16-f16         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f16 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
# COARSE: a form of another type is not looked at further; these types do not go together
probe mmaf-types-f32-f16-f32-f32         err 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f32.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
# PART: another shape or type of `mma`, not defined yet
probe mmaf-types-f32-bf16-bf16-f32       ok  'mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
# COARSE: a form of another type is not looked at further; these types do not go together
probe mmaf-types-f16-f16-f16-f16         err 'mma.sync.aligned.m16n8k16.row.col.f16.f16.f16.f16 {%f,%f,%f,%f}, {%br,%br,%br,%br}, {%br,%br}, {%f,%f,%f,%f};'
# TARGET: the shape .m16n8k16 needs sm_80
probet mmaf-target-75                    err sm_75 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%br,%br,%br,%br}, {%br,%br,%br,%br}, {%br,%br}, {%br,%br,%br,%br};'
probet mmaf-target-80                    ok  sm_80 'mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%br,%br,%br,%br}, {%br,%br,%br,%br}, {%br,%br}, {%br,%br,%br,%br};'

## Audit of the forms that are not defined (2026-11-29)
#
# Every candidate of a comparison of the decoders with ptxas, kept as it was: the name of a
# probe is its instruction, spelled out. A decoder tests everything that makes an
# instruction invalid before it says that the instruction is not defined.

## mov: vectors (`mov.vN.type`, packing and unpacking, 9.7.10.4) and addresses
#
# STRICTER here: one value as the source of `mov.vN.type`, which the spec does not have; a
# type that does not fit the registers of a vector; a list of one element; an address
# unpacked into a list; a special register as a destination; `.b128` with an address.

# PART
probe mov-v4-u32-v-v ok 'mov.v4.u32 %v, %v;'
# STRICTER
probe mov-v4-u32-v-r ok 'mov.v4.u32 %v, %r;'
probe mov-v4-u32-v-w err 'mov.v4.u32 %v, %w;'
# PART
probe mov-v2-u32-w-w ok 'mov.v2.u32 %w, %w;'
probe mov-v2-u32-w-v err 'mov.v2.u32 %w, %v;'
# STRICTER
probe mov-v4-f32-v-v ok 'mov.v4.f32 %v, %v;'
# PART
probe mov-v4-s32-v-v ok 'mov.v4.s32 %v, %v;'
# PART
probe mov-v4-b32-v-v ok 'mov.v4.b32 %v, %v;'
# STRICTER
probe mov-v4-u32-v-1 ok 'mov.v4.u32 %v, 1;'
# PART
probe mov-v4-u32-v-list-r-r-r-r ok 'mov.v4.u32 %v, {%r, %r, %r, %r};'
# PART
probe mov-v4-u32-v-ntid ok 'mov.v4.u32 %v, %ntid;'
probe mov-v2-u32-w-tid err 'mov.v2.u32 %w, %tid;'
probe mov-v3-u32-v-tid err 'mov.v3.u32 %v, %tid;'
probe mov-v4-u16-v-tid err 'mov.v4.u16 %v, %tid;'
probe mov-v4-u32-tid-v err 'mov.v4.u32 %tid, %v;'
# PART
probe mov-v2-b32-vb-w ok 'mov.v2.b32 %vb, %w;'
# PART
probe mov-v2-u32-vb-w ok 'mov.v2.u32 %vb, %w;'
# PART
probe mov-v2-u32-w-vb ok 'mov.v2.u32 %w, %vb;'
# PART
probe mov-v2-u64-vd-vd ok 'mov.v2.u64 %vd, %vd;'
# PART
probe mov-v2-b64-vd-vd ok 'mov.v2.b64 %vd, %vd;'
# PART
probe mov-v2-b16-vh-vh ok 'mov.v2.b16 %vh, %vh;'
probe mov-v2-u8-w-w err 'mov.v2.u8 %w, %w;'
# STRICTER
probe mov-v4-u32-v-laneid ok 'mov.v4.u32 %v, %laneid;'
probe mov-v4-u32-bucket-v err 'mov.v4.u32 _, %v;'
# PART
probe if-p-mov-v4-u32-v-v ok '@%p mov.v4.u32 %v, %v;'
# STRICTER
probe mov-v4-u32-v-v-x ok 'mov.v4.u32 %v, %v.x;'
probe mov-u32-v-v err 'mov.u32 %v, %v;'
probe mov-u32-w-r err 'mov.u32 %w, %r;'
# PART
probe mov-b64-bd-w ok 'mov.b64 %bd, %w;'
# PART
probe mov-b64-fd-w ok 'mov.b64 %fd, %w;'
probe mov-b64-d-v err 'mov.b64 %d, %v;'
probe mov-b32-r-w err 'mov.b32 %r, %w;'
# PART
probe mov-b32-r-vh ok 'mov.b32 %r, %vh;'
# PART
probe mov-b32-br-vh ok 'mov.b32 %br, %vh;'
# PART
probe mov-b64-w-d ok 'mov.b64 %w, %d;'
# PART
probe mov-b64-vb-d ok 'mov.b64 %vb, %d;'
# PART
probe mov-b128-q-vd ok 'mov.b128 %q, %vd;'
# PART
probe mov-b128-q-v ok 'mov.b128 %q, %v;'
# PART
probe mov-b128-vd-q ok 'mov.b128 %vd, %q;'
probe mov-u64-d-w err 'mov.u64 %d, %w;'
probe mov-f64-fd-w err 'mov.f64 %fd, %w;'
probe mov-b64-d-list-r-r2-r err 'mov.b64 %d, {%r, %r2, %r};'
probe mov-b64-d-list-h-h err 'mov.b64 %d, {%h, %h};'
# PART
probe mov-b64-d-list-h-h-h-h ok 'mov.b64 %d, {%h, %h, %h, %h};'
# STRICTER
probe mov-b64-d-list-d ok 'mov.b64 %d, {%d};'
# PART
probe mov-b32-r-list-h-h ok 'mov.b32 %r, {%h, %h};'
# PART
probe mov-b32-br-list-h-sh ok 'mov.b32 %br, {%h, %sh};'
# PART
probe mov-b32-br-list-h-bh ok 'mov.b32 %br, {%h, %bh};'
# PART
probe mov-b32-br-list-fh-fh ok 'mov.b32 %br, {%fh, %fh};'
# PART
probe mov-b32-r-list-b-b-b-b ok 'mov.b32 %r, {%b, %b, %b, %b};'
# PART
probe mov-b32-f-list-h-h ok 'mov.b32 %f, {%h, %h};'
# PART
probe mov-b64-d-list-f-f ok 'mov.b64 %d, {%f, %f};'
probe mov-b64-d-list-r-f err 'mov.b64 %d, {%r, %f};'
# PART
probe mov-b64-d-list-r-s ok 'mov.b64 %d, {%r, %s};'
# PART
probe mov-b64-d-list-r-1 ok 'mov.b64 %d, {%r, 1};'
# PART
probe mov-b64-d-list-1-2 ok 'mov.b64 %d, {1, 2};'
probe mov-b64-d-list-r-bucket err 'mov.b64 %d, {%r, _};'
# PART
probe mov-b64-d-list-v-x-v-y ok 'mov.b64 %d, {%v.x, %v.y};'
# PART
probe mov-b64-d-list-r-laneid ok 'mov.b64 %d, {%r, %laneid};'
probe mov-b64-d-list-p-p2 err 'mov.b64 %d, {%p, %p2};'
probe mov-b64-p-list-r-r2 err 'mov.b64 %p, {%r, %r2};'
probe mov-b64-bucket-list-r-r2 err 'mov.b64 _, {%r, %r2};'
probe mov-b64-r-list-r-r2 err 'mov.b64 %r, {%r, %r2};'
probe mov-b64-list-r-f-d err 'mov.b64 {%r, %f}, %d;'
# PART
probe mov-b64-list-r-bucket-d ok 'mov.b64 {%r, _}, %d;'
probe mov-b64-list-bucket-bucket-d err 'mov.b64 {_, _}, %d;'
# PART
probe mov-b64-list-r-r2-5 ok 'mov.b64 {%r, %r2}, 5;'
probe mov-b64-list-r-r2-r err 'mov.b64 {%r, %r2}, %r;'
# PART
probe mov-b64-list-r-r2-fd ok 'mov.b64 {%r, %r2}, %fd;'
probe mov-b64-list-r-r2-w err 'mov.b64 {%r, %r2}, %w;'
probe mov-b64-list-r-r2-list-r-r2 err 'mov.b64 {%r, %r2}, {%r, %r2};'
# PART
probe mov-b64-list-h-h-h-h-d ok 'mov.b64 {%h, %h, %h, %h}, %d;'
# PART
probe mov-b64-list-v-x-v-y-d ok 'mov.b64 {%v.x, %v.y}, %d;'
# PART
probe mov-b64-list-r-r-d ok 'mov.b64 {%r, %r}, %d;'
# PART
probe mov-b32-list-h-h-r ok 'mov.b32 {%h, %h}, %r;'
# PART
probe mov-b32-list-b-b-b-b-r ok 'mov.b32 {%b, %b, %b, %b}, %r;'
# PART
probe mov-b128-q-list-d-d ok 'mov.b128 %q, {%d, %d};'
# PART
probe mov-b128-q-list-r-r-r-r ok 'mov.b128 %q, {%r, %r, %r, %r};'
# PART
probe mov-b128-list-d-d-q ok 'mov.b128 {%d, %d}, %q;'
# PART
probe mov-b16-bh-list-b-b ok 'mov.b16 %bh, {%b, %b};'
# PART
probe mov-b16-h-list-b-b ok 'mov.b16 %h, {%b, %b};'
probe mov-u64-d-list-r-r2 err 'mov.u64 %d, {%r, %r2};'
probe mov-u32-r-list-h-h err 'mov.u32 %r, {%h, %h};'
probe mov-f64-fd-list-r-r2 err 'mov.f64 %fd, {%r, %r2};'
probe mov-s64-d-list-r-r2 err 'mov.s64 %d, {%r, %r2};'
probe mov-b8-b-list-b err 'mov.b8 %b, {%b};'
# PART
probe if-p-mov-b64-d-list-r-r2 ok '@%p mov.b64 %d, {%r, %r2};'
# PART
probe if-p-mov-b64-list-r-r2-d ok '@%p mov.b64 {%r, %r2}, %d;'
probe mov-b64-d-list-g-g err 'mov.b64 %d, {g, g};'
probe mov-b64-d-list-r err 'mov.b64 %d, {%r};'
probe mov-b128-q-d err 'mov.b128 %q, %d;'
# PART
probe mov-b128-q-1 ok 'mov.b128 %q, 1;'
probe mov-b128-d-q err 'mov.b128 %d, %q;'
# PART
probe mov-b128-q-tid ok 'mov.b128 %q, %tid;'
# PART
probe if-p-mov-b128-q-q ok '@%p mov.b128 %q, %q;'
# PART
probe mov-u32-v-x-k ok 'mov.u32 %v.x, k;'
probe mov-u8-b-k err 'mov.u8 %b, k;'
# STRICTER
probe mov-b128-q-k ok 'mov.b128 %q, k;'
# COARSE: ptxas rejects it ("Program uses 32-bit address ... conflicting with .address_size 64"); the decoder cannot tell g from g+0, which ptxas takes (mov-u32-r-g-plus-0), and says not defined of both
probe mov-u32-r-g err 'mov.u32 %r, g;'
probe mov-f32-f-g err 'mov.f32 %f, g;'
probe mov-u64-d-l ok 'mov.u64 %d, l;'
# a `.param` variable declared in the body: the rules around calls make the module invalid
probe mov-u64-d-pa err 'mov.u64 %d, pa;'
probe mov-u64-d-s ok 'mov.u64 %d, s;'
probe mov-u64-d-c ok 'mov.u64 %d, c;'
probe mov-u64-d-pbuf ok 'mov.u64 %d, pbuf;'
probe mov-pred-p-g err 'mov.pred %p, g;'
# PART
probe mov-u16-h-g ok 'mov.u16 %h, g;'
probe mov-u64-bucket-g err 'mov.u64 _, g;'
probe mov-u64-v-x-g err 'mov.u64 %v.x, g;'
# PART
probe mov-v4-u32-list-r-r2-r-r2-v ok 'mov.v4.u32 {%r, %r2, %r, %r2}, %v;'
# STRICTER
probe mov-v4-f32-list-f-f-f-f-v ok 'mov.v4.f32 {%f, %f, %f, %f}, %v;'
probe mov-v4-u32-list-r-r2-v err 'mov.v4.u32 {%r, %r2}, %v;'
# PART
probe mov-v2-u32-list-r-r2-w ok 'mov.v2.u32 {%r, %r2}, %w;'
# PART
probe mov-v2-u32-list-r-bucket-w ok 'mov.v2.u32 {%r, _}, %w;'
# PART
probe mov-v2-u32-list-r-r2-list-r-r2 ok 'mov.v2.u32 {%r, %r2}, {%r, %r2};'
# PART
probe mov-v2-u32-w-list-r-r2 ok 'mov.v2.u32 %w, {%r, %r2};'
# PART
probe mov-v2-u32-w-list-r-1 ok 'mov.v2.u32 %w, {%r, 1};'
probe mov-v2-u32-w-list-r-f err 'mov.v2.u32 %w, {%r, %f};'
probe mov-v2-u32-w-list-h-h err 'mov.v2.u32 %w, {%h, %h};'
probe mov-v2-u32-w-list-r-r2-r-r2 err 'mov.v2.u32 %w, {%r, %r2, %r, %r2};'
probe mov-v2-u32-list-r-r2-d err 'mov.v2.u32 {%r, %r2}, %d;'
probe mov-v2-u32-r-w err 'mov.v2.u32 %r, %w;'
probe mov-v2-u32-d-w err 'mov.v2.u32 %d, %w;'
probe mov-v2-u32-w-d err 'mov.v2.u32 %w, %d;'
probe mov-v2-u32-w-1-5 err 'mov.v2.u32 %w, 1.5;'
# STRICTER
probe mov-v2-f32-w-w ok 'mov.v2.f32 %w, %w;'
# PART
probe mov-v2-f32-vb-vb ok 'mov.v2.f32 %vb, %vb;'
probe mov-v2-u64-w-w err 'mov.v2.u64 %w, %w;'
probe mov-v2-u64-vd-w err 'mov.v2.u64 %vd, %w;'
probe mov-v2-pred-w-w err 'mov.v2.pred %w, %w;'
# PART
probe mov-v4-u32-v-nctaid ok 'mov.v4.u32 %v, %nctaid;'
# PART
probe mov-v4-u16-list-h-h-h-h-tid ok 'mov.v4.u16 {%h, %h, %h, %h}, %tid;'
probe mov-v4-u32-v-g err 'mov.v4.u32 %v, g;'
probe mov-v4-v4-u32-v-v err 'mov.v4.v4.u32 %v, %v;'
probe mov-v2-v4-u32-v-v err 'mov.v2.v4.u32 %v, %v;'
probe mov-v8-u32-v-v err 'mov.v8.u32 %v, %v;'
probe mov-v2-b128-vd-vd err 'mov.v2.b128 %vd, %vd;'
probe mov-b64-d-list-1-0-2-0 err 'mov.b64 %d, {1.0, 2.0};'
probe mov-b64-d-list-r-1-0 err 'mov.b64 %d, {%r, 1.0};'
# PART
probe mov-b64-d-list-r-0x100000000 ok 'mov.b64 %d, {%r, 0x100000000};'
# PART
probe mov-b32-r-list-h-0x10000 ok 'mov.b32 %r, {%h, 0x10000};'
# PART
probe mov-b32-r-list-h-65535 ok 'mov.b32 %r, {%h, 65535};'
# PART
probe mov-b64-d-list-r-minus1 ok 'mov.b64 %d, {%r, -1};'
# PART
probe mov-b64-list-r-r2-1-5 ok 'mov.b64 {%r, %r2}, 1.5;'
probe mov-b64-list-r-r2-laneid err 'mov.b64 {%r, %r2}, %laneid;'
probe mov-b64-list-r-r2-tid err 'mov.b64 {%r, %r2}, %tid;'
# STRICTER
probe mov-b64-list-r-laneid-d ok 'mov.b64 {%r, %laneid}, %d;'
probe mov-b64-list-r-1-d err 'mov.b64 {%r, 1}, %d;'
probe mov-b64-d-tid err 'mov.b64 %d, %tid;'
# PART
probe mov-b128-q-ntid ok 'mov.b128 %q, %ntid;'
# PART
probe mov-b64-d-list-w-x-w-y ok 'mov.b64 %d, {%w.x, %w.y};'
probe mov-b64-w-w err 'mov.b64 %w, %w;'
probe mov-b64-w-list-r-r2 err 'mov.b64 %w, {%r, %r2};'
probe mov-b64-vd-d err 'mov.b64 %vd, %d;'
probe mov-b128-vd-vd err 'mov.b128 %vd, %vd;'
probe mov-b128-q-list-d err 'mov.b128 %q, {%d};'
# PART
probe mov-b128-q-list-d-bd ok 'mov.b128 %q, {%d, %bd};'
probe mov-b128-q-list-d-fd err 'mov.b128 %q, {%d, %fd};'
# PART
probe mov-b128-list-d-bucket-q ok 'mov.b128 {%d, _}, %q;'
# PART
probe mov-b128-list-r-r-r-r-q ok 'mov.b128 {%r, %r, %r, %r}, %q;'
probe mov-b128-list-h-h-q err 'mov.b128 {%h, %h}, %q;'
# PART
probe mov-b128-list-d-d-5 ok 'mov.b128 {%d, %d}, 5;'
probe mov-b8-b-b err 'mov.b8 %b, %b;'
probe mov-b16-bh-vh err 'mov.b16 %bh, %vh;'
# PART
probe mov-b16-list-b-b-bh ok 'mov.b16 {%b, %b}, %bh;'
# PART
probe mov-b16-list-b-b-h ok 'mov.b16 {%b, %b}, %h;'
# PART
probe mov-b32-list-b-b-b-b-f ok 'mov.b32 {%b, %b, %b, %b}, %f;'
probe mov-b32-vb-r err 'mov.b32 %vb, %r;'
# STRICTER
probe mov-b64-list-r-r2-g ok 'mov.b64 {%r, %r2}, g;'
# STRICTER
probe mov-b64-list-r-r2-k ok 'mov.b64 {%r, %r2}, k;'
probe mov-b64-d-list-k-k err 'mov.b64 %d, {k, k};'
probe mov-b64-d-list-not-p-not-p err 'mov.b64 %d, {!%p, !%p};'
probe mov-f64-fd-g err 'mov.f64 %fd, g;'
probe mov-b64-bd-g ok 'mov.b64 %bd, g;'
probe mov-s64-d-g ok 'mov.s64 %d, g;'
# PART: valid with 32-bit addressing, which the target of the probe does not have
probe mov-b32-br-g err 'mov.b32 %br, g;'
# PART: valid with 32-bit addressing, which the target of the probe does not have
probe mov-s32-s-g err 'mov.s32 %s, g;'
# PART
probe mov-b16-bh-g ok 'mov.b16 %bh, g;'
# PART
probe mov-u64-d-g-at-5 ok 'mov.u64 %d, g[5];'
# PART
probe mov-u64-d-g-at-100 ok 'mov.u64 %d, g[100];'
probe mov-u32-r-g-at-5 err 'mov.u32 %r, g[5];'
# a `.param` variable declared in the body: the rules around calls make the module invalid
probe mov-u64-d-pf err 'mov.u64 %d, pf;'
# a `.param` variable declared in the body: the rules around calls make the module invalid
probe mov-u64-d-big err 'mov.u64 %d, big;'
probe mov-u64-d-n ok 'mov.u64 %d, n;'
probe mov-u64-d-l-plus-4 ok 'mov.u64 %d, l+4;'
probe mov-u64-d-g-plus-100 ok 'mov.u64 %d, g+100;'
probe mov-u64-d-s-plus-4 ok 'mov.u64 %d, s+4;'
probe mov-u64-bd-g ok 'mov.u64 %bd, g;'
probe mov-u64-fd-g err 'mov.u64 %fd, g;'
probe mov-u64-r-g err 'mov.u64 %r, g;'
probe if-p-mov-u64-d-g ok '@%p mov.u64 %d, g;'
# STRICTER
probe mov-b128-q-g ok 'mov.b128 %q, g;'
probe mov-u64-d-at-g err 'mov.u64 %d, [g];'
probe mov-pred-p-r err 'mov.pred %p, %r;'
probe mov-u64-d-p err 'mov.u64 %d, %p;'
# PART
probe mov-u64-d-g-at-r ok 'mov.u64 %d, g[%r];'
probe mov-u64-d-d-at-4 err 'mov.u64 %d, %d[4];'
probe mov-u64-d-k-at-1 err 'mov.u64 %d, k[1];'
probe mov-u64-p-g-at-4 err 'mov.u64 %p, g[4];'
probe mov-f64-fd-g-at-4 err 'mov.f64 %fd, g[4];'
probe mov-u64-bucket-g-at-4 err 'mov.u64 _, g[4];'

## ld: addresses, cache hints and cache policies
#
# A constant address goes with `.local` only, as ptxas has it. The hints are for global
# memory, an L2 eviction priority goes with an access of 256 bits, and a cache policy goes
# with `.L2::cache_hint` and the other way round.

probe ld-global-u32-r-at-5 err 'ld.global.u32 %r, [5];'
probe ld-global-u32-p-at-5 err 'ld.global.u32 %p, [5];'
probe ld-global-u32-bucket-at-5 err 'ld.global.u32 _, [5];'
probe ld-global-u32-f-at-5 err 'ld.global.u32 %f, [5];'
probe ld-global-f32-r-at-5 err 'ld.global.f32 %r, [5];'
probe ld-global-u32-h-at-5 err 'ld.global.u32 %h, [5];'
probe ld-global-u32-r-at-r err 'ld.global.u32 %r, [%r];'
probe ld-global-u32-p-at-r err 'ld.global.u32 %p, [%r];'
probe ld-global-u32-h-at-r-plus-4 err 'ld.global.u32 %h, [%r+4];'
probe ld-global-u32-p-g-at-4 err 'ld.global.u32 %p, g[4];'
probe ld-shared-u32-r-g-at-4 err 'ld.shared.u32 %r, g[4];'
probe ld-global-u32-r-l-at-4 err 'ld.global.u32 %r, l[4];'
probe ld-u32-r-c-at-1 err 'ld.u32 %r, c[1];'
# PART
probe ld-u32-r-g-at-1 ok 'ld.u32 %r, g[1];'
# PART
probe ld-global-u32-r-g-at-100 ok 'ld.global.u32 %r, g[100];'
probe ld-param-u32-r-at-5 err 'ld.param.u32 %r, [5];'
# COARSE: the variable is not an array
probe ld-param-u32-r-pa-at-0 err 'ld.param.u32 %r, pa[0];'
probe ld-const-u32-r-at-5 err 'ld.const.u32 %r, [5];'
# PART
probe ld-local-u32-r-at-5 ok 'ld.local.u32 %r, [5];'
probe ld-shared-u32-r-at-5 err 'ld.shared.u32 %r, [5];'
probe ld-u32-r-at-5 err 'ld.u32 %r, [5];'
probe ld-param-entry-u32-r-at-5 err 'ld.param::entry.u32 %r, [5];'
# PART
probe ld-param-entry-u32-r-at-r ok 'ld.param::entry.u32 %r, [%r];'
# PART
probe ld-param-entry-u32-r-at-d ok 'ld.param::entry.u32 %r, [%d];'
# COARSE: the variable is not an array
probe ld-param-entry-u64-d-pbuf-at-0 err 'ld.param::entry.u64 %d, pbuf[0];'
probe ld-global-u32-r-at-f err 'ld.global.u32 %r, [%f];'
probe ld-global-u32-r-at-p err 'ld.global.u32 %r, [%p];'
probe ld-global-u32-r-at-v-x err 'ld.global.u32 %r, [%v.x];'
# DEVICE: D31, an address register of 16 or 8 bits
probe ld-global-u32-r-at-bh ok 'ld.global.u32 %r, [%bh];'
probe ld-global-u32-r-at-q err 'ld.global.u32 %r, [%q];'
probe ld-global-u32-r-at-minus4 err 'ld.global.u32 %r, [-4];'
probe ld-global-u32-r-at-1-5 err 'ld.global.u32 %r, [1.5];'
probe ld-global-v2-u32-list-r-r2-at-5 err 'ld.global.v2.u32 {%r, %r2}, [5];'
probe ld-global-v2-u32-list-r-p-at-5 err 'ld.global.v2.u32 {%r, %p}, [5];'
# PART
probe ld-global-v2-u32-list-r-r2-g-at-4 ok 'ld.global.v2.u32 {%r, %r2}, g[4];'
probe ld-global-v2-u32-list-r-f-at-r err 'ld.global.v2.u32 {%r, %f}, [%r];'
# PART
probe ld-param-entry-v2-u32-list-v-x-r-at-d ok 'ld.param::entry.v2.u32 {%v.x, %r}, [%d];'
# PART
probe ld-param-entry-v2-b64-list-q-q-at-d ok 'ld.param::entry.v2.b64 {%q, %q}, [%d];'
# PART
probe ld-param-entry-v2-u32-list-r-r2-at-d ok 'ld.param::entry.v2.u32 {%r, %r2}, [%d];'
# PART
probe ld-global-L2-cache-hint-u32-r-at-g-d ok 'ld.global.L2::cache_hint.u32 %r, [g], %d;'
# PART
probe ld-global-L2-cache-hint-u32-r-at-g-bd ok 'ld.global.L2::cache_hint.u32 %r, [g], %bd;'
probe ld-global-L2-cache-hint-u32-r-at-g-r err 'ld.global.L2::cache_hint.u32 %r, [g], %r;'
probe ld-global-L2-cache-hint-u32-r-at-g-fd err 'ld.global.L2::cache_hint.u32 %r, [g], %fd;'
# PART
probe ld-global-L2-cache-hint-u32-r-at-g-5 ok 'ld.global.L2::cache_hint.u32 %r, [g], 5;'
probe ld-global-L2-cache-hint-u32-r-at-g-v err 'ld.global.L2::cache_hint.u32 %r, [g], %v;'
probe ld-global-L2-cache-hint-u32-r-at-g-bucket err 'ld.global.L2::cache_hint.u32 %r, [g], _;'
probe ld-global-L2-cache-hint-u32-r-at-g-at-g err 'ld.global.L2::cache_hint.u32 %r, [g], [g];'
probe ld-global-L2-cache-hint-u32-r-at-g err 'ld.global.L2::cache_hint.u32 %r, [g];'
probe ld-global-u32-r-at-g-d err 'ld.global.u32 %r, [g], %d;'
# PART
probe ld-L2-cache-hint-u32-r-at-g-d ok 'ld.L2::cache_hint.u32 %r, [g], %d;'
probe ld-shared-L2-cache-hint-u32-r-at-s-d err 'ld.shared.L2::cache_hint.u32 %r, [s], %d;'
probe ld-local-L2-cache-hint-u32-r-at-l-d err 'ld.local.L2::cache_hint.u32 %r, [l], %d;'
probe ld-global-L2-cache-hint-u32-p-at-g-d err 'ld.global.L2::cache_hint.u32 %p, [g], %d;'
# PART
probe ld-global-L2-cache-hint-v2-u32-list-r-r2-at-g-d ok 'ld.global.L2::cache_hint.v2.u32 {%r, %r2}, [g], %d;'
probe ld-global-L2-cache-hint-v2-u32-list-r-p-at-g-d err 'ld.global.L2::cache_hint.v2.u32 {%r, %p}, [g], %d;'
# STRICTER: not in the order of the syntax lines
probe ld-global-L2-cache-hint-L1-evict-last-u32-r-at-g-d ok 'ld.global.L2::cache_hint.L1::evict_last.u32 %r, [g], %d;'
probe ld-global-L2-cache-hint-L2-evict-last-u32-r-at-g-d err 'ld.global.L2::cache_hint.L2::evict_last.u32 %r, [g], %d;'
# PART
probe ld-global-L2-cache-hint-L2-64B-u32-r-at-g-d ok 'ld.global.L2::cache_hint.L2::64B.u32 %r, [g], %d;'
# STRICTER: not in the order of the syntax lines
probe ld-global-L2-cache-hint-ca-u32-r-at-g-d ok 'ld.global.L2::cache_hint.ca.u32 %r, [g], %d;'
# PART
probe ld-relaxed-gpu-global-L2-cache-hint-u32-r-at-g-d ok 'ld.relaxed.gpu.global.L2::cache_hint.u32 %r, [g], %d;'
probe ld-volatile-global-L2-cache-hint-u32-r-at-g-d err 'ld.volatile.global.L2::cache_hint.u32 %r, [g], %d;'
# PART
probe ld-weak-global-L2-cache-hint-u32-r-at-g-d ok 'ld.weak.global.L2::cache_hint.u32 %r, [g], %d;'
probe ld-global-L1-evict-last-L1-evict-first-u32-r-at-g err 'ld.global.L1::evict_last.L1::evict_first.u32 %r, [g];'
# PART
probe ld-global-L1-no-allocate-u32-r-at-g ok 'ld.global.L1::no_allocate.u32 %r, [g];'
probe ld-global-L2-evict-last-u32-r-at-g err 'ld.global.L2::evict_last.u32 %r, [g];'
probe ld-global-L2-evict-normal-u32-r-at-g err 'ld.global.L2::evict_normal.u32 %r, [g];'
probe ld-global-L1-evict-last-L2-evict-last-u32-r-at-g err 'ld.global.L1::evict_last.L2::evict_last.u32 %r, [g];'
probe ld-global-L2-evict-last-v2-u32-list-r-r2-at-g err 'ld.global.L2::evict_last.v2.u32 {%r, %r2}, [g];'
# PART
probe ld-global-L2-evict-last-v4-u64-list-d-d-d-d-at-g ok 'ld.global.L2::evict_last.v4.u64 {%d, %d, %d, %d}, [g];'
probe ld-global-L2-evict-last-L2-evict-first-v4-u64-list-d-d-d-d-at-g err 'ld.global.L2::evict_last.L2::evict_first.v4.u64 {%d, %d, %d, %d}, [g];'
# PART
probe ld-L2-evict-last-v4-u64-list-d-d-d-d-at-g ok 'ld.L2::evict_last.v4.u64 {%d, %d, %d, %d}, [g];'
# PART
probe ld-global-L1-evict-last-v4-u64-list-d-d-d-d-at-g ok 'ld.global.L1::evict_last.v4.u64 {%d, %d, %d, %d}, [g];'
probe ld-shared-L1-evict-last-u32-r-at-s err 'ld.shared.L1::evict_last.u32 %r, [s];'
probe ld-local-L1-evict-last-u32-r-at-l err 'ld.local.L1::evict_last.u32 %r, [l];'
probe ld-const-L1-evict-last-u32-r-at-c err 'ld.const.L1::evict_last.u32 %r, [c];'
probe ld-param-L1-evict-last-u32-r-at-pa err 'ld.param.L1::evict_last.u32 %r, [pa];'
# PART
probe ld-L1-evict-last-u32-r-at-g ok 'ld.L1::evict_last.u32 %r, [g];'
probe ld-global-ca-L1-evict-last-u32-r-at-g err 'ld.global.ca.L1::evict_last.u32 %r, [g];'
# PART
probe ld-global-ca-L2-64B-u32-r-at-g ok 'ld.global.ca.L2::64B.u32 %r, [g];'
probe ld-global-L2-64B-L2-128B-u32-r-at-g err 'ld.global.L2::64B.L2::128B.u32 %r, [g];'
# PART
probe ld-global-L2-64B-v2-u32-list-r-r2-at-g ok 'ld.global.L2::64B.v2.u32 {%r, %r2}, [g];'
probe ld-shared-L2-64B-u32-r-at-s err 'ld.shared.L2::64B.u32 %r, [s];'
probe ld-local-L2-64B-u32-r-at-l err 'ld.local.L2::64B.u32 %r, [l];'
# PART
probe ld-L2-64B-u32-r-at-g ok 'ld.L2::64B.u32 %r, [g];'
# PART
probe ld-global-L1-evict-first-L2-64B-u32-r-at-g ok 'ld.global.L1::evict_first.L2::64B.u32 %r, [g];'
# PART
probe ld-volatile-global-L2-64B-u32-r-at-g ok 'ld.volatile.global.L2::64B.u32 %r, [g];'
probe ld-volatile-global-L1-evict-last-u32-r-at-g err 'ld.volatile.global.L1::evict_last.u32 %r, [g];'
probe ld-volatile-global-ca-u32-r-at-g err 'ld.volatile.global.ca.u32 %r, [g];'
probe ld-volatile-shared-L2-64B-u32-r-at-s err 'ld.volatile.shared.L2::64B.u32 %r, [s];'
# PART
probe ld-relaxed-gpu-global-L1-evict-last-u32-r-at-g ok 'ld.relaxed.gpu.global.L1::evict_last.u32 %r, [g];'
# PART
probe ld-relaxed-gpu-global-L2-64B-u32-r-at-g ok 'ld.relaxed.gpu.global.L2::64B.u32 %r, [g];'
probe ld-relaxed-gpu-shared-L1-evict-last-u32-r-at-s err 'ld.relaxed.gpu.shared.L1::evict_last.u32 %r, [s];'
# PART
probe ld-acquire-sys-global-L1-evict-last-u32-r-at-g ok 'ld.acquire.sys.global.L1::evict_last.u32 %r, [g];'
probe ld-mmio-relaxed-sys-global-L1-evict-last-u32-r-at-g err 'ld.mmio.relaxed.sys.global.L1::evict_last.u32 %r, [g];'
probe ld-mmio-relaxed-sys-global-L2-64B-u32-r-at-g err 'ld.mmio.relaxed.sys.global.L2::64B.u32 %r, [g];'
probe ld-mmio-relaxed-sys-global-v2-u32-list-r-r2-at-g err 'ld.mmio.relaxed.sys.global.v2.u32 {%r, %r2}, [g];'
probe ld-mmio-relaxed-sys-global-ca-u32-r-at-g err 'ld.mmio.relaxed.sys.global.ca.u32 %r, [g];'
# PART
probe ld-global-cg-u32-r-at-g ok 'ld.global.cg.u32 %r, [g];'
# PART
probe ld-global-cs-u32-r-at-g ok 'ld.global.cs.u32 %r, [g];'
# PART
probe ld-global-lu-u32-r-at-g ok 'ld.global.lu.u32 %r, [g];'
# PART
probe ld-global-cv-u32-r-at-g ok 'ld.global.cv.u32 %r, [g];'
# PART
probe ld-shared-ca-u32-r-at-s ok 'ld.shared.ca.u32 %r, [s];'
# PART
probe ld-local-ca-u32-r-at-l ok 'ld.local.ca.u32 %r, [l];'
# PART
probe ld-const-ca-u32-r-at-c ok 'ld.const.ca.u32 %r, [c];'
# PART
probe ld-ca-u32-r-at-g ok 'ld.ca.u32 %r, [g];'
# PART
probe ld-weak-global-ca-u32-r-at-g ok 'ld.weak.global.ca.u32 %r, [g];'
# STRICTER: not in the order of the syntax lines
probe ld-global-nc-ca-u32-r-at-g ok 'ld.global.nc.ca.u32 %r, [g];'
probe ld-global-nc-lu-u32-r-at-g err 'ld.global.nc.lu.u32 %r, [g];'
# PART
probe ld-global-nc-L1-evict-last-u32-r-at-g ok 'ld.global.nc.L1::evict_last.u32 %r, [g];'
# PART
probe ld-global-nc-L2-64B-u32-r-at-g ok 'ld.global.nc.L2::64B.u32 %r, [g];'
# PART
probe ld-global-nc-v2-u32-list-r-r2-at-g ok 'ld.global.nc.v2.u32 {%r, %r2}, [g];'
# PART
probe ld-global-nc-L2-cache-hint-u32-r-at-g-d ok 'ld.global.nc.L2::cache_hint.u32 %r, [g], %d;'
probe ld-weak-global-nc-u32-r-at-g err 'ld.weak.global.nc.u32 %r, [g];'
probe ld-volatile-global-nc-u32-r-at-g err 'ld.volatile.global.nc.u32 %r, [g];'
probe ld-relaxed-gpu-global-nc-u32-r-at-g err 'ld.relaxed.gpu.global.nc.u32 %r, [g];'
probe ld-nc-u32-r-at-g err 'ld.nc.u32 %r, [g];'
# PART: `.proxy::readonly` is PTX 9.4, which this ptxas does not know
probe ld-global-u32-proxy-readonly-r-at-g err 'ld.global.u32.proxy::readonly %r, [g];'
# PART: `.proxy::readonly` is PTX 9.4, which this ptxas does not know
probe ld-u32-proxy-readonly-r-at-g err 'ld.u32.proxy::readonly %r, [g];'
probe ld-shared-u32-proxy-readonly-r-at-s err 'ld.shared.u32.proxy::readonly %r, [s];'
# PART
probe ld-global-ca-L2-cache-hint-u32-r-at-g-d ok 'ld.global.ca.L2::cache_hint.u32 %r, [g], %d;'
# PART
probe ld-global-L1-evict-last-L2-cache-hint-L2-64B-u32-r-at-g-d ok 'ld.global.L1::evict_last.L2::cache_hint.L2::64B.u32 %r, [g], %d;'
# PART
probe ld-acquire-gpu-global-L2-cache-hint-u32-r-at-g-d ok 'ld.acquire.gpu.global.L2::cache_hint.u32 %r, [g], %d;'
probe ld-mmio-relaxed-sys-global-L2-cache-hint-u32-r-at-g-d err 'ld.mmio.relaxed.sys.global.L2::cache_hint.u32 %r, [g], %d;'
probe ld-const-L2-cache-hint-u32-r-at-c-d err 'ld.const.L2::cache_hint.u32 %r, [c], %d;'
probe ld-param-L2-cache-hint-u32-r-at-pa-d err 'ld.param.L2::cache_hint.u32 %r, [pa], %d;'
# STRICTER: a constant address is unsigned, 32 bits (6.4.1)
probe ld-local-u32-r-at-minus4 ok 'ld.local.u32 %r, [-4];'
# PART
probe ld-local-u32-r-at-4294967295 ok 'ld.local.u32 %r, [4294967295];'
# STRICTER: a constant address is unsigned, 32 bits (6.4.1)
probe ld-local-u32-r-at-4294967296 ok 'ld.local.u32 %r, [4294967296];'
probe ld-local-u32-r-at-1-5 err 'ld.local.u32 %r, [1.5];'
probe ld-local-u32-p-at-5 err 'ld.local.u32 %p, [5];'
# PART
probe ld-local-v2-u32-list-r-r2-at-16 ok 'ld.local.v2.u32 {%r, %r2}, [16];'
# PART
probe ld-global-u32-r-g-at-r ok 'ld.global.u32 %r, g[%r];'
probe ld-global-u32-r-d-at-4 err 'ld.global.u32 %r, %d[4];'
# PART
probe ld-global-u32-r-g-at-minus1 ok 'ld.global.u32 %r, g[-1];'
probe ld-global-u32-r-g-at-1-5 err 'ld.global.u32 %r, g[1.5];'
probe ld-global-u32-r-k-at-1 err 'ld.global.u32 %r, k[1];'
probe ld-global-u32-r-at-q-plus-4 err 'ld.global.u32 %r, [%q+4];'
# DEVICE: D31, an address register of 16 or 8 bits
probe ld-global-u32-r-at-h-plus-4 ok 'ld.global.u32 %r, [%h+4];'
probe ld-global-u32-r-at-s err 'ld.global.u32 %r, [%s];'
# DEVICE: D31, an address register of 16 or 8 bits
probe ld-global-u32-r-at-b ok 'ld.global.u32 %r, [%b];'
probe ld-param-entry-u64-d-at-pbuf-plus-4 ok 'ld.param::entry.u64 %d, [pbuf+4];'
probe ld-param-entry-u32-r-at-pa err 'ld.param::entry.u32 %r, [pa];'
probe ld-param-entry-u32-r-at-g err 'ld.param::entry.u32 %r, [g];'
# PART
probe ld-param-u32-r-at-d ok 'ld.param.u32 %r, [%d];'
# COARSE: `.param::func` in a kernel
probe ld-param-func-u32-r-at-d err 'ld.param::func.u32 %r, [%d];'

## st: addresses, cache hints and cache policies

probe st-global-u32-at-5-r err 'st.global.u32 [5], %r;'
probe st-global-u32-at-5-p err 'st.global.u32 [5], %p;'
probe st-global-u32-at-5-bucket err 'st.global.u32 [5], _;'
probe st-global-u32-at-5-h err 'st.global.u32 [5], %h;'
probe st-const-u32-at-5-r err 'st.const.u32 [5], %r;'
probe st-param-entry-u32-at-5-r err 'st.param::entry.u32 [5], %r;'
# PART
probe st-global-u32-g-at-4-r ok 'st.global.u32 g[4], %r;'
probe st-global-u32-g-at-4-p err 'st.global.u32 g[4], %p;'
probe st-shared-u32-g-at-4-r err 'st.shared.u32 g[4], %r;'
probe st-global-u32-at-r-r err 'st.global.u32 [%r], %r;'
probe st-global-u32-at-r-fd err 'st.global.u32 [%r], %fd;'
probe st-global-u32-at-r-h err 'st.global.u32 [%r], %h;'
probe st-param-u32-at-5-r err 'st.param.u32 [5], %r;'
probe st-param-u32-g-at-4-r err 'st.param.u32 g[4], %r;'
# COARSE: the variable is not an array
probe st-param-u32-pa-at-0-r err 'st.param.u32 pa[0], %r;'
# PART
probe st-param-u32-at-pa-d ok 'st.param.u32 [pa], %d;'
probe st-global-v2-u32-at-5-list-r-r2 err 'st.global.v2.u32 [5], {%r, %r2};'
probe st-global-v2-u32-at-5-list-r-p err 'st.global.v2.u32 [5], {%r, %p};'
# STRICTER: "Operand b must be in the .reg state space"; a special register is in .sreg
probe st-global-v2-u32-g-at-4-list-r-laneid ok 'st.global.v2.u32 g[4], {%r, %laneid};'
probe st-global-v2-u32-at-r-list-r-f err 'st.global.v2.u32 [%r], {%r, %f};'
# PART
probe st-global-L2-cache-hint-u32-at-g-r-d ok 'st.global.L2::cache_hint.u32 [g], %r, %d;'
probe st-global-L2-cache-hint-u32-at-g-r-r err 'st.global.L2::cache_hint.u32 [g], %r, %r;'
probe st-global-L2-cache-hint-u32-at-g-r err 'st.global.L2::cache_hint.u32 [g], %r;'
probe st-global-L2-cache-hint-u32-at-g-p-d err 'st.global.L2::cache_hint.u32 [g], %p, %d;'
# PART
probe st-global-L2-cache-hint-v2-u32-at-g-list-r-r2-d ok 'st.global.L2::cache_hint.v2.u32 [g], {%r, %r2}, %d;'
probe st-shared-L2-cache-hint-u32-at-s-r-d err 'st.shared.L2::cache_hint.u32 [s], %r, %d;'
# STRICTER: not in the order of the syntax lines
probe st-global-L2-cache-hint-L1-evict-last-u32-at-g-r-d ok 'st.global.L2::cache_hint.L1::evict_last.u32 [g], %r, %d;'
# PART
probe st-global-L1-evict-last-u32-at-g-r ok 'st.global.L1::evict_last.u32 [g], %r;'
# PART
probe st-global-L1-no-allocate-u32-at-g-r ok 'st.global.L1::no_allocate.u32 [g], %r;'
probe st-global-L2-evict-last-u32-at-g-r err 'st.global.L2::evict_last.u32 [g], %r;'
# PART
probe st-global-L2-evict-last-v4-u64-at-g-list-d-d-d-d ok 'st.global.L2::evict_last.v4.u64 [g], {%d, %d, %d, %d};'
probe st-shared-L1-evict-last-u32-at-s-r err 'st.shared.L1::evict_last.u32 [s], %r;'
probe st-local-L1-evict-last-u32-at-l-r err 'st.local.L1::evict_last.u32 [l], %r;'
# PART
probe st-L1-evict-last-u32-at-g-r ok 'st.L1::evict_last.u32 [g], %r;'
probe st-global-wb-L1-evict-last-u32-at-g-r err 'st.global.wb.L1::evict_last.u32 [g], %r;'
# PART
probe st-global-cg-u32-at-g-r ok 'st.global.cg.u32 [g], %r;'
# PART
probe st-global-cs-u32-at-g-r ok 'st.global.cs.u32 [g], %r;'
# PART
probe st-global-wt-u32-at-g-r ok 'st.global.wt.u32 [g], %r;'
# PART
probe st-shared-wb-u32-at-s-r ok 'st.shared.wb.u32 [s], %r;'
# PART
probe st-local-wb-u32-at-l-r ok 'st.local.wb.u32 [l], %r;'
# PART
probe st-wb-u32-at-g-r ok 'st.wb.u32 [g], %r;'
probe st-volatile-global-wb-u32-at-g-r err 'st.volatile.global.wb.u32 [g], %r;'
probe st-volatile-global-L1-evict-last-u32-at-g-r err 'st.volatile.global.L1::evict_last.u32 [g], %r;'
# PART
probe st-relaxed-gpu-global-L1-evict-last-u32-at-g-r ok 'st.relaxed.gpu.global.L1::evict_last.u32 [g], %r;'
probe st-relaxed-gpu-global-wb-u32-at-g-r err 'st.relaxed.gpu.global.wb.u32 [g], %r;'
# PART
probe st-release-gpu-global-L2-cache-hint-u32-at-g-r-d ok 'st.release.gpu.global.L2::cache_hint.u32 [g], %r, %d;'
probe st-volatile-global-L2-cache-hint-u32-at-g-r-d err 'st.volatile.global.L2::cache_hint.u32 [g], %r, %d;'
probe st-mmio-relaxed-sys-global-L1-evict-last-u32-at-g-r err 'st.mmio.relaxed.sys.global.L1::evict_last.u32 [g], %r;'
probe st-mmio-relaxed-sys-global-v2-u32-at-g-list-r-r2 err 'st.mmio.relaxed.sys.global.v2.u32 [g], {%r, %r2};'
# PART
probe st-global-wb-L2-cache-hint-u32-at-g-r-d ok 'st.global.wb.L2::cache_hint.u32 [g], %r, %d;'
# PART
probe st-L2-cache-hint-u32-at-g-r-d ok 'st.L2::cache_hint.u32 [g], %r, %d;'
probe st-local-L2-cache-hint-u32-at-l-r-d err 'st.local.L2::cache_hint.u32 [l], %r, %d;'
# PART
probe st-global-L2-cache-hint-u32-at-g-r-5 ok 'st.global.L2::cache_hint.u32 [g], %r, 5;'
# PART
probe st-global-L2-cache-hint-u32-at-g-r-bd ok 'st.global.L2::cache_hint.u32 [g], %r, %bd;'
probe st-global-L2-cache-hint-u32-at-g-r-fd err 'st.global.L2::cache_hint.u32 [g], %r, %fd;'
# PART
probe st-local-u32-at-5-r ok 'st.local.u32 [5], %r;'
probe st-local-u32-at-5-p err 'st.local.u32 [5], %p;'
probe st-global-u32-at-q-r err 'st.global.u32 [%q], %r;'
# DEVICE: D31, an address register of 16 or 8 bits
probe st-global-u32-at-h-r ok 'st.global.u32 [%h], %r;'

## atom (9.7.15.5): `.add` on global memory with an integer type; examples in Tests/Instructions/Atom.lean

probe atom-global-u32                          ok  'atom.global.add.u32 %r, [%d], %r2;'
# PART: `.shared` memory, or a generic address
probe atom-generic                             ok  'atom.add.u32 %r, [%d], %r2;'
# PART: `.shared` memory, or a generic address
probe atom-shared                              ok  'atom.shared.add.u32 %r, [%d], %r2;'
# PART: `.shared` memory, or a generic address
probe atom-shared-cluster                      ok  'atom.shared::cluster.add.u32 %r, [%d], %r2;'
# PART: `.shared` memory, or a generic address
probe atom-shared-variable                     ok  'atom.shared.add.u32 %r, [s], %r2;'
# PART: `.shared` memory, or a generic address
probe atom-generic-variable                    ok  'atom.add.u32 %r, [g], %r2;'
probe atom-local                               err 'atom.local.add.u32 %r, [%d], %r2;'
probe atom-param                               err 'atom.param.add.u32 %r, [%d], %r2;'
probe atom-const                               err 'atom.const.add.u32 %r, [%d], %r2;'
probe atom-s32                                 ok  'atom.global.add.s32 %s, [%d], %s;'
probe atom-u64                                 ok  'atom.global.add.u64 %d, [%d], %d;'
probe atom-s64                                 err 'atom.global.add.s64 %d, [%d], %d;'
probe atom-u16                                 err 'atom.global.add.u16 %h, [%d], %h;'
probe atom-b32                                 err 'atom.global.add.b32 %br, [%d], %br;'
probe atom-b64                                 err 'atom.global.add.b64 %bd, [%d], %bd;'
probe atom-u8                                  err 'atom.global.add.u8 %b, [%d], %b;'
# PART: a floating-point type
probe atom-f32                                 ok  'atom.global.add.f32 %f, [%d], %f;'
# PART: a floating-point type
probe atom-f64                                 ok  'atom.global.add.f64 %fd, [%d], %fd;'
probe atom-variable                            ok  'atom.global.add.u32 %r, [g], %r2;'
probe atom-variable-offset                     ok  'atom.global.add.u32 %r, [g+4], %r2;'
probe atom-variable-other-space                err 'atom.global.add.u32 %r, [s], %r2;'
probe atom-variable-const                      err 'atom.global.add.u32 %r, [c], %r2;'
probe atom-register-offset                     ok  'atom.global.add.u32 %r, [%d+8], %r2;'
probe atom-constant                            ok  'atom.global.add.u32 %r, [%d], 1;'
probe atom-negative-constant                   ok  'atom.global.add.s32 %s, [%d], -1;'
probe atom-float-constant                      err 'atom.global.add.u32 %r, [%d], 1.0;'
probe atom-constant-address                    err 'atom.global.add.u32 %r, [16], %r2;'
probe atom-relaxed                             ok  'atom.relaxed.global.add.u32 %r, [%d], %r2;'
probe atom-acquire                             ok  'atom.acquire.global.add.u32 %r, [%d], %r2;'
probe atom-release                             ok  'atom.release.global.add.u32 %r, [%d], %r2;'
probe atom-acq_rel-gpu                         ok  'atom.acq_rel.gpu.global.add.u32 %r, [%d], %r2;'
probe atom-scope-only                          ok  'atom.sys.global.add.u32 %r, [%d], %r2;'
# PART: a scope that does not include every thread of the launch
probe atom-cta                                 ok  'atom.relaxed.cta.global.add.u32 %r, [%d], %r2;'
# PART: a scope that does not include every thread of the launch
probe atom-cluster                             ok  'atom.relaxed.cluster.global.add.u32 %r, [%d], %r2;'
probe atom-sem-after-space                     ok  'atom.global.acquire.add.u32 %r, [%d], %r2;'
probe atom-two-sems                            err 'atom.relaxed.acquire.global.add.u32 %r, [%d], %r2;'
probe atom-two-scopes                          err 'atom.gpu.sys.global.add.u32 %r, [%d], %r2;'
probe atom-two-spaces                          err 'atom.global.shared.add.u32 %r, [%d], %r2;'
probe atom-volatile                            err 'atom.volatile.global.add.u32 %r, [%d], %r2;'
probe atom-weak                                err 'atom.weak.global.add.u32 %r, [%d], %r2;'
probe atom-op-first                            ok  'atom.add.global.u32 %r, [%d], %r2;'
probe atom-type-first                          ok  'atom.u32.global.add %r, [%d], %r2;'
probe atom-no-op                               err 'atom.global.u32 %r, [%d], %r2;'
probe atom-no-type                             err 'atom.global.add %r, [%d], %r2;'
probe atom-two-ops                             err 'atom.global.add.inc.u32 %r, [%d], %r2;'
probe atom-two-types                           err 'atom.global.add.u32.s32 %r, [%d], %r2;'
# PART: the bit bucket as destination
probe atom-bucket                              ok  'atom.global.add.u32 _, [%d], %r2;'
# PART: a component of a vector register as destination
probe atom-component-destination               ok  'atom.global.add.u32 %v.x, [%d], %r2;'
probe atom-component-source                    ok  'atom.global.add.u32 %r, [%d], %v.y;'
probe atom-bits-register                       ok  'atom.global.add.u32 %br, [%d], %br;'
probe atom-signed-register                     ok  'atom.global.add.u32 %s, [%d], %s;'
probe atom-wide-destination                    err 'atom.global.add.u32 %d, [%d], %r2;'
probe atom-wide-source                         err 'atom.global.add.u32 %r, [%d], %d;'
probe atom-narrow-source                       err 'atom.global.add.u64 %d, [%d], %r;'
probe atom-float-register                      err 'atom.global.add.u32 %f, [%d], %r2;'
probe atom-float-source                        err 'atom.global.add.u32 %r, [%d], %f;'
probe atom-pred-source                         err 'atom.global.add.u32 %r, [%d], %p;'
probe atom-constant-destination                err 'atom.global.add.u32 1, [%d], %r2;'
# PART: valid with 32-bit addressing, which the target of the probe does not have
probe atom-narrow-address                      err 'atom.global.add.u32 %r, [%r], %r2;'
probe atom-guard                               ok  '@%p atom.global.add.u32 %r, [%d], %r2;'
# PART: a component of a vector register as destination
probe atom-guard-component                     ok  '@%p atom.global.add.u32 %v.x, [%d], %r2;'
probe atom-two-operands                        err 'atom.global.add.u32 %r, [%d];'
probe atom-four-operands                       err 'atom.global.add.u32 %r, [%d], %r2, %r2;'
# PART: an operation other than `.add`
probe atom-inc                                 ok  'atom.global.inc.u32 %r, [%d], %r2;'
# PART: an operation other than `.add`
probe atom-dec                                 ok  'atom.global.dec.u32 %r, [%d], %r2;'
# PART: an operation other than `.add`
probe atom-cas                                 ok  'atom.global.cas.b32 %br, [%d], %br, %br;'
# PART: an operation other than `.add`
probe atom-exch                                ok  'atom.global.exch.b32 %br, [%d], %br;'
# PART: an operation other than `.add`
probe atom-min                                 ok  'atom.global.min.s32 %s, [%d], %s;'
# PART: an operation other than `.add`
probe atom-max                                 ok  'atom.global.max.u32 %r, [%d], %r;'
# PART: an operation other than `.add`
probe atom-and                                 ok  'atom.global.and.b32 %br, [%d], %br;'
# PART: an operation other than `.add`
probe atom-or                                  ok  'atom.global.or.b32 %br, [%d], %br;'
# PART: an operation other than `.add`
probe atom-xor                                 ok  'atom.global.xor.b32 %br, [%d], %br;'
probe atom-noftz                               err 'atom.global.add.noftz.f32 %f, [%d], %f;'
# PART: a floating-point type
probe atom-noftz-f16                           ok  'atom.global.add.noftz.f16 %fh, [%d], %fh;'
# PART: `.L2::cache_hint`
probe atom-cache-hint                          ok  'atom.global.add.L2::cache_hint.u32 %r, [%d], %r2, %d;'
probe atom-cache-hint-no-policy                err 'atom.global.add.L2::cache_hint.u32 %r, [%d], %r2;'
# PART: a floating-point type
probe atom-vector                              ok  'atom.global.add.noftz.v2.f16x2 {%br, %br}, [%d], {%br, %br};'
probe atom-special-register                    err 'atom.global.add.u32 %r, [%d], %laneid;'
probe atom-no-brackets                         err 'atom.global.add.u32 %r, %d, %r2;'
probe atom-rounding                            err 'atom.global.add.rn.u32 %r, [%d], %r2;'
probe atom-sat                                 err 'atom.global.add.sat.s32 %s, [%d], %s;'
probe atom-half-without-noftz                  err 'atom.global.add.f16 %fh, [%d], %fh;'
probe atom-noftz-integer                       err 'atom.global.add.noftz.u32 %r, [%d], %r2;'
# PART: a floating-point type
probe atom-noftz-f16x2                         ok  'atom.global.add.noftz.f16x2 %br, [%d], %br;'
probe atom-noftz-f64                           err 'atom.global.add.noftz.f64 %fd, [%d], %fd;'
probe atom-vector-integer                      err 'atom.global.add.v2.u32 {%r, %r}, [%d], {%r, %r};'
# COARSE: a form with another operation than `.add` is not looked at further
probe atom-noftz-inc                           err 'atom.global.inc.noftz.u32 %r, [%d], %r2;'
probe atom-b128                                err 'atom.global.add.b128 %q, [%d], %q;'
# PART: an operation other than `.add`
probe atom-exch-b128                           ok  'atom.global.exch.b128 %q, [%d], %q;'
# PART: an address register of less than 64 bits
probe atom-address-u16                         ok  'atom.global.add.u32 %r, [%h], %r2;'
probe atom-address-bits                        ok  'atom.global.add.u32 %r, [%bd], %r2;'
probe atom-address-float                       err 'atom.global.add.u32 %r, [%fd], %r2;'
probe atom-address-negative-offset             ok  'atom.global.add.u32 %r, [%d+-4], %r2;'

## isspacep (9.7.10.22); examples in Tests/Instructions/Isspacep.lean

probe isspacep-const                           ok  'isspacep.const %p, %d;'
probe isspacep-global                          ok  'isspacep.global %p, %d;'
probe isspacep-local                           ok  'isspacep.local %p, %d;'
probe isspacep-shared                          ok  'isspacep.shared %p, %d;'
probe isspacep-shared-cta                      ok  'isspacep.shared::cta %p, %d;'
probe isspacep-shared-cluster                  ok  'isspacep.shared::cluster %p, %d;'
probe isspacep-param                           ok  'isspacep.param %p, %d;'
probe isspacep-param-entry                     ok  'isspacep.param::entry %p, %d;'
probe isspacep-bits-register                   ok  'isspacep.shared %p, %bd;'
probe isspacep-component                       ok  'isspacep.global %p, %vd.y;'
# a `.u32` source: "the source address operand must be of type .u32 or .u64"; zero-extended
probe isspacep-u32-local                       ok  'isspacep.local %p, %r;'
probe isspacep-u32-shared                      ok  'isspacep.shared %p, %r;'
probe isspacep-u32-shared-cta                  ok  'isspacep.shared::cta %p, %r;'
probe isspacep-u32-shared-cluster              ok  'isspacep.shared::cluster %p, %r;'
probe isspacep-b32                             ok  'isspacep.shared %p, %br;'
probe isspacep-s32                             ok  'isspacep.local %p, %s;'
# DEVICE: D33. A `.u32` source with `.const`, `.global` and `.param`: the device compares
# the 32 bits with the low 32 bits of the window of `.const` and `.param`
probe isspacep-u32-const                       ok  'isspacep.const %p, %r;'
# DEVICE: D33
probe isspacep-u32-global                      ok  'isspacep.global %p, %r;'
# DEVICE: D33
probe isspacep-u32-param                       ok  'isspacep.param %p, %r;'
# DEVICE: D33
probe isspacep-u32-param-entry                 ok  'isspacep.param::entry %p, %br;'
probe isspacep-guard                           ok  '@%p2 isspacep.global %p, %d;'
probe isspacep-guard-negated                   ok  '@!%p2 isspacep.shared::cluster %p, %d;'
probe isspacep-guard-self                      ok  '@%p isspacep.param %p, %d;'
probe isspacep-u16                             err 'isspacep.global %p, %h;'
probe isspacep-u8                              err 'isspacep.local %p, %b;'
probe isspacep-b128                            err 'isspacep.global %p, %q;'
probe isspacep-float-register                  err 'isspacep.global %p, %fd;'
probe isspacep-f32-register                    err 'isspacep.shared %p, %f;'
probe isspacep-predicate-source                err 'isspacep.global %p, %p2;'
probe isspacep-negated-source                  err 'isspacep.global %p, !%p2;'
probe isspacep-vector                          err 'isspacep.global %p, %vd;'
probe isspacep-special-register                err 'isspacep.global %p, %clock64;'
probe isspacep-variable                        err 'isspacep.global %p, g;'
probe isspacep-shared-variable                 err 'isspacep.shared %p, s;'
probe isspacep-param-variable                  err 'isspacep.param %p, pbuf;'
probe isspacep-function                        err 'isspacep.global %p, inc;'
probe isspacep-kernel                          err 'isspacep.global %p, k;'
probe isspacep-address-operand                 err 'isspacep.global %p, [%d];'
# an integer constant (4.5, 6.1), read as a generic address of 64 bits
probe isspacep-constant                        ok  'isspacep.global %p, 4096;'
probe isspacep-constant-negative               ok  'isspacep.const %p, -1;'
probe isspacep-float-constant                  err 'isspacep.global %p, 0f3f800000;'
# STRICTER: a register with an offset is an address expression, for which the section has
# no production (such expressions are operands of the memory instructions, mov and cvta)
probe isspacep-register-offset                 ok  'isspacep.global %p, %d+4;'
# STRICTER: the same with a name and an offset (a name alone ptxas rejects)
probe isspacep-variable-offset                 ok  'isspacep.global %p, g+4;'
# STRICTER: the same with `.const`
probe isspacep-const-variable-offset           ok  'isspacep.const %p, c+4;'
probe isspacep-array-element                   err 'isspacep.shared %p, s[2];'
probe isspacep-destination-u64                 err 'isspacep.global %d, %d;'
probe isspacep-destination-u32                 err 'isspacep.global %r, %d;'
probe isspacep-destination-component           err 'isspacep.global %vd.x, %d;'
probe isspacep-destination-bucket              err 'isspacep.global %_, %d;'
probe isspacep-destination-negated             err 'isspacep.global !%p2, %d;'
probe isspacep-destination-pair                err 'isspacep.global %p|%p2, %d;'
probe isspacep-three-operands                  err 'isspacep.global %p, %d, %d;'
probe isspacep-one-operand                     err 'isspacep.global %p;'
probe isspacep-no-space                        err 'isspacep %p, %d;'
probe isspacep-two-spaces                      err 'isspacep.global.shared %p, %d;'
probe isspacep-space-twice                     err 'isspacep.global.global %p, %d;'
probe isspacep-type                            err 'isspacep.global.u64 %p, %d;'
probe isspacep-type-first                      err 'isspacep.u64.global %p, %d;'
probe isspacep-param-func                      err 'isspacep.param::func %p, %d;'
probe isspacep-global-cta                      err 'isspacep.global::cta %p, %d;'
probe isspacep-shared-cta-cluster              err 'isspacep.shared::cta::cluster %p, %d;'
probe isspacep-generic                         err 'isspacep.generic %p, %d;'
probe isspacep-to                              err 'isspacep.to.global %p, %d;'
probe isspacep-ftz                             err 'isspacep.global.ftz %p, %d;'
TARGET=sm_80 probe isspacep-shared-cluster-sm80 err 'isspacep.shared::cluster %p, %d;'
TARGET=sm_80 probe isspacep-param-sm80         ok  'isspacep.param %p, %d;'

## cvta (9.7.10.23); examples in Tests/Instructions/Cvta.lean

probe cvta-global                              ok  'cvta.global.u64 %d, %d;'
probe cvta-const                               ok  'cvta.const.u64 %d, %d;'
probe cvta-local                               ok  'cvta.local.u64 %d, %d;'
probe cvta-shared                              ok  'cvta.shared.u64 %d, %d;'
probe cvta-shared-cta                          ok  'cvta.shared::cta.u64 %d, %d;'
probe cvta-shared-cluster                      ok  'cvta.shared::cluster.u64 %d, %d;'
probe cvta-param                               ok  'cvta.param.u64 %d, %d;'
probe cvta-param-entry                         ok  'cvta.param::entry.u64 %d, %d;'
probe cvta-to-global                           ok  'cvta.to.global.u64 %d, %d;'
probe cvta-to-const                            ok  'cvta.to.const.u64 %d, %d;'
probe cvta-to-local                            ok  'cvta.to.local.u64 %d, %d;'
probe cvta-to-shared                           ok  'cvta.to.shared.u64 %d, %d;'
probe cvta-to-shared-cta                       ok  'cvta.to.shared::cta.u64 %d, %d;'
probe cvta-to-shared-cluster                   ok  'cvta.to.shared::cluster.u64 %d, %d;'
probe cvta-to-param                            ok  'cvta.to.param.u64 %d, %d;'
probe cvta-to-param-entry                      ok  'cvta.to.param::entry.u64 %d, %d;'
# `.u32` with `.address_size 64`: ptxas takes it as 32-bit addressing, which it does not
# compile ("32-Bit ABI ... is not supported on sm_90 or higher architectures"); invalid
probe cvta-global-u32                          err 'cvta.global.u32 %r, %r2;'
probe cvta-to-shared-u32                       err 'cvta.to.shared.u32 %r, %r2;'
probe cvta-shared-u32-variable                 err 'cvta.shared.u32 %r, s;'
probe cvta-u32-wide-source                     err 'cvta.to.shared.u32 %r, %d;'
probe cvta-u64-narrow-source                   err 'cvta.shared.u64 %d, %r;'
# the examples of the section with `.u64`, `cvta.param.u64 ptr,pvar;` and
# `cvta.to.param::entry.u64 epptr, ptr;`
probe cvta-example-param                       ok  'cvta.param.u64 %d, pbuf;'
probe cvta-example-to-param-entry              ok  'cvta.to.param::entry.u64 %d, %d;'
# the other examples of the section, with `.u32`: invalid with `.address_size 64`, as above
probe cvta-example-const-u32                   err 'cvta.const.u32 %r, c;'
probe cvta-example-shared-cta-u32              err 'cvta.shared::cta.u32 %r, s+4;'

## cvta: variables

probe cvta-global-variable                     ok  'cvta.global.u64 %d, g;'
probe cvta-global-variable-offset              ok  'cvta.global.u64 %d, g+8;'
probe cvta-const-variable                      ok  'cvta.const.u64 %d, c;'
probe cvta-const-variable-offset               ok  'cvta.const.u64 %d, c+8;'
probe cvta-local-variable                      ok  'cvta.local.u64 %d, l;'
probe cvta-local-variable-negative             ok  'cvta.local.u64 %d, l+-8;'
probe cvta-local-variable-past                 ok  'cvta.local.u64 %d, l+64;'
probe cvta-shared-variable                     ok  'cvta.shared.u64 %d, s;'
probe cvta-shared-variable-offset              ok  'cvta.shared.u64 %d, s+4;'
probe cvta-shared-cta-variable                 ok  'cvta.shared::cta.u64 %d, s+4;'
probe cvta-shared-cluster-variable             ok  'cvta.shared::cluster.u64 %d, s;'
probe cvta-param-variable                      ok  'cvta.param.u64 %d, n;'
probe cvta-param-variable-offset               ok  'cvta.param.u64 %d, pbuf+4;'
probe cvta-param-entry-variable                ok  'cvta.param::entry.u64 %d, pbuf;'
# a `.param` variable the kernel declares in its body: the rules around calls refuse it
# outside a call
probe cvta-param-body-variable                 err 'cvta.param.u64 %d, pa;'
# a parameter of a device function: the program says undefined
probem cvta-param-function-parameter           ok  '.func fp (.param .u64 a) { .reg .u64 %e; cvta.param.u64 %e, a; ret; }' ''
probe cvta-variable-of-global                  err 'cvta.shared.u64 %d, g;'
probe cvta-variable-of-shared                  err 'cvta.global.u64 %d, s;'
probe cvta-variable-of-local                   err 'cvta.const.u64 %d, l;'
probe cvta-variable-of-const                   err 'cvta.local.u64 %d, c;'
probe cvta-variable-of-param                   err 'cvta.global.u64 %d, pbuf;'
probe cvta-to-variable                         err 'cvta.to.global.u64 %d, g;'
probe cvta-to-shared-variable                  err 'cvta.to.shared.u64 %d, s;'
# STRICTER: ptxas takes a name with an offset as the source of `cvta.to`, also of another
# space; the syntax has a register
probe cvta-to-variable-offset                  ok  'cvta.to.global.u64 %d, s+4;'
# STRICTER: the same with the name of a function
probe cvta-to-function                         ok  'cvta.to.global.u64 %d, inc;'
probe cvta-function                            err 'cvta.global.u64 %d, inc;'
probe cvta-kernel                              err 'cvta.global.u64 %d, k;'
probe cvta-offset-negative                     ok  'cvta.shared.u64 %d, s+-4;'
probe cvta-offset-largest                      ok  'cvta.shared.u64 %d, s+2147483647;'
# An offset outside the signed 32-bit range: the limit of 6.4.1 is that of an address in
# brackets; the section has "a variable ... with an optional offset"
probe cvta-offset-2-31                         ok  'cvta.shared.u64 %d, s+2147483648;'
probe cvta-offset-2-32                         ok  'cvta.global.u64 %d, g+4294967296;'
probe cvta-offset-minus-2-32                   ok  'cvta.global.u64 %d, g+-4294967296;'

## cvta: rules of the module (Cvta.moduleError, applied by Instructions.checkModule)

# A kernel parameter `.ptr.const` forbids `cvta.const` and `cvta.to.const` in the whole module
probem cvta-ptr-const                          err '.const .u32 cv; .visible .entry k0(.param .u64 .ptr.const .align 4 buf) { ret; }' 'cvta.const.u64 %d, cv;'
probem cvta-ptr-const-register                 err '.visible .entry k0(.param .u64 .ptr.const .align 4 buf) { ret; }' 'cvta.const.u64 %d, %d;'
probem cvta-to-ptr-const                       err '.visible .entry k0(.param .u64 .ptr.const .align 4 buf) { ret; }' 'cvta.to.const.u64 %d, %d;'
probem cvta-ptr-const-later                    err '' 'cvta.const.u64 %d, %d; } .visible .entry k0(.param .u64 .ptr.const .align 4 buf) {'
probem cvta-ptr-const-global                   ok  '.visible .entry k0(.param .u64 .ptr.const .align 4 buf) { ret; }' 'cvta.global.u64 %d, %d;'
probem cvta-ptr-const-local                    ok  '.visible .entry k0(.param .u64 .ptr.const .align 4 buf) { ret; }' 'cvta.to.local.u64 %d, %d;'
probem cvta-ptr-global-const                   ok  '.visible .entry k0(.param .u64 .ptr.global .align 4 buf) { ret; }' 'cvta.const.u64 %d, %d;'
probem cvta-ptr-generic-const                  ok  '.visible .entry k0(.param .u64 .ptr .align 4 buf) { ret; }' 'cvta.const.u64 %d, %d;'
# STRICTER: a variable of an opaque type, whose uses 5.3 limits to the texture, surface and
# query instructions and `mov`
probem cvta-texref                             ok  '.global .texref tex_a;' 'cvta.global.u64 %d, tex_a;'
# STRICTER: the same with an offset
probem cvta-texref-offset                      ok  '.global .texref tex_a;' 'cvta.global.u64 %d, tex_a+8;'
# STRICTER: the same with a `.surfref`
probem cvta-surfref                            ok  '.global .surfref surf_a;' 'cvta.global.u64 %d, surf_a;'
# STRICTER: the same with an offset
probem cvta-surfref-offset                     ok  '.global .surfref surf_a;' 'cvta.global.u64 %d, surf_a+8;'
# STRICTER: the same with a `.samplerref`, which needs texmode_independent
TEXMODE=texmode_independent probem cvta-samplerref ok '.global .samplerref smp_a;' 'cvta.global.u64 %d, smp_a;'
# STRICTER: the same with an offset
TEXMODE=texmode_independent probem cvta-samplerref-offset ok '.global .samplerref smp_a;' 'cvta.global.u64 %d, smp_a+8;'
# STRICTER: a `.samplerref` kernel parameter as the source of `cvta.param`
TEXMODE=texmode_independent probem cvta-param-samplerref ok '.visible .entry k0(.param .samplerref smp) { .reg .u64 %e; cvta.param.u64 %e, smp; ret; }' ''

## cvta: operands

probe cvta-bits-registers                      ok  'cvta.global.u64 %bd, %bd;'
probe cvta-to-bits-registers                   ok  'cvta.to.shared.u64 %bd, %d;'
probe cvta-component-destination               ok  'cvta.global.u64 %vd.x, %d;'
probe cvta-component-source                    ok  'cvta.to.global.u64 %d, %vd.y;'
probe cvta-guard                               ok  '@%p cvta.to.global.u64 %d, %d;'
probe cvta-guard-negated                       ok  '@!%p cvta.shared.u64 %d, s;'
probe cvta-guard-component-source              ok  '@%p cvta.global.u64 %d, %vd.x;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/cvta.py`).
probe cvta-guard-component                     ok  '@%p cvta.to.global.u64 %vd.y, %d;'
# DEVICE: D1. The first component is refused with the others (`Sem.guardSafe`).
probe cvta-guard-first-component               ok  '@%p cvta.global.u64 %vd.x, %d;'
probe cvta-float-register                      err 'cvta.global.u64 %d, %fd;'
probe cvta-narrow-destination                  err 'cvta.global.u64 %r, %d;'
probe cvta-wide-register                       err 'cvta.global.u64 %d, %q;'
probe cvta-vector                              err 'cvta.global.u64 %vd, %vd;'
probe cvta-special-register                    err 'cvta.global.u64 %d, %clock64;'
probe cvta-predicate                           err 'cvta.global.u64 %d, %p;'
probe cvta-bucket-destination                  err 'cvta.global.u64 _, %d;'
probe cvta-bucket-source                       err 'cvta.global.u64 %d, _;'
probe cvta-address-operand                     err 'cvta.shared.u64 %d, [s];'
probe cvta-three-operands                      err 'cvta.global.u64 %d, %d, %d;'
probe cvta-one-operand                         err 'cvta.global.u64 %d;'
# STRICTER: `a` is a register (the syntax: "source address in register a")
probe cvta-constant                            ok  'cvta.global.u64 %d, 4096;'
# STRICTER: the same with `.to`
probe cvta-to-constant                         ok  'cvta.to.global.u64 %d, 4096;'
# STRICTER: a register with an offset is no operand of the syntax
probe cvta-register-offset                     ok  'cvta.shared.u64 %d, %d+4;'
# STRICTER: the same with `.to`
probe cvta-to-register-offset                  ok  'cvta.to.shared.u64 %d, %d+4;'
# STRICTER: an array element is no operand of the syntax, which has `var` and `var+imm`
probe cvta-array-element                       ok  'cvta.shared.u64 %d, s[2];'

## cvta: modifiers

probe cvta-no-space                            err 'cvta.u64 %d, %d;'
probe cvta-to-no-space                         err 'cvta.to.u64 %d, %d;'
probe cvta-no-size                             err 'cvta.global %d, %d;'
# STRICTER: the syntax has the state space before the size
probe cvta-size-first                          ok  'cvta.u64.global %d, %d;'
# STRICTER: the same with `.to`
probe cvta-to-size-first                       ok  'cvta.to.u64.global %d, %d;'
probe cvta-to-after-space                      err 'cvta.global.to.u64 %d, %d;'
probe cvta-to-twice                            err 'cvta.to.to.global.u64 %d, %d;'
probe cvta-two-spaces                          err 'cvta.global.shared.u64 %d, %d;'
probe cvta-space-twice                         err 'cvta.global.global.u64 %d, %d;'
probe cvta-size-twice                          err 'cvta.global.u64.u64 %d, %d;'
probe cvta-s64                                 err 'cvta.global.s64 %d, %d;'
probe cvta-b64                                 err 'cvta.global.b64 %d, %d;'
probe cvta-param-func                          err 'cvta.param::func.u64 %d, %d;'
probe cvta-to-param-func                       err 'cvta.to.param::func.u64 %d, %d;'
probe cvta-global-cta                          err 'cvta.global::cta.u64 %d, %d;'
probe cvta-shared-cta-cluster                  err 'cvta.shared::cta::cluster.u64 %d, %d;'
probe cvta-ftz                                 err 'cvta.global.ftz.u64 %d, %d;'
probe cvta-volatile                            err 'cvta.to.global.volatile.u64 %d, %d;'
probe cvta-vector-size                         err 'cvta.global.v2.u64 %d, %d;'
# TARGET: `::cluster` requires `sm_90` (the decoder accepts it and names a feature)
TARGET=sm_80 probe cvta-shared-cluster-sm80     err 'cvta.shared::cluster.u64 %d, %d;'
TARGET=sm_90 probe cvta-shared-cluster-sm90     ok  'cvta.shared::cluster.u64 %d, %d;'
TARGET=sm_80 probe cvta-param-sm80              ok  'cvta.param.u64 %d, %d;'

## cvt between integer types (9.7.10.24); examples in Tests/Instructions/Cvt.lean

probe cvt-u8-u8                              ok  'cvt.u8.u8 %b, %b;'
probe cvt-u8-u16                             ok  'cvt.u8.u16 %b, %h;'
probe cvt-u8-u32                             ok  'cvt.u8.u32 %b, %r;'
probe cvt-u8-u64                             ok  'cvt.u8.u64 %b, %d;'
probe cvt-u8-s8                              ok  'cvt.u8.s8 %b, %b;'
probe cvt-u8-s16                             ok  'cvt.u8.s16 %b, %sh;'
probe cvt-u8-s32                             ok  'cvt.u8.s32 %b, %s;'
probe cvt-u8-s64                             ok  'cvt.u8.s64 %b, %d;'
probe cvt-u16-u8                             ok  'cvt.u16.u8 %h, %b;'
probe cvt-u16-u16                            ok  'cvt.u16.u16 %h, %h;'
probe cvt-u16-u32                            ok  'cvt.u16.u32 %h, %r;'
probe cvt-u16-u64                            ok  'cvt.u16.u64 %h, %d;'
probe cvt-u16-s8                             ok  'cvt.u16.s8 %h, %b;'
probe cvt-u16-s16                            ok  'cvt.u16.s16 %h, %sh;'
probe cvt-u16-s32                            ok  'cvt.u16.s32 %h, %s;'
probe cvt-u16-s64                            ok  'cvt.u16.s64 %h, %d;'
probe cvt-u32-u8                             ok  'cvt.u32.u8 %r, %b;'
probe cvt-u32-u16                            ok  'cvt.u32.u16 %r, %h;'
probe cvt-u32-u32                            ok  'cvt.u32.u32 %r, %r;'
probe cvt-u32-u64                            ok  'cvt.u32.u64 %r, %d;'
probe cvt-u32-s8                             ok  'cvt.u32.s8 %r, %b;'
probe cvt-u32-s16                            ok  'cvt.u32.s16 %r, %sh;'
probe cvt-u32-s32                            ok  'cvt.u32.s32 %r, %s;'
probe cvt-u32-s64                            ok  'cvt.u32.s64 %r, %d;'
probe cvt-u64-u8                             ok  'cvt.u64.u8 %d, %b;'
probe cvt-u64-u16                            ok  'cvt.u64.u16 %d, %h;'
probe cvt-u64-u32                            ok  'cvt.u64.u32 %d, %r;'
probe cvt-u64-u64                            ok  'cvt.u64.u64 %d, %d;'
probe cvt-u64-s8                             ok  'cvt.u64.s8 %d, %b;'
probe cvt-u64-s16                            ok  'cvt.u64.s16 %d, %sh;'
probe cvt-u64-s32                            ok  'cvt.u64.s32 %d, %s;'
probe cvt-u64-s64                            ok  'cvt.u64.s64 %d, %d;'
probe cvt-s8-u8                              ok  'cvt.s8.u8 %b, %b;'
probe cvt-s8-u16                             ok  'cvt.s8.u16 %b, %h;'
probe cvt-s8-u32                             ok  'cvt.s8.u32 %b, %r;'
probe cvt-s8-u64                             ok  'cvt.s8.u64 %b, %d;'
probe cvt-s8-s8                              ok  'cvt.s8.s8 %b, %b;'
probe cvt-s8-s16                             ok  'cvt.s8.s16 %b, %sh;'
probe cvt-s8-s32                             ok  'cvt.s8.s32 %b, %s;'
probe cvt-s8-s64                             ok  'cvt.s8.s64 %b, %d;'
probe cvt-s16-u8                             ok  'cvt.s16.u8 %sh, %b;'
probe cvt-s16-u16                            ok  'cvt.s16.u16 %sh, %h;'
probe cvt-s16-u32                            ok  'cvt.s16.u32 %sh, %r;'
probe cvt-s16-u64                            ok  'cvt.s16.u64 %sh, %d;'
probe cvt-s16-s8                             ok  'cvt.s16.s8 %sh, %b;'
probe cvt-s16-s16                            ok  'cvt.s16.s16 %sh, %sh;'
probe cvt-s16-s32                            ok  'cvt.s16.s32 %sh, %s;'
probe cvt-s16-s64                            ok  'cvt.s16.s64 %sh, %d;'
probe cvt-s32-u8                             ok  'cvt.s32.u8 %s, %b;'
probe cvt-s32-u16                            ok  'cvt.s32.u16 %s, %h;'
probe cvt-s32-u32                            ok  'cvt.s32.u32 %s, %r;'
probe cvt-s32-u64                            ok  'cvt.s32.u64 %s, %d;'
probe cvt-s32-s8                             ok  'cvt.s32.s8 %s, %b;'
probe cvt-s32-s16                            ok  'cvt.s32.s16 %s, %sh;'
probe cvt-s32-s32                            ok  'cvt.s32.s32 %s, %s;'
probe cvt-s32-s64                            ok  'cvt.s32.s64 %s, %d;'
probe cvt-s64-u8                             ok  'cvt.s64.u8 %d, %b;'
probe cvt-s64-u16                            ok  'cvt.s64.u16 %d, %h;'
probe cvt-s64-u32                            ok  'cvt.s64.u32 %d, %r;'
probe cvt-s64-u64                            ok  'cvt.s64.u64 %d, %d;'
probe cvt-s64-s8                             ok  'cvt.s64.s8 %d, %b;'
probe cvt-s64-s16                            ok  'cvt.s64.s16 %d, %sh;'
probe cvt-s64-s32                            ok  'cvt.s64.s32 %d, %s;'
probe cvt-s64-s64                            ok  'cvt.s64.s64 %d, %d;'
probe cvt-sat-u8-u8                          err 'cvt.sat.u8.u8 %b, %b;'
probe cvt-sat-u8-u16                         ok  'cvt.sat.u8.u16 %b, %h;'
probe cvt-sat-u8-u32                         ok  'cvt.sat.u8.u32 %b, %r;'
probe cvt-sat-u8-u64                         ok  'cvt.sat.u8.u64 %b, %d;'
probe cvt-sat-u8-s8                          ok  'cvt.sat.u8.s8 %b, %b;'
probe cvt-sat-u8-s16                         ok  'cvt.sat.u8.s16 %b, %sh;'
probe cvt-sat-u8-s32                         ok  'cvt.sat.u8.s32 %b, %s;'
probe cvt-sat-u8-s64                         ok  'cvt.sat.u8.s64 %b, %d;'
probe cvt-sat-u16-u8                         err 'cvt.sat.u16.u8 %h, %b;'
probe cvt-sat-u16-u16                        err 'cvt.sat.u16.u16 %h, %h;'
probe cvt-sat-u16-u32                        ok  'cvt.sat.u16.u32 %h, %r;'
probe cvt-sat-u16-u64                        ok  'cvt.sat.u16.u64 %h, %d;'
probe cvt-sat-u16-s8                         ok  'cvt.sat.u16.s8 %h, %b;'
probe cvt-sat-u16-s16                        ok  'cvt.sat.u16.s16 %h, %sh;'
probe cvt-sat-u16-s32                        ok  'cvt.sat.u16.s32 %h, %s;'
probe cvt-sat-u16-s64                        ok  'cvt.sat.u16.s64 %h, %d;'
probe cvt-sat-u32-u8                         err 'cvt.sat.u32.u8 %r, %b;'
probe cvt-sat-u32-u16                        err 'cvt.sat.u32.u16 %r, %h;'
probe cvt-sat-u32-u32                        err 'cvt.sat.u32.u32 %r, %r;'
probe cvt-sat-u32-u64                        ok  'cvt.sat.u32.u64 %r, %d;'
probe cvt-sat-u32-s8                         ok  'cvt.sat.u32.s8 %r, %b;'
probe cvt-sat-u32-s16                        ok  'cvt.sat.u32.s16 %r, %sh;'
probe cvt-sat-u32-s32                        ok  'cvt.sat.u32.s32 %r, %s;'
probe cvt-sat-u32-s64                        ok  'cvt.sat.u32.s64 %r, %d;'
probe cvt-sat-u64-u8                         err 'cvt.sat.u64.u8 %d, %b;'
probe cvt-sat-u64-u16                        err 'cvt.sat.u64.u16 %d, %h;'
probe cvt-sat-u64-u32                        err 'cvt.sat.u64.u32 %d, %r;'
probe cvt-sat-u64-u64                        err 'cvt.sat.u64.u64 %d, %d;'
probe cvt-sat-u64-s8                         ok  'cvt.sat.u64.s8 %d, %b;'
probe cvt-sat-u64-s16                        ok  'cvt.sat.u64.s16 %d, %sh;'
probe cvt-sat-u64-s32                        ok  'cvt.sat.u64.s32 %d, %s;'
probe cvt-sat-u64-s64                        ok  'cvt.sat.u64.s64 %d, %d;'
probe cvt-sat-s8-u8                          ok  'cvt.sat.s8.u8 %b, %b;'
probe cvt-sat-s8-u16                         ok  'cvt.sat.s8.u16 %b, %h;'
probe cvt-sat-s8-u32                         ok  'cvt.sat.s8.u32 %b, %r;'
probe cvt-sat-s8-u64                         ok  'cvt.sat.s8.u64 %b, %d;'
probe cvt-sat-s8-s8                          err 'cvt.sat.s8.s8 %b, %b;'
probe cvt-sat-s8-s16                         ok  'cvt.sat.s8.s16 %b, %sh;'
probe cvt-sat-s8-s32                         ok  'cvt.sat.s8.s32 %b, %s;'
probe cvt-sat-s8-s64                         ok  'cvt.sat.s8.s64 %b, %d;'
probe cvt-sat-s16-u8                         err 'cvt.sat.s16.u8 %sh, %b;'
probe cvt-sat-s16-u16                        ok  'cvt.sat.s16.u16 %sh, %h;'
probe cvt-sat-s16-u32                        ok  'cvt.sat.s16.u32 %sh, %r;'
probe cvt-sat-s16-u64                        ok  'cvt.sat.s16.u64 %sh, %d;'
probe cvt-sat-s16-s8                         err 'cvt.sat.s16.s8 %sh, %b;'
probe cvt-sat-s16-s16                        err 'cvt.sat.s16.s16 %sh, %sh;'
probe cvt-sat-s16-s32                        ok  'cvt.sat.s16.s32 %sh, %s;'
probe cvt-sat-s16-s64                        ok  'cvt.sat.s16.s64 %sh, %d;'
probe cvt-sat-s32-u8                         err 'cvt.sat.s32.u8 %s, %b;'
probe cvt-sat-s32-u16                        err 'cvt.sat.s32.u16 %s, %h;'
probe cvt-sat-s32-u32                        ok  'cvt.sat.s32.u32 %s, %r;'
probe cvt-sat-s32-u64                        ok  'cvt.sat.s32.u64 %s, %d;'
probe cvt-sat-s32-s8                         err 'cvt.sat.s32.s8 %s, %b;'
probe cvt-sat-s32-s16                        err 'cvt.sat.s32.s16 %s, %sh;'
probe cvt-sat-s32-s32                        err 'cvt.sat.s32.s32 %s, %s;'
probe cvt-sat-s32-s64                        ok  'cvt.sat.s32.s64 %s, %d;'
probe cvt-sat-s64-u8                         err 'cvt.sat.s64.u8 %d, %b;'
probe cvt-sat-s64-u16                        err 'cvt.sat.s64.u16 %d, %h;'
probe cvt-sat-s64-u32                        err 'cvt.sat.s64.u32 %d, %r;'
probe cvt-sat-s64-u64                        ok  'cvt.sat.s64.u64 %d, %d;'
probe cvt-sat-s64-s8                         err 'cvt.sat.s64.s8 %d, %b;'
probe cvt-sat-s64-s16                        err 'cvt.sat.s64.s16 %d, %sh;'
probe cvt-sat-s64-s32                        err 'cvt.sat.s64.s32 %d, %s;'
probe cvt-sat-s64-s64                        err 'cvt.sat.s64.s64 %d, %d;'
probe cvt-wide-source                        ok  'cvt.u32.u8 %r, %d;'
probe cvt-wide-destination                   ok  'cvt.s16.u32 %r, %r2;'
probe cvt-wide-both                          ok  'cvt.u8.s8 %d, %r;'
probe cvt-narrow-source                      err 'cvt.u64.u32 %d, %h;'
probe cvt-narrow-destination                 err 'cvt.u64.u32 %r, %r;'
probe cvt-bits-source                        ok  'cvt.u64.u32 %d, %br;'
probe cvt-bits-destination                   ok  'cvt.u64.u32 %bd, %r;'
probe cvt-bits-wide                          ok  'cvt.u16.u8 %br, %bd;'
probe cvt-float-source-register              err 'cvt.u64.u32 %d, %f;'
probe cvt-float-destination-register         err 'cvt.u64.u32 %fd, %r;'
probe cvt-pred-source                        err 'cvt.u32.u8 %r, %p;'
probe cvt-constant                           ok  'cvt.u64.u32 %d, 5;'
probe cvt-negative-constant                  ok  'cvt.s64.s32 %d, -5;'
probe cvt-large-constant                     ok  'cvt.u64.u8 %d, 300;'
probe cvt-float-constant                     err 'cvt.u64.u32 %d, 1.0;'
probe cvt-special-register                   ok  'cvt.u64.u32 %d, %tid.x;'
probe cvt-special-register-whole             ok  'cvt.u64.u32 %d, %laneid;'
probe cvt-special-register-vector            err 'cvt.u64.u32 %d, %tid;'
probe cvt-special-register-narrow            ok  'cvt.u32.u16 %r, %tid.x;'
probe cvt-special-register-destination       err 'cvt.u32.u32 %laneid, %r;'
probe cvt-component-source                   ok  'cvt.u64.u32 %d, %v.y;'
probe cvt-component-destination              ok  'cvt.u32.u16 %v.x, %h;'
probe cvt-vector                             err 'cvt.u32.u32 %v, %v;'
probe cvt-bucket                             err 'cvt.u64.u32 _, %r;'
probe cvt-guard                              ok  '@%p cvt.u64.u32 %d, %r;'
# PART: a guarded write to a component of a vector register (D1)
probe cvt-guard-component                    ok  '@%p cvt.u32.u16 %v.x, %h;'
probe cvt-one-type                           err 'cvt.u32 %r, %r;'
probe cvt-three-types                        err 'cvt.u64.u32.u16 %d, %r;'
probe cvt-no-type                            err 'cvt %r, %r;'
probe cvt-b32                                err 'cvt.b32.u32 %br, %r;'
probe cvt-from-b32                           err 'cvt.u64.b32 %d, %br;'
probe cvt-pred-type                          err 'cvt.u32.pred %r, %p;'
probe cvt-one-operand                        err 'cvt.u64.u32 %d;'
probe cvt-three-operands                     err 'cvt.u64.u32 %d, %r, %r;'
probe cvt-rni                                err 'cvt.rni.u64.u32 %d, %r;'
probe cvt-rn                                 err 'cvt.rn.u64.u32 %d, %r;'
probe cvt-rz-narrow                          err 'cvt.rzi.u16.u32 %h, %r;'
probe cvt-ftz                                err 'cvt.ftz.u64.u32 %d, %r;'
# STRICTER: the syntax of the spec has `.sat` once
probe cvt-sat-twice                          ok  'cvt.sat.sat.u8.u32 %b, %r;'
# STRICTER: the syntax has `.sat` before the types
probe cvt-sat-after-types                    ok  'cvt.u8.u32.sat %b, %r;'
probe cvt-sat-wide-registers                 ok  'cvt.sat.s16.u32 %r, %d;'
probe cvt-relu                               err 'cvt.relu.u8.u32 %b, %r;'
# PART: a 128-bit register as destination (D3)
probe cvt-b128-destination                   ok  'cvt.u64.u32 %q, %r;'
probe cvt-b128-source                        ok  'cvt.u64.u32 %d, %q;'
# PART: `.sat` with a component of a vector register as destination (D2)
probe cvt-sat-component                      ok  'cvt.sat.u8.u32 %v.x, %r;'
probe cvt-sat-component-source               ok  'cvt.sat.u8.u32 %r, %v.x;'
probe cvt-label                              err 'cvt.u64.u32 %d, k;'
probe cvt-memory                             err 'cvt.u64.u32 %d, [%d];'
probe cvt-float-three-operands               err 'cvt.rn.f32.s32 %f, %s, %s;'
probe cvt-float-bad-type                     err 'cvt.rn.f32.b32 %f, %br;'
probe cvt-packed-one-operand                 err 'cvt.rn.f16x2.f32 %hx;'

## cvt with a floating-point type (9.7.10.24, the first two lines of the syntax); examples in Tests/Instructions/Cvt.lean

probe cvt-f32-s32                              ok  'cvt.rn.f32.s32 %f, %s;'
probe cvt-f32-s32-unrounded                    err 'cvt.f32.s32 %f, %s;'
probe cvt-s32-f64                              ok  'cvt.rzi.s32.f64 %s, %fd;'
probe cvt-s32-f64-unrounded                    err 'cvt.s32.f64 %s, %fd;'
probe cvt-f32-f32-rni                          ok  'cvt.rni.f32.f32 %f, %f;'
probe cvt-f32-f32                              ok  'cvt.f32.f32 %f, %f;'
probe cvt-f64-f32                              ok  'cvt.f64.f32 %fd, %f;'
probe cvt-f32-f64                              ok  'cvt.rn.f32.f64 %f, %fd;'
probe cvt-f16-f32                              ok  'cvt.rn.f16.f32 %fh, %f;'
probe cvt-bf16-f32                             ok  'cvt.rn.bf16.f32 %bh, %f;'
probe cvt-f32-f64-unrounded                    err 'cvt.f32.f64 %f, %fd;'
probe cvt-f32-s32-rni                          err 'cvt.rni.f32.s32 %f, %s;'
probe cvt-s32-f32-rn                           err 'cvt.rn.s32.f32 %s, %f;'
probe cvt-f32-f32-rn                           err 'cvt.rn.f32.f32 %f, %f;'
probe cvt-f64-f32-rn                           err 'cvt.rn.f64.f32 %fd, %f;'
probe cvt-f64-f32-rni                          err 'cvt.rni.f64.f32 %fd, %f;'
probe cvt-f16-f32-rni                          err 'cvt.rni.f16.f32 %fh, %f;'
probe cvt-f32-rna                              err 'cvt.rna.f16.f32 %fh, %f;'
probe cvt-f32-rs                               err 'cvt.rs.f16.f32 %fh, %f;'
probe cvt-two-roundings                        err 'cvt.rn.rz.f32.s32 %f, %s;'
probe cvt-f16-f16                              ok  'cvt.f16.f16 %fh, %fh;'
probe cvt-f16-f16-rpi                          ok  'cvt.rpi.f16.f16 %fh, %fh;'
probe cvt-u64-f16                              ok  'cvt.rmi.u64.f16 %d, %fh;'
probe cvt-f64-u64                              ok  'cvt.rp.f64.u64 %fd, %d;'
probe cvt-f16-u8                               ok  'cvt.rz.f16.u8 %fh, %b;'
probe cvt-bf16-f16                             ok  'cvt.rn.bf16.f16 %bh, %fh;'
# STRICTER: precision is lost, and the Floating Point Notes require a rounding modifier
probe cvt-bf16-f16-unrounded                   ok  'cvt.bf16.f16 %bh, %fh;'
# STRICTER: precision is lost, and the Floating Point Notes require a rounding modifier
probe cvt-f16-bf16-unrounded                   ok  'cvt.f16.bf16 %fh, %bh;'
probe cvt-bf16-f16-rni                         err 'cvt.rni.bf16.f16 %bh, %fh;'
probe cvt-bf16-bf16-rni                        ok  'cvt.rni.bf16.bf16 %bh, %bh;'
probe cvt-bf16-bf16                            ok  'cvt.bf16.bf16 %bh, %bh;'
probe cvt-f32-bf16                             ok  'cvt.f32.bf16 %f, %bh;'
# STRICTER: nothing is lost, and the Floating Point Notes make rounding illegal there
probe cvt-f32-bf16-rounded                     ok  'cvt.rn.f32.bf16 %f, %bh;'
# STRICTER: nothing is lost, and the Floating Point Notes make rounding illegal there
probe cvt-f64-bf16-rounded                     ok  'cvt.rp.f64.bf16 %fd, %bh;'
probe cvt-s16-bf16                             ok  'cvt.rzi.s16.bf16 %sh, %bh;'
probe cvt-bf16-u32                             ok  'cvt.rn.bf16.u32 %bh, %r;'
probe cvt-bf16-wide-destination                err 'cvt.rn.bf16.f32 %br, %f;'
probe cvt-bf16-wide-source                     err 'cvt.f32.bf16 %f, %br;'
probe cvt-bf16-int-wide-destination            err 'cvt.rzi.u16.bf16 %r, %bh;'
probe cvt-bf16-int-wide-source                 err 'cvt.rn.bf16.u16 %bh, %r;'
probe cvt-bf16-u8                              ok  'cvt.rzi.u8.bf16 %b, %bh;'
probe cvt-bf16-u8-wide                         err 'cvt.rzi.u8.bf16 %h, %bh;'
probe cvt-ftz-f32-s32                          ok  'cvt.rn.ftz.f32.s32 %f, %s;'
probe cvt-ftz-s32-f32                          ok  'cvt.rzi.ftz.s32.f32 %s, %f;'
probe cvt-ftz-f32-f32                          ok  'cvt.ftz.f32.f32 %f, %f;'
probe cvt-ftz-f64-f32                          ok  'cvt.ftz.f64.f32 %fd, %f;'
probe cvt-ftz-f32-f16                          ok  'cvt.ftz.f32.f16 %f, %fh;'
probe cvt-ftz-f32-bf16                         ok  'cvt.ftz.f32.bf16 %f, %bh;'
probe cvt-ftz-bf16-f32                         ok  'cvt.rz.ftz.bf16.f32 %bh, %f;'
probe cvt-ftz-f16-f32                          ok  'cvt.rn.ftz.f16.f32 %fh, %f;'
probe cvt-ftz-f16-f64                          err 'cvt.rn.ftz.f16.f64 %fh, %fd;'
probe cvt-ftz-s32-f16                          err 'cvt.rzi.ftz.s32.f16 %s, %fh;'
probe cvt-ftz-f64-f64                          err 'cvt.rni.ftz.f64.f64 %fd, %fd;'
probe cvt-rm-ftz-f16-f32                       ok  'cvt.rm.ftz.f16.f32 %fh, %f;'
probe cvt-rp-ftz-f16-f32                       ok  'cvt.rp.ftz.f16.f32 %fh, %f;'
probe cvt-rp-ftz-sat-f16-f32                   ok  'cvt.rp.ftz.sat.f16.f32 %fh, %f;'
probe cvt-rm-ftz-sat-f16-f32                   ok  'cvt.rm.ftz.sat.f16.f32 %fh, %f;'
probe cvt-sat-s32-f32                          ok  'cvt.rzi.sat.s32.f32 %s, %f;'
probe cvt-sat-s16-bf16                         err 'cvt.rzi.sat.s16.bf16 %sh, %bh;'
probe cvt-sat-bf16-f32                         err 'cvt.rn.sat.bf16.f32 %bh, %f;'
probe cvt-sat-f32-bf16                         err 'cvt.sat.f32.bf16 %f, %bh;'
probe cvt-sat-f16-f32                          ok  'cvt.rn.sat.f16.f32 %fh, %f;'
probe cvt-sat-f32-f32                          ok  'cvt.sat.f32.f32 %f, %f;'
probe cvt-sat-f64-f64                          ok  'cvt.sat.f64.f64 %fd, %fd;'
probe cvt-sat-f16-u8                           ok  'cvt.rn.sat.f16.u8 %fh, %b;'
probe cvt-ftz-sat-f32-f64                      ok  'cvt.rz.ftz.sat.f32.f64 %f, %fd;'
# STRICTER: the syntax has the rounding modifier before the types
probe cvt-float-modifier-after-types           ok  'cvt.f32.s32.rn %f, %s;'
# STRICTER: the syntax has the rounding modifier first
probe cvt-float-rounding-after-ftz             ok  'cvt.ftz.rn.f32.s32 %f, %s;'
# STRICTER: the syntax has .ftz before .sat
probe cvt-float-ftz-after-sat                  ok  'cvt.rn.sat.ftz.f32.s32 %f, %s;'
probe cvt-float-rounding-twice                 err 'cvt.rn.rn.f32.s32 %f, %s;'
probe cvt-float-ftz-twice                      err 'cvt.rn.ftz.ftz.f32.s32 %f, %s;'
# STRICTER: the syntax has .sat once
probe cvt-float-sat-twice                      ok  'cvt.rzi.sat.sat.f16.f16 %fh, %fh;'
# STRICTER: the syntax has no such modifier
probe cvt-pred-modifier                        ok  'cvt.rn.pred.f32.s32 %f, %s;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1)
probe cvt-variable-offset                      ok  'cvt.u32.u32 %r, g+4;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1)
probe cvt-float-variable-offset                ok  'cvt.rn.f32.s32 %f, g+4;'
# STRICTER: a function name is an operand of `call` and `mov` (6.4.4)
probe cvt-function                             ok  'cvt.rzi.u16.bf16 %h, nop;'
probe cvt-kernel                               err 'cvt.rn.f32.s32 %f, k;'
# STRICTER: the name of a kernel is an operand of `mov` (6.4.4)
probe cvt-kernel-bf16                          ok  'cvt.rzi.u16.bf16 %h, k;'
# STRICTER: a single-precision constant keeps its 32 bits (4.5.2)
probe cvt-single-constant-f64                  ok  'cvt.rzi.s32.f64 %s, 0f3f800000;'
probe cvt-float-special-register               err 'cvt.rn.f32.u32 %f, %tid.x;'
probe cvt-float-special-register-laneid        err 'cvt.rn.f64.u32 %fd, %laneid;'
probe cvt-float-bucket                         err 'cvt.rn.f32.s32 _, %s;'
probe cvt-float-constant                       ok  'cvt.rzi.s32.f32 %s, 0f3fc00000;'
probe cvt-float-double-constant                ok  'cvt.rzi.s32.f32 %s, 0d3ff8000000000000;'
probe cvt-float-decimal-constant               ok  'cvt.rn.f16.f32 %fh, 0.1;'
probe cvt-float-integer-constant-source        err 'cvt.rzi.s32.f32 %s, 5;'
probe cvt-integer-constant-to-float            ok  'cvt.rn.f32.u8 %f, 300;'
probe cvt-f16-constant                         err 'cvt.f32.f16 %f, 0f00003c00;'
probe cvt-f16-decimal-constant                 err 'cvt.f32.f16 %f, 1.0;'
probe cvt-f16-integer-constant                 err 'cvt.f32.f16 %f, 1;'
probe cvt-f16-double-constant                  err 'cvt.rzi.s32.f16 %s, 0d3ff0000000000000;'
probe cvt-bf16-decimal-constant                err 'cvt.f32.bf16 %f, 1.0;'
probe cvt-float-wide-destination               ok  'cvt.rn.f16.f32 %br, %f;'
probe cvt-float-wider-float-destination        err 'cvt.rn.f16.f32 %f, %f;'
probe cvt-float-wide-source                    ok  'cvt.f32.f16 %f, %br;'
probe cvt-float-int-wide-destination           ok  'cvt.rzi.s8.f32 %r, %f;'
probe cvt-float-int-wide-source                ok  'cvt.rn.f32.s8 %f, %s;'
probe cvt-float-bits                           ok  'cvt.rn.f32.s32 %br, %br;'
probe cvt-nvcc-f32-u32                         ok  'cvt.rn.f32.u32 %br, %br;'
probe cvt-nvcc-f32-s32                         ok  'cvt.rn.f32.s32 %f, %br;'
probe cvt-nvcc-f16-f32                         ok  'cvt.rn.f16.f32 %bh, %br;'
probe cvt-nvcc-f32-f16                         ok  'cvt.f32.f16 %br, %bh;'
probe cvt-nvcc-sat-f32-f32                     ok  'cvt.sat.f32.f32 %br, %br;'
probe cvt-float-float-source-register          err 'cvt.rn.f32.s32 %f, %f;'
probe cvt-float-component-source               ok  'cvt.f64.f32 %fd, %vf.z;'
probe cvt-float-component-destination          ok  'cvt.rn.f32.s32 %vf.y, %s;'
probe cvt-float-guard                          ok  '@%p cvt.rn.f32.s32 %f, %s;'
# PART: a guarded write to a component of a vector register (D1)
probe cvt-float-guard-component                ok  '@%p cvt.rn.f32.s32 %vf.y, %s;'
# PART: a guarded write to a component of a vector register (D1)
probe cvt-float-guard-first-component          ok  '@%p cvt.rzi.u32.f32 %v.x, %f;'
# PART: `.sat` to a floating-point type with a component of a vector register as destination (D2)
probe cvt-float-sat-component                  ok  'cvt.sat.f32.f32 %vf.w, %f;'
probe cvt-float-to-int-sat-component           ok  'cvt.rzi.sat.u32.f32 %v.y, %f;'
probe cvt-float-b128-destination               ok  'cvt.rn.f32.s32 %q, %s;'
probe cvt-float-to-int-b128-destination        ok  'cvt.rzi.u64.f64 %q, %fd;'
probe cvt-float-to-s64-b128-destination        ok  'cvt.rzi.s64.f64 %q, %fd;'
# PART: a 128-bit register as destination of a signed integer type of less than 64 bits (D3)
probe cvt-float-to-s32-b128-destination        ok  'cvt.rzi.s32.f32 %q, %f;'
probe cvt-float-b128-source                    ok  'cvt.rn.f32.s32 %f, %q;'
probe cvt-ftz-b128-source                      ok  'cvt.rzi.ftz.s32.f32 %s, %q;'
probe cvt-ftz-b128-source-f64                  err 'cvt.ftz.f64.f32 %fd, %q;'
probe cvt-ftz-b128-source-s64                  err 'cvt.rzi.ftz.s64.f32 %d, %q;'
probe cvt-ftz-b128-destination-f32-f64         err 'cvt.rn.ftz.f32.f64 %q, %fd;'
probe cvt-ftz-f32-f64-wide-destination         err 'cvt.rz.ftz.f32.f64 %bd, %fd;'
probe cvt-ftz-f32-f64-rn-wide-destination      ok  'cvt.rn.ftz.f32.f64 %bd, %fd;'
probe cvt-f32-f64-wide-destination             ok  'cvt.rz.f32.f64 %bd, %fd;'
probe cvt-float-one-operand                    err 'cvt.rn.f32.s32 %f;'
probe cvt-float-vector                         err 'cvt.rn.f32.s32 %vf, %s;'
# PART: a form of the lines from the third on, left for a later unit
probe cvt-relu-f16-f32                         ok  'cvt.rn.relu.f16.f32 %fh, %f;'
# PART: a form of the lines from the third on, left for a later unit
probe cvt-satfinite-bf16-f32                   ok  'cvt.rz.satfinite.bf16.f32 %bh, %f;'
probe cvt-relu-f32-f64                         err 'cvt.rn.relu.f32.f64 %f, %fd;'
probe cvt-relu-no-source                       err 'cvt.rn.relu.f16.f32 %fh;'
probe cvt-relu-three-operands                  err 'cvt.rn.relu.f16.f32 %fh, %f, %f;'
probe cvt-relu-unrounded                       err 'cvt.relu.f16.f32 %fh, %f;'
probe cvt-relu-ftz                             err 'cvt.rn.ftz.relu.f16.f32 %fh, %f;'
# STRICTER: the syntax has .relu once
probe cvt-relu-twice                           ok  'cvt.rn.relu.relu.f16.f32 %fh, %f;'
probe cvt-f16x2-f32-one-source                 err 'cvt.rn.f16x2.f32 %hx, %f;'
# PART: a form of the lines from the third on, left for a later unit
TARGET=sm_100a probe cvt-f16x2-f32-rs                         ok  'cvt.rs.f16x2.f32 %br, %f, %f, %br;'
probe cvt-f16x2-f32-sat                        err 'cvt.rn.sat.f16x2.f32 %hx, %f, %f;'
probe cvt-f16x2-f32-unrounded                  err 'cvt.f16x2.f32 %hx, %f, %f;'
probe cvt-tf32-f32-two-sources                 err 'cvt.rna.tf32.f32 %br, %f, %f;'
probe cvt-tf32-f32-unrounded                   err 'cvt.tf32.f32 %br, %f;'
probe cvt-tf32-f16                             err 'cvt.rna.tf32.f16 %br, %fh;'
# PART: a form of the lines from the third on, left for a later unit
TARGET=sm_100a probe cvt-e4m3x4-f32-list                      ok  'cvt.rs.satfinite.e4m3x4.f32 %br, {%f, %f, %f, %f}, %br;'
probe cvt-e4m3x2-f32-without-satfinite         err 'cvt.rn.e4m3x2.f32 %bh, %f, %f;'
probe cvt-tf32-rna-relu                        err 'cvt.rna.relu.tf32.f32 %br, %f;'
probe cvt-relu-rp                              err 'cvt.rp.relu.f16.f32 %fh, %f;'
TARGET=sm_100a probe cvt-f16x2-f32-rs-constant-rbits          err 'cvt.rs.f16x2.f32 %br, %f, %f, 0;'
probe cvt-f16x2-f32-satfinite-scale            err 'cvt.rn.satfinite.f16x2.f32 %hx, %f, %f, %bh;'
probe cvt-e4m3x2-f32-scale-without-scaled      err 'cvt.rn.satfinite.e4m3x2.f32 %bh, %f, %f, %b;'
TARGET=sm_100a probe cvt-e4m3x4-f32-no-list                   err 'cvt.rs.satfinite.e4m3x4.f32 %br, %f, %br;'
probe cvt-satfinite-f16-f64                    err 'cvt.rn.satfinite.f16.f64 %fh, %fd;'
# PART: a form of the lines from the third on, left for a later unit
probe cvt-tf32-f32                             ok  'cvt.rna.tf32.f32 %br, %f;'
# PART: a form of the lines from the third on, left for a later unit
probe cvt-f16x2-f32                            ok  'cvt.rn.f16x2.f32 %hx, %f, %f;'
# PART: a form of the lines from the third on, left for a later unit
probe cvt-e4m3x2-f32                           ok  'cvt.rn.satfinite.e4m3x2.f32 %bh, %f, %f;'

## cvt.pack (9.7.10.25); examples in Tests/Instructions/CvtPack.lean

probe cvtpack-u16                              ok  'cvt.pack.sat.u16.s32 %r, %s, %s;'
probe cvtpack-s16                              ok  'cvt.pack.sat.s16.s32 %r, %s, %s;'
probe cvtpack-u8                               ok  'cvt.pack.sat.u8.s32.b32 %r, %s, %s, %br;'
probe cvtpack-s8                               ok  'cvt.pack.sat.s8.s32.b32 %r, %s, %s, %br;'
probe cvtpack-u4                               ok  'cvt.pack.sat.u4.s32.b32 %r, %s, %s, %br;'
probe cvtpack-s4                               ok  'cvt.pack.sat.s4.s32.b32 %r, %s, %s, %br;'
probe cvtpack-u2                               ok  'cvt.pack.sat.u2.s32.b32 %r, %s, %s, %br;'
probe cvtpack-s2                               ok  'cvt.pack.sat.s2.s32.b32 %r, %s, %s, %br;'
probe cvtpack-example-s16                      ok  'cvt.pack.sat.s16.s32 %r, %r2, %r;'
probe cvtpack-example-u8-zero                  ok  'cvt.pack.sat.u8.s32.b32 %r, %r2, %r, 0;'
probe cvtpack-no-sat                           err 'cvt.pack.s16.s32 %r, %s, %s;'
probe cvtpack-sat-first                        err 'cvt.sat.pack.s16.s32 %r, %s, %s;'
probe cvtpack-sat-after-type                   ok  'cvt.pack.s16.sat.s32 %r, %s, %s;'   # STRICTER
probe cvtpack-sat-twice                        ok  'cvt.pack.sat.sat.s16.s32 %r, %s, %s;'   # STRICTER
probe cvtpack-pack-twice                       err 'cvt.pack.pack.sat.s16.s32 %r, %s, %s;'
probe cvtpack-types-swapped                    err 'cvt.pack.sat.s32.s16 %r, %s, %s;'
probe cvtpack-u32                              err 'cvt.pack.sat.u32.s32 %r, %s, %s;'
probe cvtpack-b16                              err 'cvt.pack.sat.b16.s32 %r, %s, %s;'
probe cvtpack-s32-u32                          err 'cvt.pack.sat.s16.u32 %r, %r, %r;'
probe cvtpack-f16                              err 'cvt.pack.sat.f16.s32 %r, %s, %s;'
probe cvtpack-s16-ctype                        err 'cvt.pack.sat.s16.s32.b32 %r, %s, %s, %br;'
probe cvtpack-u8-no-ctype                      err 'cvt.pack.sat.u8.s32 %r, %s, %s, %br;'
probe cvtpack-u8-ctype-u32                     err 'cvt.pack.sat.u8.s32.u32 %r, %s, %s, %br;'
probe cvtpack-u8-ctype-twice                   err 'cvt.pack.sat.u8.s32.b32.b32 %r, %s, %s, %br;'
probe cvtpack-u8-types-swapped                 err 'cvt.pack.sat.u8.b32.s32 %r, %s, %s, %br;'
probe cvtpack-no-type                          err 'cvt.pack.sat %r, %s, %s;'
probe cvtpack-rounding                         err 'cvt.pack.rn.sat.s16.s32 %r, %s, %s;'
probe cvtpack-ftz                              err 'cvt.pack.sat.ftz.s16.s32 %r, %s, %s;'
probe cvtpack-relu                             err 'cvt.pack.sat.relu.s16.s32 %r, %s, %s;'
probe cvtpack-s16-four-operands                err 'cvt.pack.sat.s16.s32 %r, %s, %s, %br;'
probe cvtpack-u8-three-operands                err 'cvt.pack.sat.u8.s32.b32 %r, %s, %s;'
probe cvtpack-two-operands                     err 'cvt.pack.sat.s16.s32 %r, %s;'
probe cvtpack-registers-u32                    ok  'cvt.pack.sat.s16.s32 %r, %r, %r2;'
probe cvtpack-registers-b32                    ok  'cvt.pack.sat.s16.s32 %br, %br, %br;'
probe cvtpack-destination-s32                  ok  'cvt.pack.sat.u8.s32.b32 %s, %s, %s, %br;'
# DEVICE: a destination of more than 32 bits is not zero-extended where its old value is live (docs/deviations.md, D37)
probe cvtpack-destination-64                   ok  'cvt.pack.sat.s16.s32 %d, %s, %s;'
# DEVICE: a destination of more than 32 bits is not zero-extended where its old value is live (docs/deviations.md, D37)
probe cvtpack-destination-b64                  ok  'cvt.pack.sat.u4.s32.b32 %bd, %s, %s, %br;'
# DEVICE: a destination of more than 32 bits is not zero-extended where its old value is live (docs/deviations.md, D37)
probe cvtpack-destination-b128                 ok  'cvt.pack.sat.s8.s32.b32 %q, %s, %s, %br;'
probe cvtpack-destination-16                   err 'cvt.pack.sat.s16.s32 %h, %s, %s;'
probe cvtpack-destination-b16                  err 'cvt.pack.sat.s16.s32 %bh, %s, %s;'
probe cvtpack-destination-f32                  err 'cvt.pack.sat.s16.s32 %f, %s, %s;'
probe cvtpack-destination-f64                  err 'cvt.pack.sat.s16.s32 %fd, %s, %s;'
probe cvtpack-destination-half-pair            ok  'cvt.pack.sat.s16.s32 %hx, %s, %s;'   # STRICTER
probe cvtpack-destination-pred                 err 'cvt.pack.sat.s16.s32 %p, %s, %s;'
probe cvtpack-destination-bucket               err 'cvt.pack.sat.s16.s32 _, %s, %s;'
probe cvtpack-destination-constant             err 'cvt.pack.sat.s16.s32 1, %s, %s;'
probe cvtpack-destination-component            ok  'cvt.pack.sat.s16.s32 %v.y, %s, %s;'
probe cvtpack-destination-vector               err 'cvt.pack.sat.s16.s32 %v, %s, %s;'
probe cvtpack-source-64                        ok  'cvt.pack.sat.s16.s32 %r, %d, %bd;'
# DEVICE: a .b128 register as a is read shifted (docs/deviations.md, D38)
probe cvtpack-source-b128                      ok  'cvt.pack.sat.s16.s32 %r, %q, %s;'
probe cvtpack-source-b128-b                    ok  'cvt.pack.sat.s16.s32 %r, %s, %q;'
# DEVICE: a .b128 register as b of a form with c is read shifted (docs/deviations.md, D38)
probe cvtpack-u8-source-b128-b                 ok  'cvt.pack.sat.u8.s32.b32 %r, %s, %q, %br;'
probe cvtpack-source-16                        err 'cvt.pack.sat.s16.s32 %r, %h, %s;'
probe cvtpack-source-8                         err 'cvt.pack.sat.s16.s32 %r, %s, %b;'
probe cvtpack-source-f32                       err 'cvt.pack.sat.s16.s32 %r, %f, %s;'
probe cvtpack-source-half-pair                 ok  'cvt.pack.sat.s16.s32 %r, %hx, %s;'   # STRICTER
probe cvtpack-source-pred                      err 'cvt.pack.sat.s16.s32 %r, %p, %s;'
probe cvtpack-source-components                ok  'cvt.pack.sat.s8.s32.b32 %r, %v.x, %v.w, %v.z;'
probe cvtpack-source-vector                    err 'cvt.pack.sat.s16.s32 %r, %v, %s;'
probe cvtpack-source-constants                 ok  'cvt.pack.sat.s16.s32 %r, 5, -7;'
probe cvtpack-source-constant-33               ok  'cvt.pack.sat.s16.s32 %r, 0x1ffffffff, %s;'
probe cvtpack-source-float-constant            err 'cvt.pack.sat.s16.s32 %r, 0f3F800000, %s;'
probe cvtpack-source-decimal                   err 'cvt.pack.sat.s16.s32 %r, 1.5, %s;'
probe cvtpack-source-sreg                      err 'cvt.pack.sat.s16.s32 %r, %tid.x, %s;'
probe cvtpack-source-sreg-c                    err 'cvt.pack.sat.u8.s32.b32 %r, %s, %s, %laneid;'
probe cvtpack-source-variable                  err 'cvt.pack.sat.s16.s32 %r, g, %s;'
probe cvtpack-source-variable-offset           ok  'cvt.pack.sat.s16.s32 %r, g+4, %s;'   # STRICTER
probe cvtpack-source-function                  ok  'cvt.pack.sat.s16.s32 %r, %s, inc;'   # STRICTER
probe cvtpack-source-kernel                    ok  'cvt.pack.sat.s16.s32 %r, k, %s;'   # STRICTER
probe cvtpack-pred-modifier                    ok  'cvt.pack.sat.u16.pred.s32 %r, %s, %s;'   # STRICTER
probe cvtpack-source-not                       err 'cvt.pack.sat.s16.s32 %r, !%p, %s;'
probe cvtpack-c-u32                            ok  'cvt.pack.sat.u8.s32.b32 %r, %s, %s, %r;'
probe cvtpack-c-s32                            ok  'cvt.pack.sat.u8.s32.b32 %r, %s, %s, %s;'
probe cvtpack-c-f32                            ok  'cvt.pack.sat.u8.s32.b32 %r, %s, %s, %f;'
probe cvtpack-c-64                             ok  'cvt.pack.sat.u8.s32.b32 %r, %s, %s, %d;'
probe cvtpack-c-f64                            ok  'cvt.pack.sat.u8.s32.b32 %r, %s, %s, %fd;'
probe cvtpack-c-half-pair                      ok  'cvt.pack.sat.u8.s32.b32 %r, %s, %s, %hx;'
probe cvtpack-c-b128                           ok  'cvt.pack.sat.u8.s32.b32 %r, %s, %s, %q;'
probe cvtpack-c-16                             err 'cvt.pack.sat.u8.s32.b32 %r, %s, %s, %h;'
probe cvtpack-c-pred                           err 'cvt.pack.sat.u8.s32.b32 %r, %s, %s, %p;'
probe cvtpack-c-component                      ok  'cvt.pack.sat.u8.s32.b32 %r, %s, %s, %vf.y;'
probe cvtpack-c-constant                       ok  'cvt.pack.sat.u8.s32.b32 %r, %s, %s, 0xffffffff;'
probe cvtpack-c-constant-negative              ok  'cvt.pack.sat.u8.s32.b32 %r, %s, %s, -1;'
probe cvtpack-c-constant-33                    ok  'cvt.pack.sat.u8.s32.b32 %r, %s, %s, 0x1ffffffff;'
probe cvtpack-c-float-constant                 ok  'cvt.pack.sat.u8.s32.b32 %r, %s, %s, 0f3F800000;'
probe cvtpack-c-decimal                        err 'cvt.pack.sat.u8.s32.b32 %r, %s, %s, 1.5;'
probe cvtpack-c-double-constant                err 'cvt.pack.sat.u8.s32.b32 %r, %s, %s, 0d3FF0000000000000;'
probe cvtpack-c-variable-offset                ok  'cvt.pack.sat.u8.s32.b32 %r, %s, %s, g+4;'   # STRICTER
probe cvtpack-u8-sat-last                      ok  'cvt.pack.u8.s32.b32.sat %r, %s, %s, %br;'   # STRICTER
probe cvtpack-sat-before-pack-u4               err 'cvt.sat.pack.u4.s32.b32 %r, %s, %s, %br;'
probe cvtpack-guard                            ok  '@%p cvt.pack.sat.s16.s32 %r, %s, %s;'
probe cvtpack-guard-negated                    ok  '@!%p cvt.pack.sat.u2.s32.b32 %r, %s, %s, %br;'
# DEVICE: a guarded write to a component of a vector register (docs/deviations.md, D1)
probe cvtpack-guard-component                  ok  '@%p cvt.pack.sat.s16.s32 %v.y, %s, %s;'

## cp.async, commit_group, wait_group, wait_all (9.7.10.28.3); examples in Tests/Instructions/CpAsync.lean

probe cp-async-ca-4                            ok  'cp.async.ca.shared.global [s], [g], 4;'
probe cp-async-ca-8                            ok  'cp.async.ca.shared.global [s+8], [g+8], 8;'
probe cp-async-ca-16                           ok  'cp.async.ca.shared.global [s], [g], 16;'
probe cp-async-cg-16                           ok  'cp.async.cg.shared.global [s], [g], 16;'
probe cp-async-cg-8                            err 'cp.async.cg.shared.global [s], [g], 8;'
probe cp-async-size-2                          err 'cp.async.ca.shared.global [s], [g], 2;'
probe cp-async-size-32                         err 'cp.async.ca.shared.global [s], [g], 32;'
probe cp-async-size-register                   err 'cp.async.ca.shared.global [s], [g], %r;'
probe cp-async-cta                             ok  'cp.async.ca.shared::cta.global [s], [g], 4;'
probe cp-async-cluster                         err 'cp.async.ca.shared::cluster.global [s], [g], 4;'
probe cp-async-registers                       ok  'cp.async.ca.shared.global [%d], [%d+8], 8;'
probe cp-async-source-register                 ok  'cp.async.ca.shared.global [s], [%d], 4;'
probe cp-async-no-cache                        err 'cp.async.shared.global [s], [g], 4;'
probe cp-async-cv                              err 'cp.async.cv.shared.global [s], [g], 4;'
probe cp-async-global-to-global                err 'cp.async.ca.global.global [g], [g+8], 4;'
probe cp-async-shared-to-shared                err 'cp.async.ca.shared.shared [s], [s+8], 4;'
probe cp-async-shared-source                   err 'cp.async.ca.shared.global [s], [s+8], 4;'
probe cp-async-global-destination              err 'cp.async.ca.shared.global [g], [g+8], 4;'
probe cp-async-local-destination               err 'cp.async.ca.shared.global [l], [g], 4;'
probe cp-async-const-source                    err 'cp.async.ca.shared.global [s], [c], 4;'
probe cp-async-no-size                         err 'cp.async.ca.shared.global [s], [g];'
# PART: a source size
probe cp-async-source-size                     ok  'cp.async.ca.shared.global [s], [g], 8, %r;'
# PART: a source size
probe cp-async-source-size-constant            ok  'cp.async.ca.shared.global [s], [g], 8, 3;'
# PART: a predicate that the source is ignored
probe cp-async-ignore-source                   ok  'cp.async.ca.shared.global [s], [g], 8, %p;'
# PART: a cache hint and a cache policy
probe cp-async-cache-policy                    ok  'cp.async.ca.shared.global.L2::cache_hint [s], [g], 4, %d;'
# PART: a cache hint
probe cp-async-prefetch                        ok  'cp.async.cg.shared.global.L2::128B [s], [g], 16;'
probe cp-async-prefetch-twice                  err 'cp.async.cg.shared.global.L2::128B.L2::128B [s], [g], 16;'
probe cp-async-five-operands                   err 'cp.async.ca.shared.global [s], [g], 4, %r, %d, %d;'
probe cp-async-register-destination-operand    err 'cp.async.ca.shared.global %d, [g], 4;'
probe cp-async-guard                           ok  '@%p cp.async.ca.shared.global [s], [g], 4;'
probe cp-async-type                            err 'cp.async.ca.shared.global.u32 [s], [g], 4;'
probe cp-async-commit                          ok  'cp.async.commit_group;'
probe cp-async-commit-operand                  err 'cp.async.commit_group 0;'
probe cp-async-wait-group                      ok  'cp.async.wait_group 0;'
probe cp-async-wait-group-2                    ok  'cp.async.wait_group 2;'
probe cp-async-wait-group-register             err 'cp.async.wait_group %r;'
probe cp-async-wait-group-no-operand           err 'cp.async.wait_group;'
# STRICTER: the number of groups is not negative
probe cp-async-wait-group-negative             ok  'cp.async.wait_group -1;'
probe cp-async-wait-all                        ok  'cp.async.wait_all;'
probe cp-async-wait-all-operand                err 'cp.async.wait_all 0;'
probe cp-async-alone                           err 'cp.async;'
probe cp-no-async                              err 'cp.ca.shared.global [s], [g], 4;'
# PART: a bulk copy to `.shared::cluster` (more under cp.async.bulk below)
probe cp-async-bulk                            ok  'cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [s], [g], 16, [s+16];'

## szext (9.7.1.22); examples in Tests/Instructions/Szext.lean

probe szext-clamp-u32                          ok  'szext.clamp.u32 %r, %r, %r2;'
probe szext-wrap-u32                           ok  'szext.wrap.u32 %r, %r, %r2;'
probe szext-clamp-s32                          ok  'szext.clamp.s32 %s, %s, %r;'
probe szext-wrap-s32                           ok  'szext.wrap.s32 %s, %s, %r;'
probe szext-constants                          ok  'szext.wrap.u32 %r, 0xffffffff, 0;'
probe szext-constant-width                     ok  'szext.clamp.s32 %s, %s, 8;'
probe szext-negative-constant                  ok  'szext.clamp.s32 %s, -1, 8;'
probe szext-negative-width                     ok  'szext.clamp.s32 %s, %s, -1;'
probe szext-no-mode                            err 'szext.u32 %r, %r, %r2;'
probe szext-two-modes                          err 'szext.clamp.wrap.u32 %r, %r, %r2;'
# STRICTER: the syntax of the spec has the mode before the type
probe szext-mode-after-type                    ok  'szext.u32.clamp %r, %r, %r2;'
probe szext-u64                                err 'szext.clamp.u64 %d, %d, %r;'
probe szext-u16                                err 'szext.clamp.u16 %h, %h, %r;'
probe szext-b32                                err 'szext.clamp.b32 %br, %br, %r;'
probe szext-f32                                err 'szext.clamp.f32 %f, %f, %r;'
probe szext-no-type                            err 'szext.clamp %r, %r, %r2;'
probe szext-signed-register-unsigned-type      ok  'szext.clamp.u32 %s, %s, %r;'
probe szext-bits-registers                     ok  'szext.clamp.s32 %br, %br, %br;'
probe szext-width-signed-register              ok  'szext.clamp.u32 %r, %r, %s;'
probe szext-width-u64                          err 'szext.clamp.u32 %r, %r, %d;'
probe szext-width-u16                          err 'szext.clamp.u32 %r, %r, %h;'
probe szext-wide-source                        err 'szext.clamp.u32 %r, %d, %r2;'
probe szext-wide-destination                   err 'szext.clamp.u32 %d, %r, %r2;'
probe szext-float-source                       err 'szext.clamp.u32 %r, %f, %r2;'
probe szext-pred-width                         err 'szext.clamp.u32 %r, %r, %p;'
probe szext-component                          ok  'szext.wrap.u32 %v.x, %v.y, %v.z;'
probe szext-vector                             err 'szext.wrap.u32 %v, %v, %r;'
probe szext-bucket                             err 'szext.wrap.u32 _, %r, %r2;'
probe szext-special-register                   err 'szext.wrap.u32 %r, %laneid, %r2;'
probe szext-special-register-width             err 'szext.wrap.u32 %r, %r, %laneid;'
probe szext-guard                              ok  '@%p szext.wrap.s32 %s, %s, %r;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/szext.py`); the first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
probe szext-guard-component                    ok  '@%p szext.wrap.u32 %v.x, %r, %r2;'
probe szext-two-operands                       err 'szext.wrap.u32 %r, %r;'
probe szext-four-operands                      err 'szext.wrap.u32 %r, %r, %r2, %r2;'
probe szext-sat                                err 'szext.wrap.sat.u32 %r, %r, %r2;'
# the example of the section, `szext.clamp.s32 rd, ra, rb;`
probe szext-example-clamp                      ok  'szext.clamp.s32 %s, %r, %r2;'
# one mode: "Multiple clamp modifiers specified"
probe szext-modes-reversed                     err 'szext.wrap.clamp.s32 %s, %s, %r;'
probe szext-mode-twice                         err 'szext.clamp.clamp.u32 %r, %r, %r2;'
probe szext-mode-after-type-twice              err 'szext.wrap.u32.wrap %r, %r, %r2;'
# STRICTER: the same, with `.wrap` and `.s32`
probe szext-mode-after-type-wrap               ok  'szext.s32.wrap %s, %s, %r;'
# one type, of the two: "Unexpected instruction types specified for 'szext'"
probe szext-nothing                            err 'szext %r, %r, %r2;'
probe szext-type-twice                         err 'szext.wrap.u32.u32 %r, %r, %r2;'
probe szext-two-types                          err 'szext.wrap.u32.s32 %r, %r, %r2;'
probe szext-s64                                err 'szext.wrap.s64 %d, %d, %r;'
probe szext-s16                                err 'szext.wrap.s16 %sh, %sh, %r;'
probe szext-pred                               err 'szext.wrap.pred %p, %p, %r;'
probe szext-direction                          err 'szext.l.clamp.u32 %r, %r, %r2;'
# `d` and `a` of the instruction type and `b` of `.u32`: a register of `.b32`, `.u32` or `.s32` (5.2.1); "Arguments mismatch for instruction 'szext'" for the rest
probe szext-unsigned-register-signed-type      ok  'szext.wrap.s32 %r, %r, %r2;'
probe szext-bits-registers-unsigned            ok  'szext.wrap.u32 %br, %br, %br;'
probe szext-float-destination                  err 'szext.clamp.s32 %f, %s, %r;'
probe szext-float-width                        err 'szext.wrap.u32 %r, %r, %f;'
# STRICTER: an `.f16x2` register is not of an integer type of 32 bits (5.2.1)
probe szext-half-pair-destination              ok  'szext.clamp.u32 %hx, %r, %r;'
# STRICTER: the same, as `a`
probe szext-half-pair-source                   ok  'szext.clamp.s32 %s, %hx, %r;'
probe szext-half-pair-width                    err 'szext.clamp.u32 %r, %r, %hx;'
probe szext-narrow-destination                 err 'szext.clamp.s32 %sh, %s, %r;'
probe szext-narrow-source                      err 'szext.clamp.s32 %s, %sh, %r;'
probe szext-byte-source                        err 'szext.clamp.u32 %r, %b, %r;'
probe szext-b16-width                          err 'szext.wrap.u32 %r, %r, %bh;'
probe szext-b64-width                          err 'szext.wrap.u32 %r, %r, %bd;'
probe szext-predicate-destination              err 'szext.clamp.u32 %p, %r, %r;'
probe szext-predicate-source                   err 'szext.clamp.u32 %r, %p, %r;'
probe szext-b128-source                        err 'szext.clamp.u32 %r, %q, %r;'
# Constants as `a` and `b`: an integer constant, of which the low 32 bits are read (4.5.1); `b >= 32` compares them as an unsigned number (`scripts/probes/szext.py`)
probe szext-negative-constant-unsigned         ok  'szext.wrap.u32 %r, -1, 8;'
probe szext-wide-constants                     ok  'szext.clamp.s32 %s, 0x100000080, 0x100000008;'
probe szext-largest-constant                   ok  'szext.clamp.u32 %r, 18446744073709551615, 4;'
probe szext-smallest-constant                  ok  'szext.wrap.s32 %s, -9223372036854775808, 1;'
probe szext-warp-size                          ok  'szext.clamp.s32 %s, WARP_SZ, WARP_SZ;'
probe szext-unsigned-shift                     ok  'szext.wrap.u32 %r, 5U, (1<<3);'
probe szext-negative-zero-complement           ok  'szext.wrap.s32 %s, -0, ~0;'
# a floating-point constant: "Arguments mismatch for instruction 'szext'"
probe szext-single-source                      err 'szext.clamp.u32 %r, 0f3F800000, %r;'
probe szext-single-width                       err 'szext.clamp.u32 %r, %r, 0f00000005;'
probe szext-double-source                      err 'szext.clamp.s32 %s, 0d3FF0000000000000, 1;'
probe szext-decimal-width                      err 'szext.wrap.u32 %r, %r, 1.5;'
# "Result register required for instruction 'szext'"
probe szext-constant-destination               err 'szext.clamp.u32 0, %r, %r;'
# Other operands
# components of vector registers, any of them, as `d`, `a` and `b`
probe szext-components                         ok  'szext.clamp.s32 %v.y, %v.z, %v.w;'
probe szext-component-sources                  ok  'szext.wrap.u32 %r, %vb.y, %w.x;'
probe szext-component-destination              ok  'szext.wrap.s32 %w.y, 1, 2;'
probe szext-float-component                    err 'szext.clamp.u32 %r, %vf.x, 3;'
probe szext-64-component                       err 'szext.clamp.u32 %r, %vd.x, 3;'
probe szext-16-component                       err 'szext.clamp.u32 %r, %vh.y, 3;'
probe szext-same-registers                     ok  'szext.clamp.s32 %s, %s, %s;'
probe szext-address-operand                    err 'szext.clamp.u32 %r, [%r], %r2;'
probe szext-vector-operand                     err 'szext.clamp.u32 %r, {%r, %r2}, %r;'
probe szext-variable                           err 'szext.clamp.u32 %r, g, 3;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe szext-variable-offset                    ok  'szext.clamp.u32 %r, g+4, 3;'
# STRICTER: the same as `b`
probe szext-width-variable-offset              ok  'szext.wrap.s32 %s, %s, g+4;'
# STRICTER: the name of a device function is an operand of `call` and `mov` (9.7.10.3)
probe szext-function                           ok  'szext.clamp.u32 %r, inc, 3;'
probe szext-kernel                             err 'szext.clamp.u32 %r, %r, k;'
# STRICTER: the same, the name of the kernel as `a`
probe szext-kernel-source                      ok  'szext.wrap.s32 %s, k, %r;'
probe szext-not-pred                           err 'szext.clamp.u32 %r, !%p, 3;'
# Guards, and writes to a component of a vector register
probe szext-guard-negated                      ok  '@!%p szext.clamp.u32 %r, %r, %r2;'
# DEVICE: D1
probe szext-guard-first-component              ok  '@%p szext.wrap.s32 %v.x, %r, %r2;'
# the operands are checked before the guard
probe szext-guard-not-ptx                      err '@%p szext.wrap.u32 %v.y, %d, %r;'

## vote.sync, and vote without .sync (9.7.15.9, 9.7.15.10); examples in Tests/Instructions/Vote.lean
# The probes are assembled for PTX 9.2 and sm_120, where `vote` without `.sync` is removed; the
# decoder has the form, and the feature table says where it is PTX (gating.py).

probe vote-sync-all                            ok  'vote.sync.all.pred %p, %p2, 0xffffffff;'
probe vote-sync-any                            ok  'vote.sync.any.pred %p, %p2, %r;'
probe vote-sync-uni                            ok  'vote.sync.uni.pred %p, %p2, %r;'
probe vote-sync-ballot                         ok  'vote.sync.ballot.b32 %br, %p, 0xffffffff;'
probe vote-sync-ballot-u32                     ok  'vote.sync.ballot.b32 %r, %p, %r;'
probe vote-sync-negated                        ok  'vote.sync.all.pred %p, !%p2, %r;'
probe vote-sync-ballot-negated                 ok  'vote.sync.ballot.b32 %br, !%p, %r;'
probe vote-sync-same-register                  ok  'vote.sync.any.pred %p, %p, %r;'
probe vote-sync-ballot-pred-type               err 'vote.sync.ballot.pred %p, %p2, %r;'
probe vote-sync-all-b32                        err 'vote.sync.all.b32 %br, %p, %r;'
probe vote-sync-ballot-u32-type                err 'vote.sync.ballot.u32 %r, %p, %r;'
probe vote-sync-ballot-b64                     err 'vote.sync.ballot.b64 %bd, %p, %r;'
probe vote-sync-no-mode                        err 'vote.sync.pred %p, %p2, %r;'
probe vote-sync-two-modes                      err 'vote.sync.all.any.pred %p, %p2, %r;'
probe vote-sync-no-type                        err 'vote.sync.all %p, %p2, %r;'
# STRICTER: the syntax of the spec has `.sync` before the mode
probe vote-all-sync                            ok  'vote.all.sync.pred %p, %p2, %r;'
# STRICTER: the syntax of the spec has the mode before the type
probe vote-sync-type-first                     ok  'vote.sync.pred.all %p, %p2, %r;'
probe vote-sync-none                           err 'vote.sync.none.pred %p, %p2, %r;'
probe vote-sync-no-mask                        err 'vote.sync.all.pred %p, %p2;'
probe vote-sync-two-masks                      err 'vote.sync.all.pred %p, %p2, %r, %r;'
probe vote-sync-mask-u64                       err 'vote.sync.all.pred %p, %p2, %d;'
probe vote-sync-mask-signed                    ok  'vote.sync.all.pred %p, %p2, %s;'
probe vote-sync-mask-bits                      ok  'vote.sync.all.pred %p, %p2, %br;'
probe vote-sync-mask-pred                      err 'vote.sync.all.pred %p, %p2, %p;'
probe vote-sync-mask-negative                  ok  'vote.sync.all.pred %p, %p2, -1;'
probe vote-sync-source-u32                     err 'vote.sync.all.pred %p, %r, %r;'
# STRICTER: "operand `a` is a predicate register"
probe vote-sync-source-constant                ok  'vote.sync.all.pred %p, 1, %r;'
probe vote-sync-destination-u32                err 'vote.sync.all.pred %r, %p, %r;'
probe vote-sync-ballot-destination-pred        err 'vote.sync.ballot.b32 %p, %p2, %r;'
probe vote-sync-ballot-destination-u64         err 'vote.sync.ballot.b32 %d, %p, %r;'
# PART: a component of a vector register as destination
probe vote-sync-ballot-component               ok  'vote.sync.ballot.b32 %v.x, %p, %r;'
probe vote-sync-bucket                         err 'vote.sync.all.pred _, %p2, %r;'
probe vote-sync-ballot-bucket                  err 'vote.sync.ballot.b32 _, %p, %r;'
probe vote-sync-guard                          ok  '@%p vote.sync.all.pred %p2, %p, %r;'
probe vote-sync-special-register               err 'vote.sync.all.pred %p, %is_explicit_cluster, %r;'
probe vote-sync-mask-special-register          err 'vote.sync.all.pred %p, %p2, %lanemask_le;'
# GATED: PTX below `sm_70` only, from PTX 6.4 (`Tests/Instructions/Gating.lean`)
probe vote-all                                 err 'vote.all.pred %p, %p2;'
# GATED: PTX below `sm_70` only, from PTX 6.4 (`Tests/Instructions/Gating.lean`)
probe vote-any                                 err 'vote.any.pred %p, %p2;'
# GATED: PTX below `sm_70` only, from PTX 6.4 (`Tests/Instructions/Gating.lean`)
probe vote-uni                                 err 'vote.uni.pred %p, !%p2;'
# GATED: PTX below `sm_70` only, from PTX 6.4 (`Tests/Instructions/Gating.lean`)
probe vote-ballot                              err 'vote.ballot.b32 %br, %p;'
probe vote-ballot-pred                         err 'vote.ballot.pred %p, %p2;'
probe vote-all-mask                            err 'vote.all.pred %p, %p2, %r;'
probe vote-no-mode                             err 'vote.pred %p, %p2;'
probe vote-all-one-operand                     err 'vote.all.pred %p;'
probe vote-all-destination-u32                 err 'vote.all.pred %r, %p;'

## cp.async.bulk tracked by an mbarrier (9.7.10.28.4.1); examples in Tests/Instructions/CpAsync.lean
probe cp-bulk                                ok  'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s], [g], 16, [s+48];'
probe cp-bulk-size-register                  ok  'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s], [g], %r, [s+48];'
probe cp-bulk-size-b32                       ok  'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s], [g], %br, [s+48];'
probe cp-bulk-size-u64                       err 'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s], [g], %d, [s+48];'
probe cp-bulk-size-8                         err 'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s], [g], 8, [s+48];'
probe cp-bulk-size-max                       ok  'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s], [g], 1048560, [s+48];'
probe cp-bulk-size-over                      err 'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s], [g], 1048576, [s+48];'
probe cp-bulk-size-negative                  err 'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s], [g], -16, [s+48];'
probe cp-bulk-size-0                         ok  'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s], [g], 0, [s+48];'
probe cp-bulk-registers                      ok  'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [%d], [%d+16], %r, [%d];'
probe cp-bulk-offsets                        ok  'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s+16], [g+32], 32, [s];'
probe cp-bulk-guard                          ok  '@%p cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s], [g], 16, [s+48];'
probe cp-bulk-no-mbarrier                    err 'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s], [g], 16;'
probe cp-bulk-no-size                        err 'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s], [g], [s+48];'
probe cp-bulk-five-operands                  err 'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s], [g], 16, [s+48], %d;'
probe cp-bulk-destination-global             err 'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [g], [g], 16, [s+48];'
probe cp-bulk-source-shared                  err 'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s], [s], 16, [s+48];'
probe cp-bulk-mbarrier-global                err 'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s], [g], 16, [g];'
probe cp-bulk-no-completion                  err 'cp.async.bulk.shared::cta.global [s], [g], 16, [s+48];'
probe cp-bulk-shared                         err 'cp.async.bulk.shared.global.mbarrier::complete_tx::bytes [s], [g], 16, [s+48];'
# PART: a bulk copy to `.shared::cluster`
probe cp-bulk-cluster                        ok  'cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%d], [g], 16, [%d];'
# PART: a bulk copy to `.shared::cluster`
probe cp-bulk-cluster-variable               ok  'cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [s], [g], 16, [s+48];'
# PART: the bulk async-groups
probe cp-bulk-to-global                      ok  'cp.async.bulk.global.shared::cta.bulk_group [g], [s], 16;'
probe cp-bulk-to-global-mbarrier             err 'cp.async.bulk.global.shared::cta.mbarrier::complete_tx::bytes [g], [s], 16, [s+48];'
probe cp-bulk-group-to-shared                err 'cp.async.bulk.shared::cta.global.bulk_group [s], [g], 16;'
# PART: a cache hint
probe cp-bulk-cache-hint                     ok  'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes.L2::cache_hint [s], [g], 16, [s+48], %d;'
# PART: `.ignore_oob`
probe cp-bulk-ignore-oob                     ok  'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes.ignore_oob [s], [g], 16, 1, 2, [s+48];'
# PART: in the spec from PTX 9.3; the ptxas of CUDA 13.2 does not know it
probe cp-bulk-weak                           err 'cp.async.bulk.weak.shared::cta.global.mbarrier::complete_tx::bytes [s], [g], 16, [s+48];'
# PART: the bulk async-groups
probe cp-bulk-commit-group                   ok  'cp.async.bulk.commit_group;'
# PART: the bulk async-groups
probe cp-bulk-wait-group                     ok  'cp.async.bulk.wait_group 0;'
# PART: `cp.reduce.async.bulk`
probe cp-reduce-bulk                         ok  'cp.reduce.async.bulk.shared::cluster.shared::cta.mbarrier::complete_tx::bytes.add.u32 [%d], [s], 16, [%d];'

## mbarrier (9.7.15.16); examples in Tests/Instructions/Mbarrier.lean
probe mbar-init                              ok  'mbarrier.init.shared.b64 [s], 1;'
probe mbar-init-cta                          ok  'mbarrier.init.shared::cta.b64 [s], 1;'
probe mbar-init-generic                      ok  'mbarrier.init.b64 [%d], 1;'
probe mbar-init-generic-var                  ok  'mbarrier.init.b64 [s], 1;'
probe mbar-init-generic-global               err 'mbarrier.init.b64 [g], 1;'
probe mbar-init-generic-local                err 'mbarrier.init.b64 [l], 1;'
probe mbar-arrive-generic-global             err 'mbarrier.arrive.b64 %bd, [g];'
probe mbar-init-count-register               ok  'mbarrier.init.shared.b64 [s], %r;'
probe mbar-init-count-u64                    err 'mbarrier.init.shared.b64 [s], %d;'
probe mbar-init-count-b32                    ok  'mbarrier.init.shared.b64 [s], %br;'
probe mbar-init-count-s32                    ok  'mbarrier.init.shared.b64 [s], %s;'
probe mbar-init-count-u16                    err 'mbarrier.init.shared.b64 [s], %h;'
probe mbar-init-offset                       ok  'mbarrier.init.shared.b64 [s+8], 1;'
probe mbar-init-register                     ok  'mbarrier.init.shared.b64 [%d], 1;'
probe mbar-init-register-offset              ok  'mbarrier.init.shared.b64 [%d+8], 1;'
# PART: an address in a register of 32 bits
probe mbar-init-register-u32                 ok  'mbarrier.init.shared.b64 [%r], 1;'
probe mbar-init-zero                         err 'mbarrier.init.shared.b64 [s], 0;'
probe mbar-init-max                          ok  'mbarrier.init.shared.b64 [s], 1048575;'
probe mbar-init-over                         err 'mbarrier.init.shared.b64 [s], 1048576;'
probe mbar-init-negative                     err 'mbarrier.init.shared.b64 [s], -1;'
probe mbar-init-no-type                      err 'mbarrier.init.shared [s], 1;'
probe mbar-init-b32                          err 'mbarrier.init.shared.b32 [s], 1;'
probe mbar-init-u64                          err 'mbarrier.init.shared.u64 [s], 1;'
probe mbar-init-global                       err 'mbarrier.init.global.b64 [g], 1;'
probe mbar-init-global-var                   err 'mbarrier.init.shared.b64 [g], 1;'
probe mbar-init-cluster                      err 'mbarrier.init.shared::cluster.b64 [s], 1;'
# PART: in the spec from PTX 9.3; the ptxas of CUDA 13.2 does not know it
probe mbar-init-layout                       err 'mbarrier.init.layout::v0.shared.b64 [s], 1;'
probe mbar-init-guard                        ok  '@%p mbarrier.init.shared.b64 [s], 1;'
probe mbar-init-no-count                     err 'mbarrier.init.shared.b64 [s];'
# STRICTER: the syntax of the spec has the state space before the type
probe mbar-init-type-first                   ok  'mbarrier.init.b64.shared [s], 1;'
probe mbar-init-no-brackets                  err 'mbarrier.init.shared.b64 s, 1;'
probe mbar-init-sem                          err 'mbarrier.init.release.cta.shared.b64 [s], 1;'
probe mbar-inval                             ok  'mbarrier.inval.shared.b64 [s];'
probe mbar-inval-cta                         ok  'mbarrier.inval.shared::cta.b64 [s];'
probe mbar-inval-generic                     ok  'mbarrier.inval.b64 [%d];'
probe mbar-inval-count                       err 'mbarrier.inval.shared.b64 [s], 1;'
probe mbar-inval-cluster                     err 'mbarrier.inval.shared::cluster.b64 [s];'
probe mbar-arrive                            ok  'mbarrier.arrive.shared.b64 %bd, [s];'
probe mbar-arrive-cta                        ok  'mbarrier.arrive.shared::cta.b64 %bd, [s];'
probe mbar-arrive-generic                    ok  'mbarrier.arrive.b64 %bd, [%d];'
probe mbar-arrive-u64                        ok  'mbarrier.arrive.shared.b64 %d, [s];'
probe mbar-arrive-f64                        err 'mbarrier.arrive.shared.b64 %fd, [s];'
probe mbar-arrive-b32                        err 'mbarrier.arrive.shared.b64 %br, [s];'
probe mbar-arrive-b128                       err 'mbarrier.arrive.shared.b64 %q, [s];'
# PART: a component of a vector register as destination (D1, D2)
probe mbar-arrive-component                  ok  'mbarrier.arrive.shared.b64 %vd.x, [s];'
probe mbar-arrive-sink                       ok  'mbarrier.arrive.shared.b64 _, [s];'
probe mbar-arrive-no-state                   err 'mbarrier.arrive.shared.b64 [s];'
probe mbar-arrive-count                      ok  'mbarrier.arrive.shared.b64 %bd, [s], 2;'
probe mbar-arrive-count-register             ok  'mbarrier.arrive.shared.b64 %bd, [s], %r;'
probe mbar-arrive-count-u64                  err 'mbarrier.arrive.shared.b64 %bd, [s], %d;'
probe mbar-arrive-count-zero                 err 'mbarrier.arrive.shared.b64 %bd, [s], 0;'
probe mbar-arrive-count-over                 ok  'mbarrier.arrive.shared.b64 %bd, [s], 1048576;'
probe mbar-arrive-nocomplete                 ok  'mbarrier.arrive.noComplete.shared.b64 %bd, [s], 1;'
probe mbar-arrive-nocomplete-no-count        err 'mbarrier.arrive.noComplete.shared.b64 %bd, [s];'
probe mbar-arrive-nocomplete-register        ok  'mbarrier.arrive.noComplete.shared.b64 %bd, [s], %r;'
probe mbar-arrive-nocomplete-release         ok  'mbarrier.arrive.noComplete.release.cta.shared.b64 %bd, [s], 1;'
probe mbar-arrive-nocomplete-relaxed         err 'mbarrier.arrive.noComplete.relaxed.cta.shared.b64 %bd, [s], 1;'
probe mbar-arrive-release-cta                ok  'mbarrier.arrive.release.cta.shared.b64 %bd, [s];'
# PART: the scope `.cluster`
probe mbar-arrive-release-cluster            ok  'mbarrier.arrive.release.cluster.shared.b64 %bd, [s];'
probe mbar-arrive-relaxed-cta                ok  'mbarrier.arrive.relaxed.cta.shared.b64 %bd, [s];'
probe mbar-arrive-release-gpu                err 'mbarrier.arrive.release.gpu.shared.b64 %bd, [s];'
probe mbar-arrive-release-alone              err 'mbarrier.arrive.release.shared.b64 %bd, [s];'
probe mbar-arrive-cta-alone                  err 'mbarrier.arrive.cta.shared.b64 %bd, [s];'
probe mbar-arrive-acquire                    err 'mbarrier.arrive.acquire.cta.shared.b64 %bd, [s];'
probe mbar-arrive-expect                     ok  'mbarrier.arrive.expect_tx.shared.b64 %bd, [s], 16;'
probe mbar-arrive-expect-register            ok  'mbarrier.arrive.expect_tx.shared.b64 %bd, [s], %r;'
probe mbar-arrive-expect-no-count            err 'mbarrier.arrive.expect_tx.shared.b64 %bd, [s];'
probe mbar-arrive-expect-two                 err 'mbarrier.arrive.expect_tx.shared.b64 %bd, [s], 16, 2;'
probe mbar-arrive-expect-nocomplete          err 'mbarrier.arrive.expect_tx.noComplete.shared.b64 %bd, [s], 16;'
# PART: an object in the shared memory of another CTA of the cluster
probe mbar-arrive-cluster-sink               ok  'mbarrier.arrive.shared::cluster.b64 _, [%d];'
probe mbar-arrive-cluster-state              err 'mbarrier.arrive.shared::cluster.b64 %bd, [%d];'
probe mbar-arrive-guard                      ok  '@%p mbarrier.arrive.shared.b64 %bd, [s];'
# STRICTER: the syntax of the spec has the synchronization before the state space
probe mbar-arrive-space-first                ok  'mbarrier.arrive.shared.release.cta.b64 %bd, [s];'
probe mbar-drop                              ok  'mbarrier.arrive_drop.shared.b64 %bd, [s];'
probe mbar-drop-sink                         ok  'mbarrier.arrive_drop.shared.b64 _, [s];'
probe mbar-drop-count                        ok  'mbarrier.arrive_drop.shared.b64 %bd, [s], 2;'
probe mbar-drop-nocomplete                   ok  'mbarrier.arrive_drop.noComplete.shared.b64 %bd, [s], 1;'
probe mbar-drop-expect                       ok  'mbarrier.arrive_drop.expect_tx.shared.b64 %bd, [s], 16;'
probe mbar-drop-release                      ok  'mbarrier.arrive_drop.release.cta.shared.b64 %bd, [s];'
probe mbar-test                              ok  'mbarrier.test_wait.shared.b64 %p, [s], %bd;'
probe mbar-test-cta                          ok  'mbarrier.test_wait.shared::cta.b64 %p, [s], %bd;'
probe mbar-test-generic                      ok  'mbarrier.test_wait.b64 %p, [%d], %bd;'
probe mbar-test-state-u64                    ok  'mbarrier.test_wait.shared.b64 %p, [s], %d;'
probe mbar-test-state-b32                    err 'mbarrier.test_wait.shared.b64 %p, [s], %br;'
probe mbar-test-state-constant               ok  'mbarrier.test_wait.shared.b64 %p, [s], 5;'
probe mbar-test-not-pred                     err 'mbarrier.test_wait.shared.b64 %r, [s], %bd;'
probe mbar-test-sink                         err 'mbarrier.test_wait.shared.b64 _, [s], %bd;'
probe mbar-test-no-state                     err 'mbarrier.test_wait.shared.b64 %p, [s];'
probe mbar-test-hint                         err 'mbarrier.test_wait.shared.b64 %p, [s], %bd, %r;'
probe mbar-test-parity                       ok  'mbarrier.test_wait.parity.shared.b64 %p, [s], %r;'
probe mbar-test-parity-constant              ok  'mbarrier.test_wait.parity.shared.b64 %p, [s], 1;'
probe mbar-test-parity-two                   err 'mbarrier.test_wait.parity.shared.b64 %p, [s], 2;'
probe mbar-test-parity-b32                   ok  'mbarrier.test_wait.parity.shared.b64 %p, [s], %br;'
probe mbar-test-parity-u64                   err 'mbarrier.test_wait.parity.shared.b64 %p, [s], %d;'
probe mbar-test-acquire-cta                  ok  'mbarrier.test_wait.acquire.cta.shared.b64 %p, [s], %bd;'
# PART: the scope `.cluster`
probe mbar-test-acquire-cluster              ok  'mbarrier.test_wait.acquire.cluster.shared.b64 %p, [s], %bd;'
probe mbar-test-relaxed-cta                  ok  'mbarrier.test_wait.relaxed.cta.shared.b64 %p, [s], %bd;'
probe mbar-test-release                      err 'mbarrier.test_wait.release.cta.shared.b64 %p, [s], %bd;'
probe mbar-test-acquire-alone                err 'mbarrier.test_wait.acquire.shared.b64 %p, [s], %bd;'
probe mbar-test-parity-acquire               ok  'mbarrier.test_wait.parity.acquire.cta.shared.b64 %p, [s], %r;'
probe mbar-test-acquire-parity               err 'mbarrier.test_wait.acquire.cta.parity.shared.b64 %p, [s], %r;'
probe mbar-test-cluster                      err 'mbarrier.test_wait.shared::cluster.b64 %p, [%d], %bd;'
# PART: in the spec from PTX 9.3; the ptxas of CUDA 13.2 does not know it
probe mbar-test-phase-type                   err 'mbarrier.test_wait.phase_type::primary.shared.b64 %p, [s], %bd;'
probe mbar-test-guard                        ok  '@%p mbarrier.test_wait.shared.b64 %p2, [s], %bd;'
probe mbar-test-guard-same                   ok  '@%p mbarrier.test_wait.shared.b64 %p, [s], %bd;'
probe mbar-try                               ok  'mbarrier.try_wait.shared.b64 %p, [s], %bd;'
probe mbar-try-hint                          ok  'mbarrier.try_wait.shared.b64 %p, [s], %bd, %r;'
probe mbar-try-hint-constant                 ok  'mbarrier.try_wait.shared.b64 %p, [s], %bd, 1000;'
probe mbar-try-hint-u64                      err 'mbarrier.try_wait.shared.b64 %p, [s], %bd, %d;'
probe mbar-try-two-hints                     err 'mbarrier.try_wait.shared.b64 %p, [s], %bd, %r, %r;'
probe mbar-try-parity                        ok  'mbarrier.try_wait.parity.shared.b64 %p, [s], %r;'
probe mbar-try-parity-hint                   ok  'mbarrier.try_wait.parity.shared.b64 %p, [s], %r, %r2;'
probe mbar-try-acquire-cta                   ok  'mbarrier.try_wait.acquire.cta.shared.b64 %p, [s], %bd;'
# PART: the scope `.cluster`
probe mbar-try-relaxed-cluster               ok  'mbarrier.try_wait.relaxed.cluster.shared.b64 %p, [s], %bd;'
probe mbar-pending                           ok  'mbarrier.pending_count.b64 %r, %bd;'
probe mbar-pending-u64-state                 ok  'mbarrier.pending_count.b64 %r, %d;'
probe mbar-pending-u64-count                 err 'mbarrier.pending_count.b64 %d, %bd;'
probe mbar-pending-b32-count                 ok  'mbarrier.pending_count.b64 %br, %bd;'
probe mbar-pending-constant                  ok  'mbarrier.pending_count.b64 %r, 5;'
probe mbar-pending-shared                    err 'mbarrier.pending_count.shared.b64 %r, %bd;'
# PART: in the spec from PTX 9.3; the ptxas of CUDA 13.2 does not know it
probe mbar-pending-layout                    err 'mbarrier.pending_count.layout::v0.b64 %r, %bd;'
probe mbar-pending-sink                      err 'mbarrier.pending_count.b64 _, %bd;'
probe mbar-expect                            ok  'mbarrier.expect_tx.shared.b64 [s], 16;'
probe mbar-expect-register                   ok  'mbarrier.expect_tx.shared.b64 [s], %r;'
probe mbar-expect-generic                    ok  'mbarrier.expect_tx.b64 [%d], 16;'
probe mbar-expect-relaxed-cta                ok  'mbarrier.expect_tx.relaxed.cta.shared.b64 [s], 16;'
# PART: the scope `.cluster`
probe mbar-expect-relaxed-cluster            ok  'mbarrier.expect_tx.relaxed.cluster.shared.b64 [s], 16;'
probe mbar-expect-release                    err 'mbarrier.expect_tx.release.cta.shared.b64 [s], 16;'
# PART: an object in the shared memory of another CTA of the cluster
probe mbar-expect-cluster                    ok  'mbarrier.expect_tx.shared::cluster.b64 [%d], 16;'
probe mbar-expect-no-count                   err 'mbarrier.expect_tx.shared.b64 [s];'
probe mbar-expect-zero                       ok  'mbarrier.expect_tx.shared.b64 [s], 0;'
probe mbar-expect-over                       ok  'mbarrier.expect_tx.shared.b64 [s], 1048576;'
probe mbar-complete                          ok  'mbarrier.complete_tx.shared.b64 [s], 16;'
probe mbar-complete-register                 ok  'mbarrier.complete_tx.shared.b64 [s], %r;'
probe mbar-complete-generic                  ok  'mbarrier.complete_tx.b64 [%d], 16;'
probe mbar-complete-relaxed-cta              ok  'mbarrier.complete_tx.relaxed.cta.shared.b64 [s], 16;'
# PART: in the spec from PTX 9.3; the ptxas of CUDA 13.2 does not know it
probe mbar-check-layout                      err 'mbarrier.check_layout.layout::v0.shared::cta.b64 %p, [s];'
probe mbar-no-operation                      err 'mbarrier.shared.b64 [s];'
probe mbar-unknown                           err 'mbarrier.wait.shared.b64 %p, [s], %bd;'
probe mbar-cp-arrive                         ok  'cp.async.mbarrier.arrive.shared.b64 [s];'
probe mbar-cp-arrive-noinc                   ok  'cp.async.mbarrier.arrive.noinc.shared.b64 [s];'
probe cp-async-mbarrier-arrive-cta         ok  'cp.async.mbarrier.arrive.shared::cta.b64 [s];'
probe cp-async-mbarrier-arrive-noinc-cta   ok  'cp.async.mbarrier.arrive.noinc.shared::cta.b64 [s];'
probe cp-async-mbarrier-arrive-generic     ok  'cp.async.mbarrier.arrive.b64 [%d];'
probe cp-async-mbarrier-arrive-noinc-generic ok  'cp.async.mbarrier.arrive.noinc.b64 [%d];'
probe cp-async-mbarrier-arrive-variable    ok  'cp.async.mbarrier.arrive.b64 [s];'
probe cp-async-mbarrier-arrive-register    ok  'cp.async.mbarrier.arrive.shared.b64 [%d];'
probe cp-async-mbarrier-arrive-offset      ok  'cp.async.mbarrier.arrive.shared.b64 [s+8];'
# STRICTER: `.noinc` comes before the state space (9.7.15.16.18)
probe cp-async-mbarrier-arrive-noinc-last  ok  'cp.async.mbarrier.arrive.shared.noinc.b64 [s];'
probe cp-async-mbarrier-arrive-cluster     err 'cp.async.mbarrier.arrive.shared::cluster.b64 [s];'
probe cp-async-mbarrier-arrive-global      err 'cp.async.mbarrier.arrive.global.b64 [g];'
probe cp-async-mbarrier-arrive-global-variable err 'cp.async.mbarrier.arrive.shared.b64 [g];'
probe cp-async-mbarrier-arrive-generic-global ok  'cp.async.mbarrier.arrive.b64 [g];'
probe cp-async-mbarrier-arrive-generic-local ok  'cp.async.mbarrier.arrive.noinc.b64 [l];'
probe cp-async-mbarrier-arrive-generic-const err 'cp.async.mbarrier.arrive.b64 [c];'
probe cp-async-mbarrier-arrive-generic-param err 'cp.async.mbarrier.arrive.b64 [pbuf];'
probe cp-async-mbarrier-arrive-local-variable err 'cp.async.mbarrier.arrive.shared.b64 [l];'
probe cp-async-mbarrier-arrive-u64         err 'cp.async.mbarrier.arrive.shared.u64 [s];'
probe cp-async-mbarrier-arrive-no-type     err 'cp.async.mbarrier.arrive.shared [s];'
probe cp-async-mbarrier-arrive-count       err 'cp.async.mbarrier.arrive.shared.b64 [s], 1;'
probe cp-async-mbarrier-arrive-no-operand  err 'cp.async.mbarrier.arrive.shared.b64;'
probe cp-async-mbarrier-arrive-no-brackets err 'cp.async.mbarrier.arrive.shared.b64 %d;'
probe cp-async-mbarrier-arrive-noinc-twice err 'cp.async.mbarrier.arrive.noinc.noinc.shared.b64 [s];'
probe cp-async-mbarrier-arrive-sem         err 'cp.async.mbarrier.arrive.release.cta.shared.b64 [s];'
probe cp-async-mbarrier-arrive-guard       ok  '@%p cp.async.mbarrier.arrive.shared.b64 [s];'
# PART: an address register of 32 bits, which `ptxas` takes for shared memory
probe cp-async-mbarrier-arrive-narrow-register ok  'cp.async.mbarrier.arrive.shared.b64 [%r];'
probe cp-async-mbarrier-other              err 'cp.async.mbarrier.init.shared.b64 [s];'

## membar, fence (9.7.15.4); examples in Tests/Instructions/Fence.lean
probe membar-cta                           ok  'membar.cta;'
probe membar-gl                            ok  'membar.gl;'
probe membar-sys                           ok  'membar.sys;'
probe membar-cluster                       err 'membar.cluster;'
probe membar-gpu                           err 'membar.gpu;'
probe membar-no-level                      err 'membar;'
probe membar-sc                            err 'membar.sc.cta;'
probe membar-two-levels                    err 'membar.cta.cta;'
probe membar-operand                       err 'membar.cta %r;'
probe membar-guard                         ok  '@%p membar.gl;'
probe membar-proxy-alias                   ok  'membar.proxy.alias;'
probe membar-proxy-async                   err 'membar.proxy.async;'
probe membar-proxy-async-global            err 'membar.proxy.async.global;'
probe membar-proxy                         err 'membar.proxy;'
probe membar-proxy-alias-scope             err 'membar.proxy.alias.cta;'
probe fence-cta                            ok  'fence.cta;'
probe fence-cluster                        ok  'fence.cluster;'
probe fence-gpu                            ok  'fence.gpu;'
probe fence-sys                            ok  'fence.sys;'
probe fence-gl                             err 'fence.gl;'
probe fence-no-scope                       err 'fence;'
probe fence-sc-no-scope                    err 'fence.sc;'
probe fence-sc-cta                         ok  'fence.sc.cta;'
probe fence-sc-cluster                     ok  'fence.sc.cluster;'
probe fence-sc-gpu                         ok  'fence.sc.gpu;'
probe fence-sc-sys                         ok  'fence.sc.sys;'
probe fence-acq-rel-cta                    ok  'fence.acq_rel.cta;'
probe fence-acq-rel-cluster                ok  'fence.acq_rel.cluster;'
probe fence-acq-rel-gpu                    ok  'fence.acq_rel.gpu;'
probe fence-acq-rel-sys                    ok  'fence.acq_rel.sys;'
probe fence-acquire-cta                    ok  'fence.acquire.cta;'
probe fence-acquire-cluster                ok  'fence.acquire.cluster;'
probe fence-acquire-gpu                    ok  'fence.acquire.gpu;'
probe fence-acquire-sys                    ok  'fence.acquire.sys;'
probe fence-release-cta                    ok  'fence.release.cta;'
probe fence-release-cluster                ok  'fence.release.cluster;'
probe fence-release-gpu                    ok  'fence.release.gpu;'
probe fence-release-sys                    ok  'fence.release.sys;'
probe fence-relaxed                        err 'fence.relaxed.cta;'
# STRICTER: the syntax of the spec has the semantics before the scope
probe fence-scope-first                    ok  'fence.cta.sc;'
probe fence-two-scopes                     err 'fence.sc.cta.cta;'
probe fence-two-sems                       err 'fence.sc.acq_rel.cta;'
probe fence-operand                        err 'fence.sc.cta %r;'
probe fence-guard                          ok  '@%p fence.sc.cta;'
probe fence-proxy-alias                    ok  'fence.proxy.alias;'
probe fence-proxy-async                    ok  'fence.proxy.async;'
probe fence-proxy-async-global             ok  'fence.proxy.async.global;'
probe fence-proxy-async-cta                ok  'fence.proxy.async.shared::cta;'
probe fence-proxy-async-cluster            ok  'fence.proxy.async.shared::cluster;'
probe fence-proxy-async-shared             err 'fence.proxy.async.shared;'
probe fence-proxy-async-local              err 'fence.proxy.async.local;'
probe fence-proxy-async-const              err 'fence.proxy.async.const;'
probe fence-proxy-async-guard              ok  '@%p fence.proxy.async;'
probe fence-proxy                          err 'fence.proxy;'
probe fence-proxy-generic                  err 'fence.proxy.generic;'
probe fence-proxy-tensormap                err 'fence.proxy.tensormap;'
probe fence-proxy-async-scope              err 'fence.proxy.async.cta;'
probe fence-proxy-async-sem                err 'fence.proxy.async.sc.cta;'
probe fence-proxy-async-twice              err 'fence.proxy.async.global.global;'
probe fence-proxy-async-release            err 'fence.proxy.async.release.sys;'
probe fence-proxy-alias-sc                 err 'fence.proxy.alias.sc.cta;'
probe fence-proxy-alias-scope              err 'fence.proxy.alias.cta;'
# PART: in the spec from PTX 9.4; the ptxas of CUDA 13.2 does not know it
probe fence-proxy-alias-release            err 'fence.proxy.alias.release.sys;'
# PART: in the spec from PTX 9.4; the ptxas of CUDA 13.2 does not know it
probe fence-proxy-alias-acquire            err 'fence.proxy.alias.acquire.sys;'
# PART: a fence that is restricted to `mbarrier.init`
probe fence-mbarrier-init                  ok  'fence.mbarrier_init.release.cluster;'
probe fence-mbarrier-init-cta              err 'fence.mbarrier_init.release.cta;'
probe fence-mbarrier-init-acquire          err 'fence.mbarrier_init.acquire.cluster;'
probe fence-mbarrier-init-no-sem           err 'fence.mbarrier_init.cluster;'
# PART: a fence with `.sync_restrict`
probe fence-sync-restrict-acquire          ok  'fence.acquire.sync_restrict::shared::cluster.cluster;'
# PART: a fence with `.sync_restrict`
probe fence-sync-restrict-release          ok  'fence.release.sync_restrict::shared::cta.cluster;'
probe fence-sync-restrict-release-cluster  err 'fence.release.sync_restrict::shared::cluster.cluster;'
probe fence-sync-restrict-acquire-cta      err 'fence.acquire.sync_restrict::shared::cta.cluster;'
probe fence-sync-restrict-scope            err 'fence.release.sync_restrict::shared::cta.cta;'
# STRICTER: the syntax of the spec has `.sync_restrict` after the semantics
probe fence-sync-restrict-first            ok  'fence.sync_restrict::shared::cta.release.cluster;'
# PART: the tensormap proxy
probe fence-tensormap-release              ok  'fence.proxy.tensormap::generic.release.gpu;'
# PART: the tensormap proxy
probe fence-tensormap-release-cta          ok  'fence.proxy.tensormap::generic.release.cta;'
probe fence-tensormap-release-no-scope     err 'fence.proxy.tensormap::generic.release;'
# PART: the tensormap proxy
probe fence-tensormap-acquire              ok  'fence.proxy.tensormap::generic.acquire.gpu [%d], 128;'
# PART: the tensormap proxy
probe fence-tensormap-acquire-var          ok  'fence.proxy.tensormap::generic.acquire.gpu [g], 128;'
probe fence-tensormap-acquire-64           err 'fence.proxy.tensormap::generic.acquire.gpu [%d], 64;'
probe fence-tensormap-acquire-register     err 'fence.proxy.tensormap::generic.acquire.gpu [%d], %r;'
probe fence-tensormap-acquire-no-operand   err 'fence.proxy.tensormap::generic.acquire.gpu;'
probe fence-tensormap-release-operand      err 'fence.proxy.tensormap::generic.release.gpu [%d], 128;'
probe fence-tensormap-sc                   err 'fence.proxy.tensormap::generic.sc.gpu;'
probe fence-tensormap-reversed             err 'fence.proxy.generic::tensormap.release.gpu;'
# PART: a proxy fence in one direction, with `.sync_restrict`
probe fence-async-generic-acquire          ok  'fence.proxy.async::generic.acquire.sync_restrict::shared::cluster.cluster;'
# PART: a proxy fence in one direction, with `.sync_restrict`
probe fence-async-generic-release          ok  'fence.proxy.async::generic.release.sync_restrict::shared::cta.cluster;'
probe fence-async-generic-plain            err 'fence.proxy.async::generic.release.cluster;'
# PART: in the spec from PTX 9.4; the ptxas of CUDA 13.2 does not know it
probe fence-async-generic-read             err 'fence.proxy.async::generic.release.sync_restrict::shared::cluster::read.cluster;'
# PART: in the spec from PTX 9.3; the ptxas of CUDA 13.2 does not know it
probe fence-fabric                         err 'fence.proxy.generic::fabric.alias.release.sys;'
# PART: in the spec from PTX 9.5; the ptxas of CUDA 13.2 does not know it
probe fence-alias-read                     err 'fence.alias.sync_restrict::read.release.sys;'

## trap (9.7.21.4), exit (9.7.14.7); examples in Tests/Instructions/Trap.lean
probe trap                                 ok  'trap;'
probe trap-guard                           ok  '@%p trap;'
probe trap-operand                         err 'trap %r;'
probe trap-constant                        err 'trap 0;'
probe trap-modifier                        err 'trap.uni;'
probe exit                                 ok  'exit;'
probe exit-guard                           ok  '@%p exit;'
probe exit-operand                         err 'exit %r;'
probe exit-modifier                        err 'exit.uni;'

## applypriority (9.7.10.17); examples in Tests/Instructions/Applypriority.lean
probe applypriority                              ok  'applypriority.global.L2::evict_normal [g], 128;'
probe applypriority-generic                      ok  'applypriority.L2::evict_normal [%d], 128;'
probe applypriority-generic-var                  ok  'applypriority.L2::evict_normal [g], 128;'
probe applypriority-register                     ok  'applypriority.global.L2::evict_normal [%d], 128;'
probe applypriority-offset                       ok  'applypriority.global.L2::evict_normal [%d+128], 128;'
probe applypriority-var-offset                   ok  'applypriority.global.L2::evict_normal [g+128], 128;'
probe applypriority-generic-offset               ok  'applypriority.L2::evict_normal [%d+128], 128;'
probe applypriority-size-hex                     ok  'applypriority.global.L2::evict_normal [g], 0x80;'
probe applypriority-64                           err 'applypriority.global.L2::evict_normal [g], 64;'
probe applypriority-256                          err 'applypriority.global.L2::evict_normal [g], 256;'
probe applypriority-zero                         err 'applypriority.global.L2::evict_normal [g], 0;'
probe applypriority-negative                     err 'applypriority.global.L2::evict_normal [%d], -128;'
probe applypriority-size-register                err 'applypriority.global.L2::evict_normal [g], %r;'
probe applypriority-no-size                      err 'applypriority.global.L2::evict_normal [g];'
probe applypriority-three                        err 'applypriority.global.L2::evict_normal [g], 128, 1;'
probe applypriority-no-priority                  err 'applypriority.global [g], 128;'
probe applypriority-bare                         err 'applypriority [g], 128;'
probe applypriority-level-only                   err 'applypriority.global.L2 [g], 128;'
probe applypriority-evict-first                  err 'applypriority.global.L2::evict_first [g], 128;'
probe applypriority-evict-last                   err 'applypriority.global.L2::evict_last [g], 128;'
probe applypriority-evict-unchanged              err 'applypriority.global.L2::evict_unchanged [g], 128;'
probe applypriority-L1                           err 'applypriority.global.L1::evict_normal [g], 128;'
probe applypriority-two-priorities               err 'applypriority.global.L2::evict_normal.L2::evict_normal [g], 128;'
# STRICTER: the syntax of the spec has the state space before the level
probe applypriority-level-first                  ok  'applypriority.L2::evict_normal.global [g], 128;'
probe applypriority-two-spaces                   err 'applypriority.global.global.L2::evict_normal [g], 128;'
probe applypriority-shared                       err 'applypriority.shared.L2::evict_normal [s], 128;'
probe applypriority-local                        err 'applypriority.local.L2::evict_normal [l], 128;'
probe applypriority-const                        err 'applypriority.const.L2::evict_normal [c], 128;'
probe applypriority-param                        err 'applypriority.param.L2::evict_normal [pa], 128;'
probe applypriority-shared-var                   err 'applypriority.global.L2::evict_normal [s], 128;'
probe applypriority-local-var                    err 'applypriority.global.L2::evict_normal [l], 128;'
probe applypriority-param-var                    err 'applypriority.global.L2::evict_normal [pbuf], 128;'
# ptxas fails with an internal error (C7907); the decoder follows it and says invalid
probe applypriority-generic-shared               err 'applypriority.L2::evict_normal [s], 128;'
# PTX; undefined when it runs: the address is not in the window of global memory
probe applypriority-generic-local                ok  'applypriority.L2::evict_normal [l], 128;'
probe applypriority-generic-const                err 'applypriority.L2::evict_normal [c], 128;'
probe applypriority-generic-param                err 'applypriority.L2::evict_normal [pa], 128;'
probe applypriority-register-u32                 err 'applypriority.global.L2::evict_normal [%r], 128;'
probe applypriority-register-f64                 err 'applypriority.global.L2::evict_normal [%fd], 128;'
probe applypriority-immediate                    err 'applypriority.global.L2::evict_normal [0x1000], 128;'
probe applypriority-no-brackets                  err 'applypriority.global.L2::evict_normal g, 128;'
probe applypriority-kernel                       err 'applypriority.global.L2::evict_normal [k], 128;'
probe applypriority-guard                        ok  '@%p applypriority.global.L2::evict_normal [g], 128;'
probe applypriority-guard-negated                ok  '@!%p applypriority.L2::evict_normal [%d], 128;'
probe applypriority-type                         err 'applypriority.global.L2::evict_normal.u32 [g], 128;'

## discard (9.7.10.20); examples in Tests/Instructions/Discard.lean
probe discard                              ok  'discard.global.L2 [g], 128;'
probe discard-generic                      ok  'discard.L2 [%d], 128;'
probe discard-generic-var                  ok  'discard.L2 [g], 128;'
probe discard-register                     ok  'discard.global.L2 [%d], 128;'
probe discard-offset                       ok  'discard.global.L2 [%d+128], 128;'
probe discard-var-offset                   ok  'discard.global.L2 [g+128], 128;'
probe discard-64                           err 'discard.global.L2 [g], 64;'
probe discard-256                          err 'discard.global.L2 [g], 256;'
probe discard-zero                         err 'discard.global.L2 [g], 0;'
probe discard-size-register                err 'discard.global.L2 [g], %r;'
probe discard-no-size                      err 'discard.global.L2 [g];'
probe discard-no-level                     err 'discard.global [g], 128;'
probe discard-L1                           err 'discard.global.L1 [g], 128;'
# STRICTER: the syntax of the spec has the state space before the level
probe discard-level-first                  ok  'discard.L2.global [g], 128;'
probe discard-shared                       err 'discard.shared.L2 [s], 128;'
probe discard-shared-var                   err 'discard.global.L2 [s], 128;'
probe discard-generic-shared               err 'discard.L2 [s], 128;'
probe discard-local                        err 'discard.local.L2 [l], 128;'
probe discard-const                        err 'discard.const.L2 [c], 128;'
probe discard-register-u32                 err 'discard.global.L2 [%r], 128;'
probe discard-no-brackets                  err 'discard.global.L2 g, 128;'
probe discard-guard                        ok  '@%p discard.global.L2 [g], 128;'
probe discard-type                         err 'discard.global.L2.u32 [g], 128;'
probe discard-three                        err 'discard.global.L2 [g], 128, 1;'

## stacksave, stackrestore, alloca (9.7.19); examples in Tests/Instructions/Stack.lean
probe stacksave                            ok  'stacksave.u64 %d;'
# PART: the type `.u32`
probe stacksave-u32                        ok  'stacksave.u32 %r;'
probe stacksave-u64-into-u32               err 'stacksave.u64 %r;'
probe stacksave-u32-into-u64               err 'stacksave.u32 %d;'
probe stacksave-s64                        err 'stacksave.s64 %d;'
probe stacksave-b64-register               ok  'stacksave.u64 %bd;'
probe stacksave-no-type                    err 'stacksave %d;'
probe stacksave-bucket                     err 'stacksave.u64 _;'
probe stacksave-two                        err 'stacksave.u64 %d, %d;'
# PART: a component of a vector register as destination
probe stacksave-component                  ok  'stacksave.u64 %vd.x;'
probe stacksave-guard                      ok  '@%p stacksave.u64 %d;'
probe stackrestore                         ok  'stackrestore.u64 %d;'
# PART: the type `.u32`
probe stackrestore-u32                     ok  'stackrestore.u32 %r;'
probe stackrestore-u64-from-u32            err 'stackrestore.u64 %r;'
probe stackrestore-constant                err 'stackrestore.u64 0;'
probe stackrestore-b64-register            ok  'stackrestore.u64 %bd;'
probe stackrestore-no-type                 err 'stackrestore %d;'
probe stackrestore-guard                   ok  '@%p stackrestore.u64 %d;'
probe alloca                               ok  'alloca.u64 %d, %d;'
probe alloca-constant                      ok  'alloca.u64 %d, 16;'
probe alloca-align                         ok  'alloca.u64 %d, 16, 16;'
probe alloca-align-1                       ok  'alloca.u64 %d, 16, 1;'
probe alloca-align-3                       err 'alloca.u64 %d, 16, 3;'
probe alloca-align-0                       err 'alloca.u64 %d, 16, 0;'
probe alloca-align-max                     ok  'alloca.u64 %d, 16, 8388608;'
probe alloca-align-over                    err 'alloca.u64 %d, 16, 16777216;'
probe alloca-align-register                err 'alloca.u64 %d, 16, %r;'
probe alloca-zero                          ok  'alloca.u64 %d, 0;'
# PART: the type `.u32`
probe alloca-u32                           ok  'alloca.u32 %r, 16;'
probe alloca-u64-into-u32                  err 'alloca.u64 %r, 16;'
probe alloca-size-u32                      err 'alloca.u64 %d, %r;'
probe alloca-b64-register                  ok  'alloca.u64 %bd, %bd;'
probe alloca-s64                           err 'alloca.s64 %d, 16;'
probe alloca-no-type                       err 'alloca %d, 16;'
probe alloca-bucket                        err 'alloca.u64 _, 16;'
probe alloca-no-size                       err 'alloca.u64 %d;'
probe alloca-four                          err 'alloca.u64 %d, 16, 8, 1;'
probe alloca-guard                         ok  '@%p alloca.u64 %d, 16;'
probe alloca-negative                      ok  'alloca.u64 %d, -16;'

## barrier.cluster (9.7.15.3), ld and st with .shared::cluster; examples in Tests/Instructions/Cluster.lean
probe barrier-cluster-wait                 ok  'barrier.cluster.wait;'
probe barrier-cluster-arrive-aligned       ok  'barrier.cluster.arrive.aligned;'
probe barrier-cluster-wait-aligned         ok  'barrier.cluster.wait.aligned;'
probe barrier-cluster-arrive-release       ok  'barrier.cluster.arrive.release;'
probe barrier-cluster-arrive-relaxed       ok  'barrier.cluster.arrive.relaxed;'
probe barrier-cluster-arrive-release-aligned ok  'barrier.cluster.arrive.release.aligned;'
probe barrier-cluster-arrive-relaxed-aligned ok  'barrier.cluster.arrive.relaxed.aligned;'
# STRICTER: `.aligned` comes after the synchronization (9.7.15.3)
probe barrier-cluster-arrive-aligned-release ok  'barrier.cluster.arrive.aligned.release;'
probe barrier-cluster-arrive-acquire       err 'barrier.cluster.arrive.acquire;'
probe barrier-cluster-wait-acquire         ok  'barrier.cluster.wait.acquire;'
probe barrier-cluster-wait-acquire-aligned ok  'barrier.cluster.wait.acquire.aligned;'
# STRICTER: `.aligned` comes after the synchronization (9.7.15.3)
probe barrier-cluster-wait-aligned-acquire ok  'barrier.cluster.wait.aligned.acquire;'
probe barrier-cluster-wait-release         err 'barrier.cluster.wait.release;'
probe barrier-cluster-wait-relaxed         err 'barrier.cluster.wait.relaxed;'
probe barrier-cluster-red                  err 'barrier.cluster.red.popc.u32 %r, 0, %p;'
probe bar-cluster-arrive                   err 'bar.cluster.arrive;'
probe bar-cluster-wait                     err 'bar.cluster.wait;'
probe barrier-arrive-cluster               err 'barrier.arrive.cluster;'
probe barrier-cluster-arrive-operand       err 'barrier.cluster.arrive 0;'
probe barrier-cluster-wait-operand         err 'barrier.cluster.wait 0;'
probe barrier-cluster-arrive-count         err 'barrier.cluster.arrive 0, 32;'
probe barrier-cluster-alone                err 'barrier.cluster;'
probe barrier-cluster-cta-arrive           err 'barrier.cluster.cta.arrive;'
probe barrier-cta-cluster-arrive           err 'barrier.cta.cluster.arrive;'
probe barrier-cluster-arrive-wait          err 'barrier.cluster.arrive.wait;'
probe barrier-cluster-arrive-twice         err 'barrier.cluster.arrive.arrive;'
probe barrier-cluster-aligned-twice        err 'barrier.cluster.arrive.aligned.aligned;'
probe barrier-cluster-twice                err 'barrier.cluster.cluster.arrive;'
probe barrier-cluster-arrive-guard         ok  '@%p barrier.cluster.arrive;'
# PART: an aligned barrier under a guard
probe barrier-cluster-arrive-aligned-guard ok  '@%p barrier.cluster.arrive.aligned;'
probe barrier-cluster-wait-guard           ok  '@%p barrier.cluster.wait;'
# PART: an aligned barrier under a guard
probe barrier-cluster-wait-aligned-guard   ok  '@%p barrier.cluster.wait.aligned;'
probe barrier-cluster-arrive-uni           err 'barrier.cluster.arrive.uni;'
# COARSE: `bar.warp.sync` (9.7.15.2) is not defined yet; this form of it is not valid
probe barrier-cluster-warp                 err 'barrier.cluster.warp.arrive;'
probe ld-cluster-register                  ok  'ld.shared::cluster.u32 %r, [%d];'
probe ld-cluster-offset                    ok  'ld.shared::cluster.u32 %r, [s+16777216];'
# PART: a vector with `.shared::cluster`
probe ld-cluster-vector                    ok  'ld.shared::cluster.v2.u32 %w, [s];'
probe ld-cluster-global                    err 'ld.shared::cluster.u32 %r, [g];'
probe ld-cluster-weak                      ok  'ld.weak.shared::cluster.u32 %r, [s];'
# PART: an access with a synchronization other than `.weak`
probe ld-cluster-relaxed                   ok  'ld.relaxed.cluster.shared::cluster.u32 %r, [s];'
probe ld-cluster-and-shared                err 'ld.shared::cluster.shared.u32 %r, [s];'
probe ld-cluster-guard                     ok  '@%p ld.shared::cluster.u32 %r, [s];'
probe st-cluster                           ok  'st.shared::cluster.u32 [s], %r;'
probe st-cluster-register                  ok  'st.shared::cluster.u32 [%d], %r;'
# PART: a vector with `.shared::cluster`
probe st-cluster-vector                    ok  'st.shared::cluster.v2.u32 [s], %w;'
probe st-cluster-guard                     ok  '@%p st.shared::cluster.u32 [%d], %r;'
probe ld-cluster-narrow-register           ok  'ld.shared::cluster.u32 %r, [%r2];'
probe st-cluster-narrow-register           ok  'st.shared::cluster.u32 [%r2], %r;'

## activemask (9.7.15.12); examples in Tests/Instructions/Activemask.lean
probe activemask                           ok  'activemask.b32 %br;'
probe activemask-u32-register              ok  'activemask.b32 %r;'
probe activemask-s32-register              ok  'activemask.b32 %s;'
probe activemask-f32-register              ok  'activemask.b32 %f;'
probe activemask-u64-register              err 'activemask.b32 %d;'
probe activemask-b64-register              err 'activemask.b32 %bd;'
probe activemask-u16-register              err 'activemask.b32 %h;'
probe activemask-predicate                 err 'activemask.b32 %p;'
probe activemask-u32                       err 'activemask.u32 %r;'
probe activemask-b64                       err 'activemask.b64 %bd;'
probe activemask-no-type                   err 'activemask %br;'
probe activemask-bucket                    err 'activemask.b32 _;'
probe activemask-component                 ok  'activemask.b32 %vb.x;'
probe activemask-vector                    err 'activemask.b32 %vb;'
probe activemask-constant                  err 'activemask.b32 0;'
probe activemask-two                       err 'activemask.b32 %br, %br;'
probe activemask-none                      err 'activemask.b32;'
probe activemask-guard                     ok  '@%p activemask.b32 %br;'
probe activemask-guard-not                 ok  '@!%p activemask.b32 %br;'
# PART: a component of a vector register as destination, under a guard
probe activemask-guard-component           ok  '@%p activemask.b32 %vb.x;'
probe activemask-sync                      err 'activemask.sync.b32 %br;'
probe activemask-type-twice                err 'activemask.b32.b32 %br;'
probe activemask-special-register          err 'activemask.b32 %tid;'

## and (9.7.9.1); examples in Tests/Instructions/And.lean

probe and-pred                           ok  'and.pred %p, %p, %p2;'
probe and-b16                            ok  'and.b16 %bh, %bh, %bh;'
probe and-b32                            ok  'and.b32 %br, %br, %br;'
probe and-b64                            ok  'and.b64 %bd, %bd, %bd;'
probe and-b8                             err 'and.b8 %b, %b, %b;'
probe and-b128                           err 'and.b128 %q, %q, %q;'
probe and-u16                            err 'and.u16 %h, %h, %h;'
probe and-u32                            err 'and.u32 %r, %r, %r2;'
probe and-s32                            err 'and.s32 %s, %s, %s;'
probe and-u64                            err 'and.u64 %d, %d, %d;'
probe and-f32                            err 'and.f32 %f, %f, %f;'
probe and-u8x4                           err 'and.u8x4 %br, %br, %br;'
probe and-no-type                        err 'and %br, %br, %br;'
probe and-type-twice                     err 'and.b32.b32 %br, %br, %br;'
probe and-two-types                      err 'and.b32.u32 %r, %r, %r;'
probe and-pred-modifier                  err 'and.pred.b32 %br, %br, %br;'
probe and-sat                            err 'and.sat.b32 %br, %br, %br;'
probe and-rounded                        err 'and.rn.b32 %br, %br, %br;'
probe and-ftz                            err 'and.ftz.b32 %br, %br, %br;'
probe and-cc                             err 'and.cc.b32 %br, %br, %br;'
probe and-vector-modifier                err 'and.v2.b32 %w, %w, %w;'
probe and-not-a-type                     err 'and.sync %br, %br, %br;'
probe and-unsigned-registers             ok  'and.b32 %r, %r, %r2;'
probe and-mixed-registers                ok  'and.b32 %s, %r, %br;'
probe and-float-registers                ok  'and.b32 %f, %f, 0x80000000;'
probe and-half-registers                 ok  'and.b16 %fh, %sh, %h;'
probe and-half-pair-register             ok  'and.b32 %hx, %hx, %br;'
probe and-double-registers               ok  'and.b64 %fd, %d, %bd;'
probe and-component-source               ok  'and.b32 %r, %v.x, %v.y;'
probe and-component-destination          ok  'and.b32 %v.x, %r, %r2;'
probe and-component-bits                 ok  'and.b32 %vb.x, %f, %vb.y;'
probe and-wider-source                   err 'and.b32 %r, %d, %r;'
probe and-wider-destination              err 'and.b32 %d, %r, %r;'
probe and-narrower-type                  err 'and.b16 %bh, %r, %bh;'
probe and-narrower-source                err 'and.b32 %r, %b, %r;'
probe and-predicate-source               err 'and.b32 %r, %p, %r;'
probe and-predicate-destination          err 'and.b32 %p, %r, %r;'
probe and-pred-integer-source            err 'and.pred %p, %r, %p;'
probe and-pred-integer-destination       err 'and.pred %r, %p, %p;'
probe and-vector-register                err 'and.b32 %w, %w, %w;'
probe and-special-register               err 'and.b32 %r, %r, %laneid;'
probe and-pred-special-register          err 'and.pred %p, %p, %is_explicit_cluster;'
probe and-bucket                         err 'and.b32 _, %r, %r;'
probe and-pred-bucket                    err 'and.pred _, %p, %p;'
# STRICTER: the syntax of 9.7.9.1 has no `{!}` before a source
probe and-pred-not                       ok  'and.pred %p, !%p, %p2;'
# STRICTER
probe and-pred-not-second                ok  'and.pred %p, %p, !%p2;'
probe and-constant                       ok  'and.b32 %br, %br, 1;'
probe and-constants                      ok  'and.b32 %br, 1, 2;'
probe and-negative-constant              ok  'and.b32 %br, %br, -1;'
probe and-constant-too-big               ok  'and.b16 %bh, %bh, 70000;'
probe and-warp-size                      ok  'and.b32 %r, %r, WARP_SZ;'
probe and-single-constant                ok  'and.b32 %br, %br, 0f3F800000;'
probe and-single-constants               ok  'and.b32 %br, 0f3F800000, 0fBF800000;'
probe and-double-constant                ok  'and.b64 %bd, %bd, 0d3FF0000000000000;'
probe and-decimal-constant               ok  'and.b64 %bd, %bd, 1.5;'
probe and-decimal-constant-b32           err 'and.b32 %br, %br, 1.5;'
probe and-double-constant-b32            err 'and.b32 %br, %br, 0d3FF0000000000000;'
probe and-single-constant-b64            err 'and.b64 %bd, %bd, 0f3F800000;'
probe and-single-constant-b16            err 'and.b16 %bh, %bh, 0f3F800000;'
probe and-pred-constant                  ok  'and.pred %p, %p, 1;'
probe and-pred-constants                 ok  'and.pred %p, 0, 2;'
probe and-pred-negative-constant         ok  'and.pred %p, %p, -1;'
probe and-pred-wide-constant             ok  'and.pred %p, %p, 0x100000000;'
probe and-pred-decimal-constant          err 'and.pred %p, %p, 1.5;'
probe and-pred-single-constant           err 'and.pred %p, %p, 0f3F800000;'
probe and-two-operands                   err 'and.b32 %r, %r;'
probe and-four-operands                  err 'and.b32 %r, %r, %r, %r;'
probe and-address-operand                err 'and.b32 %r, [%r], %r;'
probe and-vector-operand                 err 'and.b32 %r, {%r, %r2}, %r;'
probe and-variable                       err 'and.b64 %d, %d, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe and-variable-offset                ok  'and.b64 %d, %d, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe and-function                       ok  'and.b64 %d, %d, inc;'
# STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
probe and-kernel                         ok  'and.b64 %d, %d, k;'
probe and-guard                          ok  '@%p and.b32 %r, %r, 1;'
probe and-guard-negated                  ok  '@!%p and.pred %p2, %p2, %p;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/and.py`).
probe and-guard-component                ok  '@%p and.b32 %v.y, %r, 1;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe and-guard-first-component          ok  '@%p and.b32 %v.x, %r, 1;'

## or (9.7.9.2); examples in Tests/Instructions/Or.lean

probe or-pred                            ok  'or.pred %p, %p, %p2;'
probe or-b16                             ok  'or.b16 %bh, %bh, %bh;'
probe or-b32                             ok  'or.b32 %br, %br, %br;'
probe or-b64                             ok  'or.b64 %bd, %bd, %bd;'
probe or-b8                              err 'or.b8 %b, %b, %b;'
probe or-b128                            err 'or.b128 %q, %q, %q;'
probe or-u16                             err 'or.u16 %h, %h, %h;'
probe or-u32                             err 'or.u32 %r, %r, %r2;'
probe or-s32                             err 'or.s32 %s, %s, %s;'
probe or-u64                             err 'or.u64 %d, %d, %d;'
probe or-f32                             err 'or.f32 %f, %f, %f;'
probe or-u8x4                            err 'or.u8x4 %br, %br, %br;'
probe or-no-type                         err 'or %br, %br, %br;'
probe or-type-twice                      err 'or.b32.b32 %br, %br, %br;'
probe or-two-types                       err 'or.b32.u32 %r, %r, %r;'
probe or-pred-modifier                   err 'or.pred.b32 %br, %br, %br;'
probe or-sat                             err 'or.sat.b32 %br, %br, %br;'
probe or-rounded                         err 'or.rn.b32 %br, %br, %br;'
probe or-ftz                             err 'or.ftz.b32 %br, %br, %br;'
probe or-cc                              err 'or.cc.b32 %br, %br, %br;'
probe or-vector-modifier                 err 'or.v2.b32 %w, %w, %w;'
probe or-not-a-type                      err 'or.sync %br, %br, %br;'
probe or-unsigned-registers              ok  'or.b32 %r, %r, %r2;'
probe or-mixed-registers                 ok  'or.b32 %s, %r, %br;'
probe or-float-registers                 ok  'or.b32 %f, %f, 0x80000000;'
probe or-half-registers                  ok  'or.b16 %fh, %sh, %h;'
probe or-half-pair-register              ok  'or.b32 %hx, %hx, %br;'
probe or-double-registers                ok  'or.b64 %fd, %d, %bd;'
probe or-component-source                ok  'or.b32 %r, %v.x, %v.y;'
probe or-component-destination           ok  'or.b32 %v.x, %r, %r2;'
probe or-component-bits                  ok  'or.b32 %vb.x, %f, %vb.y;'
probe or-component-last                  ok  'or.b32 %v.z, %r, %v.w;'
probe or-float-component                 ok  'or.b32 %vf.x, %vf.y, 0f3F800000;'
probe or-wider-source                    err 'or.b32 %r, %d, %r;'
probe or-wider-destination               err 'or.b32 %d, %r, %r;'
probe or-narrower-type                   err 'or.b16 %bh, %r, %bh;'
probe or-narrower-source                 err 'or.b32 %r, %b, %r;'
probe or-predicate-source                err 'or.b32 %r, %p, %r;'
probe or-predicate-destination           err 'or.b32 %p, %r, %r;'
probe or-pred-integer-source             err 'or.pred %p, %r, %p;'
probe or-pred-integer-destination        err 'or.pred %r, %p, %p;'
probe or-vector-register                 err 'or.b32 %w, %w, %w;'
probe or-special-register                err 'or.b32 %r, %r, %laneid;'
probe or-pred-special-register           err 'or.pred %p, %p, %is_explicit_cluster;'
probe or-bucket                          err 'or.b32 _, %r, %r;'
probe or-pred-bucket                     err 'or.pred _, %p, %p;'
# STRICTER: the syntax of 9.7.9.2 has no `{!}` before a source
probe or-pred-not                        ok  'or.pred %p, !%p, %p2;'
# STRICTER
probe or-pred-not-second                 ok  'or.pred %p, %p, !%p2;'
# STRICTER
probe or-pred-not-both                   ok  'or.pred %p, !%p, !%p2;'
probe or-not-bits                        err 'or.b32 %r, !%p, %r;'
probe or-not-destination                 err 'or.pred !%p, %p, %p2;'
probe or-constant-destination            err 'or.b32 1, %r, %r;'
probe or-example-mask                    ok  'or.b32 %br, %br, 0x00010001;'
probe or-constant                        ok  'or.b32 %br, %br, 1;'
probe or-constants                       ok  'or.b32 %br, 1, 2;'
probe or-negative-constant               ok  'or.b32 %br, %br, -1;'
probe or-constant-too-big                ok  'or.b16 %bh, %bh, 70000;'
probe or-warp-size                       ok  'or.b32 %r, %r, WARP_SZ;'
probe or-single-constant                 ok  'or.b32 %br, %br, 0f3F800000;'
probe or-single-constants                ok  'or.b32 %br, 0f3F800000, 0fBF800000;'
probe or-double-constant                 ok  'or.b64 %bd, %bd, 0d3FF0000000000000;'
probe or-decimal-constant                ok  'or.b64 %bd, %bd, 1.5;'
probe or-decimal-constant-b32            err 'or.b32 %br, %br, 1.5;'
probe or-double-constant-b32             err 'or.b32 %br, %br, 0d3FF0000000000000;'
probe or-single-constant-b64             err 'or.b64 %bd, %bd, 0f3F800000;'
probe or-single-constant-b16             err 'or.b16 %bh, %bh, 0f3F800000;'
probe or-half-decimal-constant           err 'or.b16 %bh, %bh, 1.5;'
probe or-pred-constant                   ok  'or.pred %p, %p, 1;'
probe or-pred-constants                  ok  'or.pred %p, 0, 2;'
probe or-pred-negative-constant          ok  'or.pred %p, %p, -1;'
probe or-pred-wide-constant              ok  'or.pred %p, %p, 0x100000000;'
probe or-pred-decimal-constant           err 'or.pred %p, %p, 1.5;'
probe or-pred-single-constant            err 'or.pred %p, %p, 0f3F800000;'
probe or-two-operands                    err 'or.b32 %r, %r;'
probe or-four-operands                   err 'or.b32 %r, %r, %r, %r;'
probe or-address-operand                 err 'or.b32 %r, [%r], %r;'
probe or-vector-operand                  err 'or.b32 %r, {%r, %r2}, %r;'
probe or-variable                        err 'or.b64 %d, %d, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe or-variable-offset                 ok  'or.b64 %d, %d, g+4;'
# STRICTER
probe or-variable-offset-first           ok  'or.b64 %d, g+4, %d;'
# STRICTER
probe or-variable-offset-b32             ok  'or.b32 %r, %r, g+4;'
# STRICTER
probe or-variable-offset-b16             ok  'or.b16 %bh, %bh, g+4;'
probe or-pred-variable-offset            err 'or.pred %p, %p, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe or-function                        ok  'or.b64 %d, %d, inc;'
# STRICTER
probe or-function-first                  ok  'or.b64 %d, inc, %d;'
# STRICTER
probe or-function-b32                    ok  'or.b32 %r, %r, inc;'
# STRICTER
probe or-function-b16                    ok  'or.b16 %bh, %bh, inc;'
# STRICTER
probe or-pred-function                   ok  'or.pred %p, %p, inc;'
# STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
probe or-kernel                          ok  'or.b64 %d, %d, k;'
# STRICTER
probe or-kernel-first                    ok  'or.b64 %d, k, %d;'
# STRICTER
probe or-kernel-b32                      ok  'or.b32 %r, %r, k;'
# STRICTER
probe or-kernel-b16                      ok  'or.b16 %bh, %bh, k;'
# STRICTER
probe or-pred-kernel                     ok  'or.pred %p, %p, k;'
probe or-guard                           ok  '@%p or.b32 %r, %r, 1;'
probe or-guard-negated                   ok  '@!%p or.pred %p2, %p2, %p;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/or.py`, with a `.v2` register).
probe or-guard-component                 ok  '@%p or.b32 %v.y, %r, 1;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe or-guard-first-component           ok  '@%p or.b32 %v.x, %r, 1;'
# DEVICE: D1. Where the guard is false the third component of a `.v4` register gets the value of the first (`scripts/probes/or.py`).
probe or-guard-third-component           ok  '@%p or.b32 %v.z, %r, 1;'
# DEVICE: D1. The same for the fourth component.
probe or-guard-last-component            ok  '@!%p or.b32 %v.w, %r, 1;'

## xor (9.7.9.3); examples in Tests/Instructions/Xor.lean

probe xor-pred                           ok  'xor.pred %p, %p, %p2;'
probe xor-b16                            ok  'xor.b16 %bh, %bh, %bh;'
probe xor-b32                            ok  'xor.b32 %br, %br, %br;'
probe xor-b64                            ok  'xor.b64 %bd, %bd, %bd;'
probe xor-one-register                   ok  'xor.b32 %r, %r, %r;'
probe xor-b8                             err 'xor.b8 %b, %b, %b;'
probe xor-b128                           err 'xor.b128 %q, %q, %q;'
probe xor-u16                            err 'xor.u16 %h, %h, %h;'
probe xor-u32                            err 'xor.u32 %r, %r, %r2;'
probe xor-s32                            err 'xor.s32 %s, %s, %s;'
probe xor-u64                            err 'xor.u64 %d, %d, %d;'
probe xor-f32                            err 'xor.f32 %f, %f, %f;'
probe xor-u8x4                           err 'xor.u8x4 %br, %br, %br;'
probe xor-no-type                        err 'xor %br, %br, %br;'
probe xor-type-twice                     err 'xor.b32.b32 %br, %br, %br;'
probe xor-two-types                      err 'xor.b32.u32 %r, %r, %r;'
probe xor-pred-modifier                  err 'xor.pred.b32 %br, %br, %br;'
probe xor-sat                            err 'xor.sat.b32 %br, %br, %br;'
probe xor-rounded                        err 'xor.rn.b32 %br, %br, %br;'
probe xor-ftz                            err 'xor.ftz.b32 %br, %br, %br;'
probe xor-cc                             err 'xor.cc.b32 %br, %br, %br;'
probe xor-vector-modifier                err 'xor.v2.b32 %w, %w, %w;'
probe xor-not-a-type                     err 'xor.sync %br, %br, %br;'
probe xor-unsigned-registers             ok  'xor.b32 %r, %r, %r2;'
probe xor-mixed-registers                ok  'xor.b32 %s, %r, %br;'
probe xor-float-registers                ok  'xor.b32 %f, %f, 0x80000000;'
probe xor-half-registers                 ok  'xor.b16 %fh, %sh, %h;'
probe xor-half-pair-register             ok  'xor.b32 %hx, %hx, %br;'
probe xor-double-registers               ok  'xor.b64 %fd, %d, %bd;'
probe xor-component-source               ok  'xor.b32 %r, %v.x, %v.y;'
probe xor-component-destination          ok  'xor.b32 %v.x, %r, %r2;'
probe xor-component-bits                 ok  'xor.b32 %vb.x, %f, %vb.y;'
probe xor-wider-source                   err 'xor.b32 %r, %d, %r;'
probe xor-wider-destination              err 'xor.b32 %d, %r, %r;'
probe xor-narrower-type                  err 'xor.b16 %bh, %r, %bh;'
probe xor-narrower-source                err 'xor.b32 %r, %b, %r;'
probe xor-predicate-source               err 'xor.b32 %r, %p, %r;'
probe xor-predicate-destination          err 'xor.b32 %p, %r, %r;'
probe xor-pred-integer-source            err 'xor.pred %p, %r, %p;'
probe xor-pred-integer-destination       err 'xor.pred %r, %p, %p;'
probe xor-vector-register                err 'xor.b32 %w, %w, %w;'
probe xor-special-register               err 'xor.b32 %r, %r, %laneid;'
probe xor-pred-special-register          err 'xor.pred %p, %p, %is_explicit_cluster;'
probe xor-bucket                         err 'xor.b32 _, %r, %r;'
probe xor-pred-bucket                    err 'xor.pred _, %p, %p;'
# STRICTER: the syntax of 9.7.9.3 has no `{!}` before a source
probe xor-pred-not                       ok  'xor.pred %p, !%p, %p2;'
# STRICTER
probe xor-pred-not-second                ok  'xor.pred %p, %p, !%p2;'
probe xor-constant                       ok  'xor.b32 %br, %br, 1;'
probe xor-b16-constant                   ok  'xor.b16 %bh, %bh, 0x0001;'
probe xor-constants                      ok  'xor.b32 %br, 1, 2;'
probe xor-negative-constant              ok  'xor.b32 %br, %br, -1;'
probe xor-constant-too-big               ok  'xor.b16 %bh, %bh, 70000;'
probe xor-warp-size                      ok  'xor.b32 %r, %r, WARP_SZ;'
probe xor-single-constant                ok  'xor.b32 %br, %br, 0f3F800000;'
probe xor-single-constants               ok  'xor.b32 %br, 0f3F800000, 0fBF800000;'
probe xor-double-constant                ok  'xor.b64 %bd, %bd, 0d3FF0000000000000;'
probe xor-decimal-constant               ok  'xor.b64 %bd, %bd, 1.5;'
probe xor-decimal-constant-b32           err 'xor.b32 %br, %br, 1.5;'
probe xor-double-constant-b32            err 'xor.b32 %br, %br, 0d3FF0000000000000;'
probe xor-single-constant-b64            err 'xor.b64 %bd, %bd, 0f3F800000;'
probe xor-single-constant-b16            err 'xor.b16 %bh, %bh, 0f3F800000;'
probe xor-pred-constant                  ok  'xor.pred %p, %p, 1;'
probe xor-pred-constants                 ok  'xor.pred %p, 0, 2;'
probe xor-pred-negative-constant         ok  'xor.pred %p, %p, -1;'
probe xor-pred-wide-constant             ok  'xor.pred %p, %p, 0x100000000;'
probe xor-pred-decimal-constant          err 'xor.pred %p, %p, 1.5;'
probe xor-pred-single-constant           err 'xor.pred %p, %p, 0f3F800000;'
probe xor-two-operands                   err 'xor.b32 %r, %r;'
probe xor-four-operands                  err 'xor.b32 %r, %r, %r, %r;'
probe xor-address-operand                err 'xor.b32 %r, [%r], %r;'
probe xor-vector-operand                 err 'xor.b32 %r, {%r, %r2}, %r;'
probe xor-variable                       err 'xor.b64 %d, %d, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe xor-variable-offset                ok  'xor.b64 %d, %d, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe xor-function                       ok  'xor.b64 %d, %d, inc;'
# STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
probe xor-kernel                         ok  'xor.b64 %d, %d, k;'
# STRICTER: the same with `.b32`
probe xor-kernel-b32                     ok  'xor.b32 %r, %r, k;'
# STRICTER: the same as the first source
probe xor-kernel-first                   ok  'xor.b64 %d, k, %d;'
probe xor-guard                          ok  '@%p xor.b32 %r, %r, 1;'
probe xor-guard-negated                  ok  '@!%p xor.pred %p2, %p2, %p;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/xor.py`).
probe xor-guard-component                ok  '@%p xor.b32 %v.y, %r, 1;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe xor-guard-first-component          ok  '@%p xor.b32 %v.x, %r, 1;'

## not (9.7.9.4); examples in Tests/Instructions/Not.lean

probe not-pred                           ok  'not.pred %p, %p2;'
probe not-b16                            ok  'not.b16 %bh, %bh;'
probe not-b32                            ok  'not.b32 %br, %br;'
probe not-b64                            ok  'not.b64 %bd, %bd;'
probe not-b8                             err 'not.b8 %b, %b;'
probe not-b128                           err 'not.b128 %q, %q;'
probe not-u16                            err 'not.u16 %h, %h;'
probe not-u32                            err 'not.u32 %r, %r;'
probe not-s32                            err 'not.s32 %s, %s;'
probe not-u64                            err 'not.u64 %d, %d;'
probe not-f32                            err 'not.f32 %f, %f;'
probe not-u8x4                           err 'not.u8x4 %br, %br;'
probe not-no-type                        err 'not %br, %br;'
probe not-type-twice                     err 'not.b32.b32 %br, %br;'
probe not-two-types                      err 'not.b32.u32 %r, %r;'
probe not-pred-modifier                  err 'not.pred.b32 %br, %br;'
probe not-sat                            err 'not.sat.b32 %br, %br;'
probe not-rounded                        err 'not.rn.b32 %br, %br;'
probe not-ftz                            err 'not.ftz.b32 %br, %br;'
probe not-cc                             err 'not.cc.b32 %br, %br;'
probe not-vector-modifier                err 'not.v2.b32 %w, %w;'
probe not-not-a-type                     err 'not.sync %br, %br;'
probe not-unsigned-registers             ok  'not.b32 %r, %r2;'
probe not-mixed-registers                ok  'not.b32 %s, %r;'
probe not-float-registers                ok  'not.b32 %f, %r;'
probe not-half-registers                 ok  'not.b16 %fh, %sh;'
probe not-half-pair-register             ok  'not.b32 %hx, %br;'
probe not-double-registers               ok  'not.b64 %fd, %d;'
probe not-component-source               ok  'not.b32 %r, %v.x;'
probe not-component-destination          ok  'not.b32 %v.y, %r;'
probe not-component-bits                 ok  'not.b32 %vb.x, %vb.y;'
probe not-wider-source                   err 'not.b32 %r, %d;'
probe not-wider-destination              err 'not.b32 %d, %r;'
probe not-narrower-type                  err 'not.b16 %bh, %r;'
probe not-narrower-source                err 'not.b32 %r, %b;'
probe not-predicate-source               err 'not.b32 %r, %p;'
probe not-predicate-destination          err 'not.b32 %p, %r;'
probe not-pred-integer-source            err 'not.pred %p, %r;'
probe not-pred-integer-destination       err 'not.pred %r, %p;'
probe not-vector-register                err 'not.b32 %w, %w;'
probe not-vector-source                  err 'not.b32 %br, %vb;'
probe not-special-register               err 'not.b32 %r, %laneid;'
probe not-pred-special-register          err 'not.pred %p, %is_explicit_cluster;'
probe not-bucket                         err 'not.b32 _, %r;'
probe not-pred-bucket                    err 'not.pred _, %p;'
probe not-constant-destination           err 'not.b32 0, %r;'
# STRICTER: the syntax of 9.7.9.4 has no `{!}` before the source
probe not-pred-not                       ok  'not.pred %p, !%p2;'
probe not-constant                       ok  'not.b32 %br, 1;'
probe not-negative-constant              ok  'not.b32 %br, -1;'
probe not-constant-too-big               ok  'not.b16 %bh, 70000;'
probe not-sign-constant                  ok  'not.b32 %r, 0x80000000;'
probe not-warp-size                      ok  'not.b32 %r, WARP_SZ;'
probe not-single-constant                ok  'not.b32 %br, 0f3F800000;'
probe not-double-constant                ok  'not.b64 %bd, 0d3FF0000000000000;'
probe not-decimal-constant               ok  'not.b64 %bd, 1.5;'
probe not-negative-decimal-constant      ok  'not.b64 %bd, -2.5;'
probe not-decimal-constant-b32           err 'not.b32 %br, 1.5;'
probe not-double-constant-b32            err 'not.b32 %br, 0d3FF0000000000000;'
probe not-single-constant-b64            err 'not.b64 %bd, 0f3F800000;'
probe not-single-constant-b16            err 'not.b16 %bh, 0f3F800000;'
probe not-pred-constant                  ok  'not.pred %p, 1;'
probe not-pred-zero                      ok  'not.pred %p, 0;'
probe not-pred-negative-constant         ok  'not.pred %p, -1;'
probe not-pred-wide-constant             ok  'not.pred %p, 0x100000000;'
probe not-pred-decimal-constant          err 'not.pred %p, 1.5;'
probe not-pred-single-constant           err 'not.pred %p, 0f3F800000;'
probe not-one-operand                    err 'not.b32 %r;'
probe not-three-operands                 err 'not.b32 %r, %r, %r;'
probe not-address-operand                err 'not.b32 %r, [%r];'
probe not-vector-operand                 err 'not.b32 %r, {%r, %r2};'
probe not-variable                       err 'not.b64 %d, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe not-variable-offset                ok  'not.b64 %d, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe not-function                       ok  'not.b64 %d, inc;'
# STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
probe not-kernel                         ok  'not.b64 %d, k;'
# STRICTER
probe not-kernel-b32                     ok  'not.b32 %r, k;'
probe not-guard                          ok  '@%p not.b32 %r, %r;'
probe not-guard-negated                  ok  '@!%p not.pred %p2, %p;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/not.py`).
probe not-guard-component                ok  '@%p not.b32 %v.y, %r;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe not-guard-first-component          ok  '@%p not.b32 %v.x, %r;'

## cnot (9.7.9.5); examples in Tests/Instructions/Cnot.lean

probe cnot-b16                           ok  'cnot.b16 %bh, %bh;'
probe cnot-b32                           ok  'cnot.b32 %br, %br;'
probe cnot-b64                           ok  'cnot.b64 %bd, %bd;'
probe cnot-pred                          err 'cnot.pred %p, %p2;'
probe cnot-b8                            err 'cnot.b8 %b, %b;'
probe cnot-b128                          err 'cnot.b128 %q, %q;'
probe cnot-u16                           err 'cnot.u16 %h, %h;'
probe cnot-u32                           err 'cnot.u32 %r, %r;'
probe cnot-s32                           err 'cnot.s32 %s, %s;'
probe cnot-u64                           err 'cnot.u64 %d, %d;'
probe cnot-f32                           err 'cnot.f32 %f, %f;'
probe cnot-u8x4                          err 'cnot.u8x4 %br, %br;'
probe cnot-no-type                       err 'cnot %br, %br;'
probe cnot-type-twice                    err 'cnot.b32.b32 %br, %br;'
probe cnot-two-types                     err 'cnot.b32.u32 %r, %r;'
probe cnot-pred-modifier                 err 'cnot.pred.b32 %br, %br;'
probe cnot-sat                           err 'cnot.sat.b32 %br, %br;'
probe cnot-rounded                       err 'cnot.rn.b32 %br, %br;'
probe cnot-ftz                           err 'cnot.ftz.b32 %br, %br;'
probe cnot-cc                            err 'cnot.cc.b32 %br, %br;'
probe cnot-vector-modifier               err 'cnot.v2.b32 %w, %w;'
probe cnot-not-a-type                    err 'cnot.sync %br, %br;'
probe cnot-unsigned-registers            ok  'cnot.b32 %r, %r2;'
probe cnot-mixed-registers               ok  'cnot.b32 %s, %r;'
probe cnot-float-registers               ok  'cnot.b32 %f, %r;'
probe cnot-half-registers                ok  'cnot.b16 %fh, %sh;'
probe cnot-half-pair-register            ok  'cnot.b32 %hx, %br;'
probe cnot-double-registers              ok  'cnot.b64 %fd, %d;'
probe cnot-component-source              ok  'cnot.b32 %r, %v.x;'
probe cnot-component-destination         ok  'cnot.b32 %v.y, %r;'
probe cnot-component-bits                ok  'cnot.b32 %vb.x, %vb.y;'
probe cnot-wider-source                  err 'cnot.b32 %r, %d;'
probe cnot-wider-destination             err 'cnot.b32 %d, %r;'
probe cnot-narrower-type                 err 'cnot.b16 %bh, %r;'
probe cnot-narrower-source               err 'cnot.b32 %r, %b;'
probe cnot-narrower-source-b16           err 'cnot.b16 %h, %b;'
probe cnot-predicate-source              err 'cnot.b32 %r, %p;'
probe cnot-predicate-destination         err 'cnot.b32 %p, %r;'
probe cnot-not-predicate-source          err 'cnot.b32 %r, !%p;'
probe cnot-not-predicate-source-b16      err 'cnot.b16 %bh, !%p;'
probe cnot-vector-register               err 'cnot.b32 %w, %w;'
probe cnot-vector-source                 err 'cnot.b32 %br, %vb;'
probe cnot-special-register              err 'cnot.b32 %r, %laneid;'
probe cnot-bucket                        err 'cnot.b32 _, %r;'
probe cnot-constant-destination          err 'cnot.b32 0, %r;'
probe cnot-constant                      ok  'cnot.b32 %br, 1;'
probe cnot-zero                          ok  'cnot.b32 %br, 0;'
probe cnot-negative-constant             ok  'cnot.b32 %br, -1;'
probe cnot-constant-too-big              ok  'cnot.b16 %bh, 70000;'
probe cnot-constant-cut-to-zero          ok  'cnot.b16 %bh, 65536;'
probe cnot-sign-constant                 ok  'cnot.b32 %r, 0x80000000;'
probe cnot-warp-size                     ok  'cnot.b32 %r, WARP_SZ;'
probe cnot-single-constant               ok  'cnot.b32 %br, 0f3F800000;'
probe cnot-double-constant               ok  'cnot.b64 %bd, 0d3FF0000000000000;'
probe cnot-decimal-constant              ok  'cnot.b64 %bd, 1.5;'
probe cnot-negative-decimal-constant     ok  'cnot.b64 %bd, -2.5;'
probe cnot-negative-zero-constant        ok  'cnot.b64 %bd, -0.0;'
probe cnot-decimal-constant-b32          err 'cnot.b32 %br, 1.5;'
probe cnot-negative-zero-constant-b32    err 'cnot.b32 %br, -0.0;'
probe cnot-double-constant-b32           err 'cnot.b32 %br, 0d3FF0000000000000;'
probe cnot-single-constant-b64           err 'cnot.b64 %bd, 0f3F800000;'
probe cnot-single-constant-b16           err 'cnot.b16 %bh, 0f3F800000;'
probe cnot-one-operand                   err 'cnot.b32 %r;'
probe cnot-three-operands                err 'cnot.b32 %r, %r, %r;'
probe cnot-address-operand               err 'cnot.b32 %r, [%r];'
probe cnot-vector-operand                err 'cnot.b32 %r, {%r, %r2};'
probe cnot-variable                      err 'cnot.b64 %d, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe cnot-variable-offset               ok  'cnot.b64 %d, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe cnot-function                      ok  'cnot.b64 %d, inc;'
# STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
probe cnot-kernel                        ok  'cnot.b64 %d, k;'
# STRICTER
probe cnot-kernel-b32                    ok  'cnot.b32 %r, k;'
# STRICTER: ptxas takes the name of the kernel with a type of 16 bits too
probe cnot-kernel-b16                    ok  'cnot.b16 %h, k;'
probe cnot-guard                         ok  '@%p cnot.b32 %r, %r;'
probe cnot-guard-negated                 ok  '@!%p cnot.b64 %d, %d;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/cnot.py`).
probe cnot-guard-component               ok  '@%p cnot.b32 %v.y, %r;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe cnot-guard-first-component         ok  '@%p cnot.b32 %v.x, %r;'
# lop3 (9.7.9.6): `lop3.b32 d, a, b, c, immLut;` and `lop3.BoolOp.b32 d|p, a, b, c, immLut, q;`
probe lop3-b32                           ok  'lop3.b32 %br, %br, %br, %br, 0x40;'
probe lop3-unsigned-registers            ok  'lop3.b32 %r, %r, %r2, %r, 0x80;'
probe lop3-mixed-registers               ok  'lop3.b32 %f, %s, %r, %br, 0x96;'
probe lop3-half-pair-register            ok  'lop3.b32 %hx, %hx, %r, %r, 0x96;'
probe lop3-b16                           err 'lop3.b16 %bh, %bh, %bh, %bh, 0x40;'
probe lop3-b64                           err 'lop3.b64 %bd, %bd, %bd, %bd, 0x40;'
probe lop3-u32                           err 'lop3.u32 %r, %r, %r, %r, 0x40;'
probe lop3-f32                           err 'lop3.f32 %f, %f, %f, %f, 0x40;'
probe lop3-pred                          err 'lop3.pred %p, %p, %p, %p, 0x40;'
probe lop3-no-type                       err 'lop3 %r, %r, %r, %r, 0x40;'
probe lop3-type-twice                    err 'lop3.b32.b32 %r, %r, %r, %r, 0x40;'
probe lop3-sat                           err 'lop3.sat.b32 %r, %r, %r, %r, 0x40;'
probe lop3-cc                            err 'lop3.cc.b32 %r, %r, %r, %r, 0x40;'
probe lop3-vector-modifier               err 'lop3.v2.b32 %r, %r, %r, %r, 0x40;'
probe lop3-component-destination         ok  'lop3.b32 %v.y, %r, %r, %r, 0x40;'
probe lop3-component-sources             ok  'lop3.b32 %r, %v.x, %vb.y, %v.w, 0x40;'
probe lop3-wider-source                  err 'lop3.b32 %r, %r, %d, %r, 0x40;'
probe lop3-narrower-source               err 'lop3.b32 %r, %bh, %r, %r, 0x40;'
probe lop3-wider-destination             err 'lop3.b32 %d, %r, %r, %r, 0x40;'
probe lop3-predicate-source              err 'lop3.b32 %r, %r, %r, %p, 0x40;'
probe lop3-predicate-destination         err 'lop3.b32 %p, %r, %r, %r, 0x40;'
probe lop3-vector-register               err 'lop3.b32 %w, %r, %r, %r, 0x40;'
probe lop3-special-register              err 'lop3.b32 %r, %r, %r, %laneid, 0x40;'
probe lop3-not-source                    err 'lop3.b32 %r, !%p, %r, %r, 0x40;'
# STRICTER: "the sink symbol '_' may be used in place of the destination operand d when .BoolOp qualifier is specified"
probe lop3-bucket                        ok  'lop3.b32 _, %r, %r, %r, 0x40;'
probe lop3-constants                     ok  'lop3.b32 %r, 1, 2, 3, 0x80;'
probe lop3-negative-constant             ok  'lop3.b32 %r, -1, %r, %r, 0x80;'
probe lop3-wide-constant                 ok  'lop3.b32 %r, %r, 0x100000001, %r, 0x80;'
probe lop3-warp-size                     ok  'lop3.b32 %r, %r, %r, WARP_SZ, 0x80;'
probe lop3-single-constant               ok  'lop3.b32 %r, 0f3F800000, %r, %r, 0x80;'
probe lop3-double-constant               err 'lop3.b32 %r, %r, %r, 0d3FF0000000000000, 0x40;'
probe lop3-decimal-constant              err 'lop3.b32 %r, %r, %r, 1.5, 0x40;'
probe lop3-lut-0                         ok  'lop3.b32 %r, %r, %r, %r, 0;'
probe lop3-lut-255                       ok  'lop3.b32 %r, %r, %r, %r, 255;'
probe lop3-lut-unsigned                  ok  'lop3.b32 %r, %r, %r, %r, 0x80U;'
probe lop3-lut-expression                ok  'lop3.b32 %r, %r, %r, %r, ((0xF0 & 0xCC) | 0xAA) ^ 0xF0;'
probe lop3-lut-warp-size                 ok  'lop3.b32 %r, %r, %r, %r, WARP_SZ;'
# STRICTER: "immLut is an integer constant that can take values from 0 to 255"
probe lop3-lut-256                       ok  'lop3.b32 %r, %r, %r, %r, 256;'
# STRICTER
probe lop3-lut-negative                  ok  'lop3.b32 %r, %r, %r, %r, -1;'
# STRICTER
probe lop3-lut-wide                      ok  'lop3.b32 %r, %r, %r, %r, 0x100000040;'
probe lop3-lut-register                  err 'lop3.b32 %r, %r, %r, %r, %r;'
probe lop3-lut-decimal-float             err 'lop3.b32 %r, %r, %r, %r, 1.5;'
probe lop3-lut-single                    err 'lop3.b32 %r, %r, %r, %r, 0f00000040;'
probe lop3-lut-variable                  err 'lop3.b32 %r, %r, %r, %r, g;'
probe lop3-lut-predicate                 err 'lop3.b32 %r, %r, %r, %r, !%p;'
probe lop3-four-operands                 err 'lop3.b32 %r, %r, %r, 0x40;'
probe lop3-six-operands                  err 'lop3.b32 %r, %r, %r, %r, 0x40, 0x40;'
probe lop3-address-operand               err 'lop3.b32 %r, [%r], %r, %r, 0x40;'
probe lop3-vector-operand                err 'lop3.b32 %r, {%r, %r2}, %r, %r, 0x40;'
probe lop3-variable                      err 'lop3.b32 %r, g, %r, %r, 0x40;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe lop3-variable-offset               ok  'lop3.b32 %r, g+4, %r, %r, 0x40;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe lop3-function                      ok  'lop3.b32 %r, inc, %r, %r, 0x40;'
# STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
probe lop3-kernel                        ok  'lop3.b32 %r, k, %r, %r, 0x40;'
probe lop3-or                            ok  'lop3.or.b32 %r|%p, %r, %r, %r, 0x3f, %p2;'
probe lop3-and                           ok  'lop3.and.b32 %r|%p, %r, %r, %r, 0x3f, %p2;'
probe lop3-and-bucket                    ok  'lop3.and.b32 _|%p, %r, %r, %r, 0x3f, %p2;'
# STRICTER: the syntax of 9.7.9.6 has `lop3.BoolOp.b32`, the Boolean operation before the type, and no example of the section has it after
probe lop3-or-type-first                 ok  'lop3.b32.or %r|%p, %r, %r, %r, 0x3f, %p2;'
# STRICTER
probe lop3-and-type-first                ok  'lop3.b32.and %r|%p, %r, %r, %r, 0x3f, %p2;'
probe lop3-and-type-twice                err 'lop3.and.b32.b32 %r|%p, %r, %r, %r, 0x3f, %p2;'
probe lop3-type-and-type                 err 'lop3.b32.and.b32 %r|%p, %r, %r, %r, 0x3f, %p2;'
probe lop3-and-type-and                  err 'lop3.and.b32.and %r|%p, %r, %r, %r, 0x3f, %p2;'
probe lop3-or-twice-after-type           err 'lop3.b32.or.or %r|%p, %r, %r, %r, 0x3f, %p2;'
probe lop3-xor                           err 'lop3.xor.b32 %r|%p, %r, %r, %r, 0x3f, %p2;'
probe lop3-and-or                        err 'lop3.and.or.b32 %r|%p, %r, %r, %r, 0x3f, %p2;'
probe lop3-and-twice                     err 'lop3.and.and.b32 %r|%p, %r, %r, %r, 0x3f, %p2;'
probe lop3-and-ftz                       err 'lop3.and.ftz.b32 %r|%p, %r, %r, %r, 0x3f, %p2;'
probe lop3-and-b16                       err 'lop3.and.b16 %bh|%p, %bh, %bh, %bh, 0x3f, %p;'
probe lop3-and-no-type                   err 'lop3.and %r|%p, %r, %r, %r, 0x3f, %p2;'
probe lop3-and-predicate-bucket          err 'lop3.and.b32 %r|_, %r, %r, %r, 0x3f, %p2;'
probe lop3-and-one-destination           err 'lop3.and.b32 %r, %r, %r, %r, 0x3f, %p2;'
probe lop3-and-bucket-alone              err 'lop3.and.b32 _, %r, %r, %r, 0x3f, %p2;'
probe lop3-and-no-q                      err 'lop3.and.b32 %r|%p, %r, %r, %r, 0x3f;'
probe lop3-and-two-q                     err 'lop3.and.b32 %r|%p, %r, %r, %r, 0x3f, %p2, %p2;'
probe lop3-pair-without-boolop           err 'lop3.b32 %r|%p, %r, %r, %r, 0x3f, %p2;'
probe lop3-pair-without-q                err 'lop3.b32 %r|%p, %r, %r, %r, 0x3f;'
probe lop3-q-without-boolop              err 'lop3.b32 %r, %r, %r, %r, 0x3f, %p2;'
probe lop3-and-component-pair            err 'lop3.and.b32 %v.y|%p, %r, %r, %r, 0x3f, %p2;'
probe lop3-and-pred-pair                 err 'lop3.and.b32 %r|%r2, %r, %r, %r, 0x3f, %p;'
probe lop3-and-two-predicates            err 'lop3.and.b32 %p|%p2, %r, %r, %r, 0x3f, %p;'
probe lop3-and-swapped-pair              err 'lop3.and.b32 %p2|%r, %r, %r, %r, 0x3f, %p;'
probe lop3-and-wider-destination         err 'lop3.and.b32 %d|%p, %r, %r, %r, 0x3f, %p2;'
probe lop3-and-float-destination         ok  'lop3.and.b32 %f|%p, %f, %f, %f, 0x3f, %p;'
probe lop3-and-half-pair-destination     ok  'lop3.and.b32 %hx|%p, %r, %r, %r, 0x3f, %p;'
probe lop3-and-component-sources         ok  'lop3.and.b32 %r|%p, %v.x, %vb.y, %r, 0x3f, %p2;'
probe lop3-and-narrower-source           err 'lop3.and.b32 %r|%p, %bh, %r, %r, 0x3f, %p2;'
probe lop3-and-constants                 ok  'lop3.and.b32 %r|%p, 1, 2, 3, 0x3f, %p2;'
probe lop3-and-q-is-p                    ok  'lop3.and.b32 %r|%p, %r, %r, %r, 0x3f, %p;'
probe lop3-and-q-constant                ok  'lop3.and.b32 %r|%p, %r, %r, %r, 0x3f, 1;'
probe lop3-and-q-zero                    ok  'lop3.and.b32 %r|%p, %r, %r, %r, 0x3f, 0;'
probe lop3-and-q-wide                    ok  'lop3.and.b32 %r|%p, %r, %r, %r, 0x3f, 0x100000000;'
probe lop3-and-q-negative                ok  'lop3.and.b32 %r|%p, %r, %r, %r, 0x3f, -1;'
probe lop3-and-q-warp-size               ok  'lop3.and.b32 %r|%p, %r, %r, %r, 0x3f, WARP_SZ;'
probe lop3-and-q-decimal                 err 'lop3.and.b32 %r|%p, %r, %r, %r, 0x3f, 1.5;'
probe lop3-and-q-single                  err 'lop3.and.b32 %r|%p, %r, %r, %r, 0x3f, 0f3F800000;'
probe lop3-and-q-u32                     err 'lop3.and.b32 %r|%p, %r, %r, %r, 0x3f, %r;'
probe lop3-and-q-component               err 'lop3.and.b32 %r|%p, %r, %r, %r, 0x3f, %v.x;'
probe lop3-and-q-variable                err 'lop3.and.b32 %r|%p, %r, %r, %r, 0x3f, g;'
probe lop3-and-q-special-register        err 'lop3.and.b32 %r|%p, %r, %r, %r, 0x3f, %is_explicit_cluster;'
# STRICTER: the syntax of 9.7.9.6 has no `{!}` before q, which the spec writes where a complement is an operand (`setp`, `vote`)
probe lop3-and-not-q                     ok  'lop3.and.b32 %r|%p, %r, %r, %r, 0x3f, !%p2;'
# STRICTER: "immLut is an integer constant that can take values from 0 to 255"
probe lop3-and-lut-256                   ok  'lop3.and.b32 %r|%p, %r, %r, %r, 256, %p2;'
# STRICTER
probe lop3-and-lut-wide                  ok  'lop3.and.b32 %r|%p, %r, %r, %r, 0x100000040, %p2;'
probe lop3-and-lut-register              err 'lop3.and.b32 %r|%p, %r, %r, %r, %r, %p2;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe lop3-and-variable-offset           ok  'lop3.and.b32 %r|%p, g+4, %r, %r, 0x3f, %p2;'
probe lop3-guard                         ok  '@%p lop3.b32 %r, %r, %r, %r, 0x40;'
probe lop3-guard-negated                 ok  '@!%p lop3.b32 %r, %r, %r, %r, 0x40;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/lop3.py`).
probe lop3-guard-component               ok  '@%p lop3.b32 %v.y, %r, %r, %r, 0x40;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe lop3-guard-first-component         ok  '@%p lop3.b32 %v.x, %r, %r, %r, 0x40;'
probe lop3-and-guard                     ok  '@%p lop3.and.b32 %r|%p2, %r, %r, %r, 0x3f, %p2;'
probe lop3-and-guard-bucket              ok  '@%p lop3.and.b32 _|%p2, %r, %r, %r, 0x3f, %p2;'
probe lop3-or-guard-is-p                 ok  '@!%p lop3.or.b32 %r|%p, %r, %r, %r, 0x3f, %p;'

## shf (9.7.9.7); examples in Tests/Instructions/Shf.lean

probe shf-l-clamp                        ok  'shf.l.clamp.b32 %r, %r, %r2, %r;'
probe shf-l-wrap                         ok  'shf.l.wrap.b32 %r, %r, %r2, %r;'
probe shf-r-clamp                        ok  'shf.r.clamp.b32 %r, %r, %r2, %r;'
probe shf-r-wrap                         ok  'shf.r.wrap.b32 %r, %r, %r2, %r;'
probe shf-example                        ok  'shf.l.clamp.b32 %br, %r, %r2, 16;'
probe shf-no-mode                        err 'shf.l.b32 %r, %r, %r2, %r;'
probe shf-no-direction                   err 'shf.clamp.b32 %r, %r, %r2, %r;'
probe shf-no-type                        err 'shf.l.clamp %r, %r, %r2, %r;'
probe shf-no-modifier                    err 'shf %r, %r, %r2, %r;'
probe shf-mode-first                     err 'shf.clamp.l.b32 %r, %r, %r2, %r;'
probe shf-type-first                     err 'shf.b32.l.clamp %r, %r, %r2, %r;'
# STRICTER: the syntax of 9.7.9.7 has the mode before the type, `shf.l.mode.b32`
probe shf-type-before-mode               ok  'shf.l.b32.clamp %r, %r, %r2, %r;'
# STRICTER
probe shf-r-type-before-mode             ok  'shf.r.b32.wrap %r, %r, %r2, %r;'
probe shf-two-modes                      err 'shf.l.wrap.clamp.b32 %r, %r, %r2, %r;'
probe shf-two-directions                 err 'shf.l.r.clamp.b32 %r, %r, %r2, %r;'
probe shf-type-twice                     err 'shf.l.clamp.b32.b32 %r, %r, %r2, %r;'
probe shf-other-direction                err 'shf.c.clamp.b32 %r, %r, %r2, %r;'
probe shf-other-mode                     err 'shf.l.sat.b32 %r, %r, %r2, %r;'
probe shf-cc                             err 'shf.l.clamp.cc.b32 %r, %r, %r2, %r;'
probe shf-u32                            err 'shf.l.clamp.u32 %r, %r, %r2, %r;'
probe shf-s32                            err 'shf.r.wrap.s32 %s, %s, %s, %r;'
probe shf-b16                            err 'shf.l.clamp.b16 %bh, %bh, %bh, %r;'
probe shf-b64                            err 'shf.l.clamp.b64 %bd, %bd, %bd, %r;'
probe shf-f32                            err 'shf.l.clamp.f32 %f, %f, %f, %r;'
probe shf-vector-modifier                err 'shf.l.clamp.v2.b32 %w, %w, %w, %r;'
probe shf-mixed-registers                ok  'shf.l.wrap.b32 %f, %hx, %s, %br;'
probe shf-float-registers                ok  'shf.r.clamp.b32 %f, %f, %f, %r;'
probe shf-half-pair-registers            ok  'shf.r.wrap.b32 %hx, %hx, %hx, %r;'
probe shf-signed-amount                  ok  'shf.l.clamp.b32 %r, %r, %r2, %s;'
probe shf-bits-amount                    ok  'shf.l.clamp.b32 %r, %r, %r2, %br;'
probe shf-float-amount                   err 'shf.l.clamp.b32 %r, %r, %r2, %f;'
probe shf-half-pair-amount               err 'shf.l.clamp.b32 %r, %r, %r2, %hx;'
probe shf-component-sources              ok  'shf.l.clamp.b32 %r, %v.x, %v.y, %v.z;'
probe shf-component-destination          ok  'shf.r.wrap.b32 %v.w, %r, %r2, %r;'
probe shf-component-bits                 ok  'shf.r.wrap.b32 %vb.x, %vb.y, %vb.x, %vb.y;'
probe shf-wider-source                   err 'shf.l.clamp.b32 %r, %d, %r2, %r;'
probe shf-wider-second-source            err 'shf.l.clamp.b32 %r, %r, %bd, %r;'
probe shf-wider-amount                   err 'shf.l.clamp.b32 %r, %r, %r2, %d;'
probe shf-wider-destination              err 'shf.l.clamp.b32 %d, %r, %r2, %r;'
probe shf-narrower-source                err 'shf.l.clamp.b32 %r, %bh, %r2, %r;'
probe shf-narrower-amount                err 'shf.l.clamp.b32 %r, %r, %r2, %h;'
probe shf-byte-amount                    err 'shf.l.clamp.b32 %r, %r, %r2, %b;'
probe shf-predicate-source               err 'shf.l.clamp.b32 %r, %p, %r2, %r;'
probe shf-predicate-amount               err 'shf.l.clamp.b32 %r, %r, %r2, %p;'
probe shf-predicate-destination          err 'shf.l.clamp.b32 %p, %r, %r2, %r;'
probe shf-vector-register                err 'shf.l.clamp.b32 %r, %w, %r2, %r;'
probe shf-vector-destination             err 'shf.l.clamp.b32 %w, %r, %r2, %r;'
probe shf-special-register               err 'shf.l.clamp.b32 %r, %laneid, %r2, %r;'
probe shf-special-amount                 err 'shf.l.clamp.b32 %r, %r, %r2, %laneid;'
probe shf-bucket                         err 'shf.l.clamp.b32 _, %r, %r2, %r;'
probe shf-constant-destination           err 'shf.l.clamp.b32 0, %r, %r2, %r;'
probe shf-not-source                     err 'shf.l.clamp.b32 %r, !%p, %r2, %r;'
probe shf-not-amount                     err 'shf.l.clamp.b32 %r, %r, %r2, !%p;'
probe shf-negative-amount                ok  'shf.r.wrap.b32 %r, %r, %r2, -1;'
probe shf-wide-amount                    ok  'shf.l.clamp.b32 %r, %r, %r2, 0x100000000;'
probe shf-warp-amount                    ok  'shf.l.clamp.b32 %r, %r, %r2, WARP_SZ;'
probe shf-single-amount                  err 'shf.l.clamp.b32 %r, %r, %r2, 0f3F800000;'
probe shf-double-amount                  err 'shf.l.clamp.b32 %r, %r, %r2, 0d3FF0000000000000;'
probe shf-decimal-amount                 err 'shf.l.clamp.b32 %r, %r, %r2, 1.5;'
probe shf-constant-sources               ok  'shf.l.clamp.b32 %r, 1, 2, 3;'
probe shf-negative-source                ok  'shf.r.clamp.b32 %r, %r, -1, %r;'
probe shf-wide-source                    ok  'shf.r.clamp.b32 %r, 0x100000000, %r2, %r;'
probe shf-single-source                  ok  'shf.l.clamp.b32 %r, 0f3F800000, %r2, %r;'
probe shf-single-second-source           ok  'shf.l.wrap.b32 %r, %r, 0fBF800000, %r;'
probe shf-double-source                  err 'shf.l.clamp.b32 %r, 0d3FF0000000000000, %r2, %r;'
probe shf-decimal-source                 err 'shf.l.clamp.b32 %r, 1.5, %r2, %r;'
probe shf-three-operands                 err 'shf.l.clamp.b32 %r, %r, %r2;'
probe shf-five-operands                  err 'shf.l.clamp.b32 %r, %r, %r2, %r, %r;'
probe shf-address-operand                err 'shf.l.clamp.b32 %r, [%r], %r2, %r;'
probe shf-vector-operand                 err 'shf.l.clamp.b32 %r, {%r, %r2}, %r2, %r;'
probe shf-variable                       err 'shf.l.clamp.b32 %r, g, %r2, %r;'
probe shf-variable-second-source         err 'shf.l.clamp.b32 %r, %r, g, %r;'
probe shf-variable-amount                err 'shf.l.clamp.b32 %r, %r, %r2, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe shf-variable-offset                ok  'shf.l.clamp.b32 %r, g+4, %r2, %r;'
# STRICTER
probe shf-variable-offset-second-source  ok  'shf.l.clamp.b32 %r, %r, g+4, %r;'
# STRICTER
probe shf-variable-offset-amount         ok  'shf.l.clamp.b32 %r, %r, %r2, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe shf-function                       ok  'shf.l.clamp.b32 %r, inc, %r2, %r;'
# STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
probe shf-kernel                         ok  'shf.r.wrap.b32 %r, %r, k, %r;'
probe shf-function-amount                err 'shf.l.clamp.b32 %r, %r, %r2, inc;'
probe shf-kernel-amount                  err 'shf.l.clamp.b32 %r, %r, %r2, k;'
probe shf-guard                          ok  '@%p shf.l.clamp.b32 %r, %r, %r2, %r;'
probe shf-guard-negated                  ok  '@!%p shf.r.wrap.b32 %r, %r, %r2, %r;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/shf.py`).
probe shf-guard-component                ok  '@%p shf.l.clamp.b32 %v.y, %r, %r2, %r;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe shf-guard-first-component          ok  '@%p shf.r.wrap.b32 %v.x, %r, %r2, %r;'

## shl (9.7.9.8); examples in Tests/Instructions/Shl.lean

probe shl-b16                            ok  'shl.b16 %bh, %bh, %r;'
probe shl-b32                            ok  'shl.b32 %br, %br, %r;'
probe shl-b64                            ok  'shl.b64 %bd, %bd, %r;'
# the example of the section, `shl.b32 q,a,2;`
probe shl-example                        ok  'shl.b32 %br, %br, 2;'
probe shl-b8                             err 'shl.b8 %b, %b, %r;'
probe shl-b128                           err 'shl.b128 %q, %q, %r;'
probe shl-pred                           err 'shl.pred %p, %p, %r;'
probe shl-u16                            err 'shl.u16 %h, %h, %r;'
probe shl-u32                            err 'shl.u32 %r, %r, %r;'
probe shl-s32                            err 'shl.s32 %s, %s, %r;'
probe shl-u64                            err 'shl.u64 %d, %d, %r;'
probe shl-f32                            err 'shl.f32 %f, %f, %r;'
probe shl-no-type                        err 'shl %br, %br, %r;'
probe shl-type-twice                     err 'shl.b32.b32 %br, %br, %r;'
probe shl-two-types                      err 'shl.b32.u32 %r, %r, %r;'
probe shl-sat                            err 'shl.sat.b32 %br, %br, %r;'
probe shl-wrap                           err 'shl.wrap.b32 %br, %br, %r;'
probe shl-clamp                          err 'shl.clamp.b32 %br, %br, %r;'
probe shl-cc                             err 'shl.cc.b32 %br, %br, %r;'
probe shl-vector-modifier                err 'shl.v2.b32 %w, %w, %r;'
probe shl-not-a-type                     err 'shl.sync %br, %br, %r;'
probe shl-unsigned-registers             ok  'shl.b32 %r, %r2, %r;'
probe shl-mixed-registers                ok  'shl.b32 %s, %r, %r2;'
probe shl-float-registers                ok  'shl.b32 %f, %f, %r;'
probe shl-half-registers                 ok  'shl.b16 %fh, %sh, %r;'
probe shl-half-pair-register             ok  'shl.b32 %hx, %br, %r;'
probe shl-double-registers               ok  'shl.b64 %fd, %d, %r;'
probe shl-component-source               ok  'shl.b32 %r, %v.x, %r;'
probe shl-component-destination          ok  'shl.b32 %v.y, %r, %r;'
probe shl-component-bits                 ok  'shl.b64 %vd.x, %vd.y, %r;'
probe shl-wider-source                   err 'shl.b32 %r, %d, %r;'
probe shl-wider-destination              err 'shl.b32 %d, %r, %r;'
probe shl-narrower-type                  err 'shl.b16 %bh, %r, %r;'
probe shl-narrower-source                err 'shl.b32 %r, %b, %r;'
probe shl-predicate-source               err 'shl.b32 %r, %p, %r;'
probe shl-predicate-destination          err 'shl.b32 %p, %r, %r;'
probe shl-vector-register                err 'shl.b32 %w, %w, %r;'
probe shl-vector-source                  err 'shl.b32 %br, %vb, %r;'
probe shl-special-register               err 'shl.b32 %r, %laneid, %r;'
probe shl-bucket                         err 'shl.b32 _, %r, %r;'
probe shl-constant-destination           err 'shl.b32 0, %r, %r;'
probe shl-amount-s32                     ok  'shl.b32 %r, %r, %s;'
probe shl-amount-b32                     ok  'shl.b32 %r, %r, %br;'
probe shl-amount-same                    ok  'shl.b32 %r, %r, %r;'
probe shl-amount-b16-type                ok  'shl.b16 %bh, %bh, %s;'
# DEVICE: D17. A `.b32` register as the amount of `.b64`: where a floating-point instruction wrote it, the assembler converts it as a float (`scripts/probes/shl.py`).
probe shl-amount-b64-type                ok  'shl.b64 %d, %d, %br;'
probe shl-amount-component               ok  'shl.b32 %r, %r, %v.z;'
# DEVICE: D17. The same with a component of a `.b32` vector register.
probe shl-amount-component-bits          ok  'shl.b64 %d, %d, %vb.y;'
probe shl-amount-b16                     err 'shl.b16 %bh, %bh, %bh;'
probe shl-amount-u16                     err 'shl.b16 %bh, %bh, %h;'
probe shl-amount-s16                     err 'shl.b16 %bh, %bh, %sh;'
probe shl-amount-f16                     err 'shl.b16 %bh, %bh, %fh;'
probe shl-amount-u64                     err 'shl.b64 %d, %d, %d;'
probe shl-amount-b64                     err 'shl.b64 %bd, %bd, %bd;'
probe shl-amount-u8                      err 'shl.b32 %r, %r, %b;'
probe shl-amount-f32                     err 'shl.b32 %r, %r, %f;'
probe shl-amount-f16x2                   err 'shl.b32 %r, %r, %hx;'
probe shl-amount-pred                    err 'shl.b32 %r, %r, %p;'
probe shl-amount-not-pred                err 'shl.b32 %r, %r, !%p;'
probe shl-amount-vector                  err 'shl.b32 %r, %r, %w;'
probe shl-amount-special-register        err 'shl.b32 %r, %r, %laneid;'
probe shl-amount-constant                ok  'shl.b32 %r, %r, 2;'
probe shl-amount-width                   ok  'shl.b32 %r, %r, 32;'
probe shl-amount-beyond                  ok  'shl.b32 %r, %r, 33;'
probe shl-amount-max                     ok  'shl.b32 %r, %r, 0xffffffff;'
probe shl-amount-negative                ok  'shl.b32 %r, %r, -1;'
probe shl-amount-wide                    ok  'shl.b32 %r, %r, 0x100000001;'
probe shl-amount-warp-size               ok  'shl.b32 %r, %r, WARP_SZ;'
probe shl-amount-single                  err 'shl.b32 %r, %r, 0f40000000;'
probe shl-amount-double                  err 'shl.b64 %d, %d, 0d4000000000000000;'
probe shl-amount-decimal                 err 'shl.b32 %r, %r, 2.0;'
probe shl-b16-amount-constant            ok  'shl.b16 %bh, %bh, 15;'
probe shl-b16-amount-width               ok  'shl.b16 %bh, %bh, 16;'
probe shl-b16-amount-big                 ok  'shl.b16 %bh, %bh, 65535;'
probe shl-b16-amount-wide                ok  'shl.b16 %bh, %bh, 0x100000001;'
# DEVICE: D16. The assembler takes the constant amount of `.b16` as 16 bits: this shifts by none (`scripts/probes/shl.py`).
probe shl-b16-amount-65536               ok  'shl.b16 %bh, %bh, 65536;'
# DEVICE: D16. This shifts by none.
probe shl-b16-amount-sign                ok  'shl.b16 %bh, %bh, 0x80000000;'
# DEVICE: D16. The 16 bits of `-1` give the result of the section, and the constant is refused with the others.
probe shl-b16-amount-negative            ok  'shl.b16 %bh, %bh, -1;'
probe shl-b64-amount-sign                ok  'shl.b64 %d, %d, 0x80000000;'
probe shl-constant-source                ok  'shl.b32 %r, 1, %r;'
probe shl-constants                      ok  'shl.b32 %r, 1, 2;'
probe shl-negative-constant              ok  'shl.b32 %r, -1, 4;'
probe shl-constant-too-big               ok  'shl.b16 %bh, 70000, 1;'
probe shl-single-constant                ok  'shl.b32 %br, 0f3F800000, 1;'
probe shl-double-constant                ok  'shl.b64 %bd, 0d3FF0000000000000, 1;'
probe shl-decimal-constant               ok  'shl.b64 %bd, 1.5, 1;'
probe shl-negative-decimal-constant      ok  'shl.b64 %d, -2.5, 1;'
probe shl-decimal-constant-b32           err 'shl.b32 %br, 1.5, 1;'
probe shl-double-constant-b32            err 'shl.b32 %br, 0d3FF0000000000000, 1;'
probe shl-single-constant-b64            err 'shl.b64 %bd, 0f3F800000, 1;'
probe shl-single-constant-b16            err 'shl.b16 %bh, 0f3F800000, 1;'
probe shl-single-constants               err 'shl.b32 %r, 0f3F800000, 0f3F800000;'
probe shl-two-operands                   err 'shl.b32 %r, %r;'
probe shl-four-operands                  err 'shl.b32 %r, %r, %r, %r;'
probe shl-address-operand                err 'shl.b32 %r, [%r], %r;'
probe shl-amount-address                 err 'shl.b32 %r, %r, [%r];'
probe shl-vector-operand                 err 'shl.b32 %r, {%r, %r2}, %r;'
probe shl-variable                       err 'shl.b64 %d, g, %r;'
probe shl-amount-variable                err 'shl.b32 %r, %r, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe shl-variable-offset                ok  'shl.b64 %d, g+4, %r;'
# STRICTER: the same as the amount
probe shl-amount-variable-offset         ok  'shl.b32 %r, %r, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe shl-function                       ok  'shl.b64 %d, inc, %r;'
# STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
probe shl-kernel                         ok  'shl.b64 %d, k, %r;'
# STRICTER: the same with `.b32`
probe shl-kernel-b32                     ok  'shl.b32 %r, k, %r;'
probe shl-amount-function                err 'shl.b32 %r, %r, inc;'
probe shl-amount-kernel                  err 'shl.b32 %r, %r, k;'
probe shl-guard                          ok  '@%p shl.b32 %r, %r, 1;'
probe shl-guard-negated                  ok  '@!%p shl.b64 %d, %d, %r;'
probe shl-guard-amount-component         ok  '@%p shl.b32 %r, %r, %v.y;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/shl.py`).
probe shl-guard-component                ok  '@%p shl.b32 %v.y, %r, 1;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe shl-guard-first-component          ok  '@%p shl.b32 %v.x, %r, 1;'

## shr (9.7.9.9); examples in Tests/Instructions/Shr.lean

probe shr-b16                            ok  'shr.b16 %bh, %bh, %r;'
probe shr-b32                            ok  'shr.b32 %br, %br, %r;'
probe shr-b64                            ok  'shr.b64 %bd, %bd, %r;'
probe shr-u16                            ok  'shr.u16 %h, %h, %r;'
probe shr-u32                            ok  'shr.u32 %r, %r, %r;'
probe shr-u64                            ok  'shr.u64 %d, %d, %r;'
probe shr-s16                            ok  'shr.s16 %sh, %sh, %r;'
probe shr-s32                            ok  'shr.s32 %s, %s, %r;'
probe shr-s64                            ok  'shr.s64 %d, %d, %r;'
# the examples of the section, `shr.u16 c,a,2;`, `shr.s32 i,i,1;`, `shr.b16 k,i,j;`
probe shr-example-u16                    ok  'shr.u16 %h, %h, 2;'
probe shr-example-s32                    ok  'shr.s32 %s, %s, 1;'
probe shr-example-b16                    ok  'shr.b16 %bh, %sh, %s;'
probe shr-b8                             err 'shr.b8 %b, %b, %r;'
probe shr-u8                             err 'shr.u8 %b, %b, %r;'
probe shr-s8                             err 'shr.s8 %b, %b, %r;'
probe shr-b128                           err 'shr.b128 %q, %q, %r;'
probe shr-pred                           err 'shr.pred %p, %p, %r;'
probe shr-f16                            err 'shr.f16 %fh, %fh, %r;'
probe shr-f32                            err 'shr.f32 %f, %f, %r;'
probe shr-f64                            err 'shr.f64 %fd, %fd, %r;'
probe shr-no-type                        err 'shr %br, %br, %r;'
probe shr-type-twice                     err 'shr.u32.u32 %r, %r, %r;'
probe shr-two-types                      err 'shr.u32.s32 %r, %r, %r;'
probe shr-bit-and-signed                 err 'shr.b32.s32 %s, %s, %r;'
probe shr-sat                            err 'shr.sat.s32 %s, %s, %r;'
probe shr-wrap                           err 'shr.wrap.b32 %br, %br, %r;'
probe shr-clamp                          err 'shr.clamp.u32 %r, %r, %r;'
probe shr-direction                      err 'shr.r.b32 %br, %br, %r;'
probe shr-cc                             err 'shr.cc.u32 %r, %r, %r;'
probe shr-vector-modifier                err 'shr.v2.u32 %w, %w, %r;'
probe shr-not-a-type                     err 'shr.sync %br, %br, %r;'
probe shr-unsigned-registers             ok  'shr.b32 %r, %r2, %r;'
probe shr-mixed-registers                ok  'shr.s32 %r, %s, %r2;'
probe shr-mixed-registers-unsigned       ok  'shr.u32 %s, %br, %r;'
probe shr-mixed-registers-half           ok  'shr.s16 %h, %bh, %r;'
probe shr-float-registers                ok  'shr.b32 %f, %f, %r;'
probe shr-half-registers                 ok  'shr.b16 %fh, %sh, %r;'
probe shr-half-pair-register             ok  'shr.b32 %hx, %br, %r;'
probe shr-double-registers               ok  'shr.b64 %fd, %d, %r;'
probe shr-unsigned-float-registers       err 'shr.u32 %f, %f, %r;'
probe shr-signed-float-source            err 'shr.s32 %s, %f, %r;'
probe shr-signed-float-destination       err 'shr.s32 %f, %s, %r;'
probe shr-unsigned-half-registers        err 'shr.u16 %fh, %fh, %r;'
probe shr-signed-half-source             err 'shr.s16 %sh, %fh, %r;'
probe shr-unsigned-double-registers      err 'shr.u64 %fd, %fd, %r;'
probe shr-signed-double-source           err 'shr.s64 %d, %fd, %r;'
# STRICTER: an `.f16x2` register is not compatible with an integer type (5.2.1)
probe shr-unsigned-half-pair-register    ok  'shr.u32 %hx, %hx, %r;'
# STRICTER: the same with `.s32`, as the source
probe shr-signed-half-pair-source        ok  'shr.s32 %s, %hx, %r;'
probe shr-component-source               ok  'shr.s32 %s, %v.x, %r;'
probe shr-component-destination          ok  'shr.u32 %v.y, %r, %r;'
probe shr-component-bits                 ok  'shr.s64 %vd.x, %vd.y, %r;'
probe shr-component-half                 ok  'shr.u16 %vh.x, %vh.y, %r;'
probe shr-wider-source                   err 'shr.u32 %r, %d, %r;'
probe shr-wider-destination              err 'shr.s32 %d, %s, %r;'
probe shr-narrower-type                  err 'shr.s16 %sh, %s, %r;'
probe shr-narrower-source                err 'shr.u32 %r, %h, %r;'
probe shr-byte-source                    err 'shr.u16 %h, %b, %r;'
probe shr-predicate-source               err 'shr.s32 %s, %p, %r;'
probe shr-predicate-destination          err 'shr.u32 %p, %r, %r;'
probe shr-vector-register                err 'shr.u32 %w, %w, %r;'
probe shr-vector-source                  err 'shr.b32 %br, %vb, %r;'
probe shr-special-register               err 'shr.u32 %r, %laneid, %r;'
probe shr-bucket                         err 'shr.s32 _, %s, %r;'
probe shr-constant-destination           err 'shr.u32 0, %r, %r;'
probe shr-amount-s32                     ok  'shr.u32 %r, %r, %s;'
probe shr-amount-b32                     ok  'shr.s32 %s, %s, %br;'
probe shr-amount-same                    ok  'shr.s32 %s, %s, %s;'
probe shr-amount-u16-type                ok  'shr.u16 %h, %h, %s;'
probe shr-amount-s16-type                ok  'shr.s16 %sh, %sh, %br;'
probe shr-amount-s64-type                ok  'shr.s64 %d, %d, %s;'
# DEVICE: D17. A `.b32` register as the amount of a 64-bit type: where a floating-point instruction wrote it, the assembler converts it as a float (`scripts/probes/shr.py`).
probe shr-amount-b64-bits                ok  'shr.b64 %bd, %bd, %br;'
# DEVICE: D17. The same with `.u64`.
probe shr-amount-u64-bits                ok  'shr.u64 %d, %d, %br;'
# DEVICE: D17. The same with `.s64`, which converts to a signed integer.
probe shr-amount-s64-bits                ok  'shr.s64 %d, %d, %br;'
probe shr-amount-component               ok  'shr.u32 %r, %r, %v.z;'
# DEVICE: D17. The same with a component of a `.b32` vector register.
probe shr-amount-component-bits          ok  'shr.s64 %d, %d, %vb.y;'
probe shr-amount-component-bits-b32      ok  'shr.s32 %s, %s, %vb.y;'
probe shr-amount-b16                     err 'shr.b16 %bh, %bh, %bh;'
probe shr-amount-u16                     err 'shr.u16 %h, %h, %h;'
probe shr-amount-s16                     err 'shr.s16 %sh, %sh, %sh;'
probe shr-amount-f16                     err 'shr.b16 %bh, %bh, %fh;'
probe shr-amount-u64                     err 'shr.u64 %d, %d, %d;'
probe shr-amount-b64                     err 'shr.s64 %bd, %bd, %bd;'
probe shr-amount-u8                      err 'shr.u32 %r, %r, %b;'
probe shr-amount-f32                     err 'shr.u32 %r, %r, %f;'
probe shr-amount-f16x2                   err 'shr.s32 %s, %s, %hx;'
probe shr-amount-pred                    err 'shr.u32 %r, %r, %p;'
probe shr-amount-not-pred                err 'shr.u32 %r, %r, !%p;'
probe shr-amount-vector                  err 'shr.u32 %r, %r, %w;'
probe shr-amount-special-register        err 'shr.u32 %r, %r, %laneid;'
probe shr-amount-constant                ok  'shr.u32 %r, %r, 2;'
probe shr-amount-width                   ok  'shr.s32 %s, %s, 32;'
probe shr-amount-beyond                  ok  'shr.s32 %s, %s, 33;'
probe shr-amount-max                     ok  'shr.u32 %r, %r, 0xffffffff;'
probe shr-amount-negative                ok  'shr.s32 %s, %s, -1;'
probe shr-amount-wide                    ok  'shr.u32 %r, %r, 0x100000001;'
probe shr-amount-warp-size               ok  'shr.s32 %s, %s, WARP_SZ;'
probe shr-amount-single                  err 'shr.u32 %r, %r, 0f40000000;'
probe shr-amount-double                  err 'shr.s64 %d, %d, 0d4000000000000000;'
probe shr-amount-decimal                 err 'shr.u32 %r, %r, 2.0;'
probe shr-16-amount-constant             ok  'shr.s16 %sh, %sh, 15;'
probe shr-16-amount-width                ok  'shr.u16 %h, %h, 16;'
probe shr-16-amount-big                  ok  'shr.b16 %bh, %bh, 65535;'
probe shr-16-amount-wide                 ok  'shr.s16 %sh, %sh, 0x100000001;'
# DEVICE: D16. The assembler takes the constant amount of a 16-bit shift as 16 bits: this shifts by none (`scripts/probes/shr.py`).
probe shr-b16-amount-65536               ok  'shr.b16 %bh, %bh, 65536;'
# DEVICE: D16. This shifts by one.
probe shr-u16-amount-65537               ok  'shr.u16 %h, %h, 65537;'
# DEVICE: D16. This shifts by none, where the section fills with the sign.
probe shr-s16-amount-sign                ok  'shr.s16 %sh, %sh, 0x80000000;'
# DEVICE: D16. The 16 bits of `-1` give the result of the section, and the constant is refused with the others.
probe shr-s16-amount-negative            ok  'shr.s16 %sh, %sh, -1;'
probe shr-s64-amount-sign                ok  'shr.s64 %d, %d, 0x80000000;'
probe shr-constant-source                ok  'shr.u32 %r, 1, %r;'
probe shr-constants                      ok  'shr.s32 %s, -8, 2;'
probe shr-negative-constant              ok  'shr.s32 %s, -1, 4;'
probe shr-constant-too-big               ok  'shr.s16 %sh, 70000, 1;'
probe shr-single-constant                ok  'shr.b32 %br, 0f3F800000, 1;'
probe shr-double-constant                ok  'shr.b64 %bd, 0d3FF0000000000000, 1;'
probe shr-decimal-constant               ok  'shr.b64 %bd, 1.5, 1;'
probe shr-negative-decimal-constant      ok  'shr.b64 %d, -2.5, 1;'
probe shr-single-constant-u32            err 'shr.u32 %r, 0f3F800000, 1;'
probe shr-single-constant-s32            err 'shr.s32 %s, 0f3F800000, 1;'
probe shr-double-constant-s64            err 'shr.s64 %d, 0d3FF0000000000000, 1;'
probe shr-decimal-constant-u64           err 'shr.u64 %d, 1.5, 1;'
probe shr-decimal-constant-b32           err 'shr.b32 %br, 1.5, 1;'
probe shr-single-constant-b64            err 'shr.b64 %bd, 0f3F800000, 1;'
probe shr-single-constant-b16            err 'shr.b16 %bh, 0f3F800000, 1;'
probe shr-single-constants               err 'shr.b32 %r, 0f3F800000, 0f3F800000;'
probe shr-two-operands                   err 'shr.u32 %r, %r;'
probe shr-four-operands                  err 'shr.u32 %r, %r, %r, %r;'
probe shr-address-operand                err 'shr.u32 %r, [%r], %r;'
probe shr-amount-address                 err 'shr.u32 %r, %r, [%r];'
probe shr-vector-operand                 err 'shr.u32 %r, {%r, %r2}, %r;'
probe shr-variable                       err 'shr.u64 %d, g, %r;'
probe shr-amount-variable                err 'shr.u32 %r, %r, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe shr-variable-offset                ok  'shr.s64 %d, g+4, %r;'
# STRICTER: the same as the amount
probe shr-amount-variable-offset         ok  'shr.s32 %s, %s, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe shr-function                       ok  'shr.u64 %d, inc, %r;'
# STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
probe shr-kernel                         ok  'shr.s64 %d, k, %r;'
# STRICTER: the same with `.s32`
probe shr-kernel-s32                     ok  'shr.s32 %s, k, %r;'
probe shr-amount-function                err 'shr.u32 %r, %r, inc;'
probe shr-amount-kernel                  err 'shr.s32 %s, %s, k;'
probe shr-guard                          ok  '@%p shr.s32 %s, %s, 1;'
probe shr-guard-negated                  ok  '@!%p shr.u64 %d, %d, %r;'
probe shr-guard-amount-component         ok  '@%p shr.s16 %sh, %sh, %v.y;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/shr.py`).
probe shr-guard-component                ok  '@%p shr.s32 %v.y, %s, 1;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe shr-guard-first-component          ok  '@%p shr.u32 %v.x, %r, 1;'

## mul: integer (9.7.1.3); examples in Tests/Instructions/MulInt.lean

probe mulint-hi-u16                        ok  'mul.hi.u16 %h, %h, %h;'
probe mulint-hi-u32                        ok  'mul.hi.u32 %r, %r, %r2;'
probe mulint-hi-u64                        ok  'mul.hi.u64 %d, %d, %d;'
probe mulint-hi-s16                        ok  'mul.hi.s16 %sh, %sh, %sh;'
probe mulint-hi-s32                        ok  'mul.hi.s32 %s, %s, %s;'
probe mulint-hi-s64                        ok  'mul.hi.s64 %bd, %d, %bd;'
probe mulint-lo-u16                        ok  'mul.lo.u16 %h, %h, %h;'
probe mulint-lo-u32                        ok  'mul.lo.u32 %r, %r, %r2;'
probe mulint-lo-u64                        ok  'mul.lo.u64 %d, %d, %d;'
# the example of the section, `mul.lo.s16 fa,fxs,fys;`
probe mulint-lo-s16                        ok  'mul.lo.s16 %sh, %sh, %sh;'
probe mulint-lo-s32                        ok  'mul.lo.s32 %s, %s, %s;'
probe mulint-lo-s64                        ok  'mul.lo.s64 %bd, %d, %bd;'
probe mulint-wide-u16                      ok  'mul.wide.u16 %r, %h, %h;'
probe mulint-wide-u32                      ok  'mul.wide.u32 %d, %r, %r2;'
# the example of the section, `mul.wide.s16 fa,fxs,fys;`
probe mulint-wide-s16                      ok  'mul.wide.s16 %s, %sh, %sh;'
# the example of the section, `mul.wide.s32 z,x,y;`
probe mulint-wide-s32                      ok  'mul.wide.s32 %d, %s, %s;'
# "The .wide suffix is supported only for 16- and 32-bit integer types"
probe mulint-wide-u64                      err 'mul.wide.u64 %d, %d, %d;'
probe mulint-wide-s64                      err 'mul.wide.s64 %bd, %bd, %d;'
probe mulint-wide-u64-pair                 err 'mul.wide.u64 %q, %d, %d;'
probe mulint-no-mode                       err 'mul.u32 %r, %r, %r2;'
probe mulint-no-mode-s16                   err 'mul.s16 %sh, %sh, %sh;'
probe mulint-no-type                       err 'mul.lo %r, %r, %r2;'
probe mulint-no-type-wide                  err 'mul.wide %d, %r, %r2;'
probe mulint-no-modifier                   err 'mul %r, %r, %r2;'
probe mulint-type-first                    err 'mul.u32.lo %r, %r, %r2;'
probe mulint-type-first-wide               err 'mul.s32.wide %d, %s, %s;'
probe mulint-two-modes                     err 'mul.lo.hi.u32 %r, %r, %r2;'
probe mulint-mode-twice                    err 'mul.lo.lo.u32 %r, %r, %r2;'
probe mulint-type-twice                    err 'mul.lo.u32.u32 %r, %r, %r2;'
probe mulint-two-types                     err 'mul.lo.u32.s32 %r, %r, %r2;'
probe mulint-wide-after-type               err 'mul.hi.u32.wide %r, %r, %r2;'
probe mulint-b16                           err 'mul.lo.b16 %bh, %bh, %bh;'
probe mulint-b32                           err 'mul.lo.b32 %br, %br, %br;'
probe mulint-b64                           err 'mul.hi.b64 %bd, %bd, %bd;'
probe mulint-wide-b32                      err 'mul.wide.b32 %bd, %br, %br;'
probe mulint-u8                            err 'mul.lo.u8 %b, %b, %b;'
probe mulint-s8                            err 'mul.lo.s8 %b, %b, %b;'
probe mulint-pred                          err 'mul.lo.pred %p, %p, %p2;'
probe mulint-u128                          err 'mul.lo.u128 %q, %q, %q;'
probe mulint-u16x2                         err 'mul.lo.u16x2 %br, %br, %br;'
probe mulint-s16x2                         err 'mul.lo.s16x2 %br, %br, %br;'
probe mulint-u8x4                          err 'mul.lo.u8x4 %br, %br, %br;'
probe mulint-sat                           err 'mul.lo.sat.s32 %s, %s, %s;'
# `mad` has `.hi.sat.s32`, `mul` does not
probe mulint-hi-sat                        err 'mul.hi.sat.s32 %s, %s, %s;'
probe mulint-cc                            err 'mul.lo.cc.u32 %r, %r, %r2;'
probe mulint-rounded                       err 'mul.lo.rn.u32 %r, %r, %r2;'
probe mulint-ftz                           err 'mul.lo.ftz.u32 %r, %r, %r2;'
probe mulint-not-a-mode                    err 'mul.sync.u32 %r, %r, %r2;'
probe mulint-integer-and-float             err 'mul.lo.u32.f32 %r, %r, %r2;'
probe mulint-float-and-integer             err 'mul.f32.u32 %r, %r, %r2;'
probe mulint-lo-mixed                      err 'mul.lo.f32.f16 %f, %fh, %fh;'
probe mulint-bits-registers                ok  'mul.lo.u32 %br, %br, %r;'
probe mulint-signed-unsigned               ok  'mul.hi.s32 %r, %r, %s;'
probe mulint-unsigned-signed-16            ok  'mul.hi.u16 %sh, %bh, %h;'
probe mulint-wide-bits-destination         ok  'mul.wide.u32 %bd, %r, %r;'
probe mulint-wide-u16-bits-destination     ok  'mul.wide.u16 %br, %h, %bh;'
probe mulint-wide-unsigned-destination     ok  'mul.wide.s16 %r, %sh, %h;'
probe mulint-wide-narrow-destination       err 'mul.wide.u32 %r, %r, %r2;'
probe mulint-wide-u16-64                   err 'mul.wide.u16 %d, %h, %h;'
probe mulint-wide-u16-16                   err 'mul.wide.u16 %h, %h, %h;'
probe mulint-wide-wide-source              err 'mul.wide.u32 %d, %d, %r;'
probe mulint-wide-wide-second-source       err 'mul.wide.u32 %d, %r, %d;'
probe mulint-wide-b128                     err 'mul.wide.u32 %q, %r, %r;'
probe mulint-hi-wide-destination           err 'mul.hi.u32 %d, %r, %r;'
probe mulint-narrow-source                 err 'mul.lo.u32 %r, %h, %r;'
probe mulint-byte-register                 err 'mul.lo.u16 %h, %b, %h;'
probe mulint-b128-register                 err 'mul.lo.u64 %q, %d, %d;'
probe mulint-predicate-source              err 'mul.lo.u32 %r, %p, %r;'
probe mulint-float-register                err 'mul.lo.u32 %r, %f, %r;'
probe mulint-float-destination             err 'mul.lo.u32 %f, %r, %r;'
probe mulint-double-register               err 'mul.lo.u64 %d, %fd, %d;'
probe mulint-half-register                 err 'mul.lo.u16 %h, %fh, %h;'
probe mulint-half-destination              err 'mul.lo.u16 %fh, %h, %h;'
probe mulint-wide-double-destination       err 'mul.wide.u32 %fd, %r, %r;'
probe mulint-wide-single-destination       err 'mul.wide.u16 %f, %h, %h;'
# STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
probe mulint-half-pair-register            ok  'mul.lo.u32 %r, %hx, %r;'
# STRICTER
probe mulint-half-pair-destination         ok  'mul.hi.s32 %hx, %s, %s;'
# STRICTER
probe mulint-wide-half-pair-destination    ok  'mul.wide.u16 %hx, %h, %h;'
probe mulint-constants                     ok  'mul.lo.u32 %r, 3, 5;'
probe mulint-constant-first                ok  'mul.hi.s64 %d, -7, %d;'
# the low 32 bits: `0xffffffff`
probe mulint-negative-constant             ok  'mul.wide.u32 %d, %r, -1;'
# a constant is cut to the type
probe mulint-constant-too-big              ok  'mul.lo.u16 %h, %h, 70000;'
probe mulint-wide-constant-too-big         ok  'mul.wide.u32 %d, %r, 0x100000001;'
probe mulint-wide-signed-constant          ok  'mul.wide.s16 %s, %sh, 65535;'
probe mulint-warp-size                     ok  'mul.lo.u32 %r, WARP_SZ, %r;'
probe mulint-float-constant                err 'mul.lo.u32 %r, %r, 1.5;'
probe mulint-single-constant               err 'mul.lo.u32 %r, %r, 0f3F800000;'
probe mulint-double-constant               err 'mul.lo.u64 %d, 0d3FF0000000000000, %d;'
probe mulint-component-source              ok  'mul.lo.u32 %r, %v.x, %v.y;'
probe mulint-component-destination         ok  'mul.hi.u32 %v.w, %r, %r2;'
probe mulint-wide-component-destination    ok  'mul.wide.u32 %vd.x, %v.y, %r;'
probe mulint-wide-16-component             ok  'mul.wide.u16 %v.y, %vh.x, 7;'
probe mulint-wide-component-source-narrow  err 'mul.wide.u32 %d, %vd.x, %r;'
probe mulint-bucket                        err 'mul.lo.u32 _, %r, %r;'
probe mulint-wide-bucket                   err 'mul.wide.u32 _, %r, %r;'
probe mulint-special-register              err 'mul.lo.u32 %r, %r, %laneid;'
probe mulint-not-predicate                 err 'mul.lo.u32 %r, !%p, %r;'
probe mulint-two-operands                  err 'mul.lo.u32 %r, %r;'
probe mulint-four-operands                 err 'mul.lo.u32 %r, %r, %r, %r;'
probe mulint-address-operand               err 'mul.lo.u32 %r, [%r], %r;'
probe mulint-vector-operand                err 'mul.lo.u32 %r, {%r, %r2}, %r;'
probe mulint-vector-register               err 'mul.lo.u32 %w, %w, %w;'
probe mulint-variable                      err 'mul.lo.u64 %d, %d, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe mulint-variable-offset               ok  'mul.lo.u64 %d, %d, g+4;'
# STRICTER
probe mulint-variable-offset-32            ok  'mul.lo.u32 %r, g+4, %r;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe mulint-function                      ok  'mul.lo.u64 %d, inc, %d;'
# STRICTER
probe mulint-kernel                        ok  'mul.lo.u32 %r, %r, k;'
probe mulint-guard                         ok  '@%p mul.lo.u32 %r, %r, 3;'
probe mulint-guard-negated                 ok  '@!%p mul.wide.s32 %d, %s, %s;'
probe mulint-guard-component-source        ok  '@%p mul.hi.u32 %r, %v.x, %r;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/mul.py`).
probe mulint-guard-component               ok  '@%p mul.lo.u32 %v.y, %r, %r2;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe mulint-guard-first-component         ok  '@%p mul.hi.u32 %v.x, %r, %r2;'
# DEVICE: D1
probe mulint-guard-wide-component          ok  '@!%p mul.wide.u32 %vd.y, %r, %r2;'
# the operands are checked before the guard
probe mulint-guard-not-ptx                 err '@%p mul.lo.u32 %v.y, %f, %r;'
# PART: mixed-precision `mul` (9.7.5.4), an instruction no file defines yet; from PTX 9.4, which this ptxas does not know
probe mulint-mixed-precision               err 'mul.bf16x2.bf16x2.f16x2 %br, %br, %br;'

## mad: integer (9.7.1.4); examples in Tests/Instructions/MadInt.lean

probe madint-hi-u16                          ok  'mad.hi.u16 %h, %h, %h, %h;'
probe madint-hi-u32                          ok  'mad.hi.u32 %r, %r, %r2, %r;'
probe madint-hi-u64                          ok  'mad.hi.u64 %d, %d, %d, %d;'
probe madint-hi-s16                          ok  'mad.hi.s16 %sh, %sh, %sh, %sh;'
probe madint-hi-s32                          ok  'mad.hi.s32 %s, %s, %s, %s;'
probe madint-hi-s64                          ok  'mad.hi.s64 %bd, %d, %bd, %d;'
probe madint-lo-u16                          ok  'mad.lo.u16 %h, %h, %h, %h;'
probe madint-lo-u32                          ok  'mad.lo.u32 %r, %r, %r2, %r;'
probe madint-lo-u64                          ok  'mad.lo.u64 %d, %d, %d, %d;'
probe madint-lo-s16                          ok  'mad.lo.s16 %sh, %sh, %sh, %sh;'
probe madint-lo-s32                          ok  'mad.lo.s32 %s, %s, %s, %s;'
probe madint-lo-s64                          ok  'mad.lo.s64 %bd, %d, %bd, %d;'
probe madint-wide-u16                        ok  'mad.wide.u16 %r, %h, %h, %r;'
probe madint-wide-u32                        ok  'mad.wide.u32 %d, %r, %r2, %d;'
probe madint-wide-s16                        ok  'mad.wide.s16 %s, %sh, %sh, %s;'
probe madint-wide-s32                        ok  'mad.wide.s32 %bd, %s, %s, %bd;'
probe madint-hi-sat-s32                      ok  'mad.hi.sat.s32 %s, %s, %s, %s;'
# the example of the section, `mad.lo.s32 r,p,q,r;`
probe madint-example                         ok  'mad.lo.s32 %s, %r, %r2, %s;'
# the example of the section, `@p mad.lo.s32 d,a,b,c;`
probe madint-example-guard                   ok  '@%p mad.lo.s32 %s, %s, %s, %s;'
# "The .wide suffix is supported only for 16-bit and 32-bit integer types"
probe madint-wide-u64                        err 'mad.wide.u64 %q, %d, %d, %q;'
probe madint-wide-s64                        err 'mad.wide.s64 %q, %d, %d, %q;'
probe madint-wide-u64-narrow                 err 'mad.wide.u64 %d, %d, %d, %d;'
# `.sat` "applies only to .s32 type in .hi mode"
probe madint-hi-sat-u32                      err 'mad.hi.sat.u32 %r, %r, %r, %r;'
probe madint-hi-sat-s64                      err 'mad.hi.sat.s64 %d, %d, %d, %d;'
probe madint-hi-sat-s16                      err 'mad.hi.sat.s16 %sh, %sh, %sh, %sh;'
probe madint-hi-sat-u16                      err 'mad.hi.sat.u16 %h, %h, %h, %h;'
probe madint-lo-sat                          err 'mad.lo.sat.s32 %s, %s, %s, %s;'
probe madint-wide-sat                        err 'mad.wide.sat.s32 %d, %s, %s, %d;'
probe madint-sat-first                       err 'mad.sat.hi.s32 %s, %s, %s, %s;'
probe madint-sat-no-mode                     err 'mad.sat.s32 %s, %s, %s, %s;'
# STRICTER: the syntax has `.sat` between the mode and the type
probe madint-sat-last                        ok  'mad.hi.s32.sat %s, %s, %s, %s;'
# STRICTER: the syntax has `.sat` once
probe madint-sat-twice                       ok  'mad.hi.sat.sat.s32 %s, %s, %s, %s;'
# STRICTER
probe madint-sat-twice-last                  ok  'mad.hi.sat.s32.sat %s, %s, %s, %s;'
probe madint-no-mode                         err 'mad.u32 %r, %r, %r2, %r;'
probe madint-no-mode-s16                     err 'mad.s16 %sh, %sh, %sh, %sh;'
probe madint-no-type                         err 'mad.lo %r, %r, %r2, %r;'
probe madint-no-type-hi-sat                  err 'mad.hi.sat %s, %s, %s, %s;'
probe madint-no-modifier                     err 'mad %r, %r, %r2, %r;'
probe madint-type-first                      err 'mad.u32.lo %r, %r, %r2, %r;'
probe madint-type-first-wide                 err 'mad.s32.wide %d, %s, %s, %d;'
probe madint-two-modes                       err 'mad.lo.hi.u32 %r, %r, %r2, %r;'
probe madint-mode-twice                      err 'mad.lo.lo.u32 %r, %r, %r2, %r;'
probe madint-type-twice                      err 'mad.lo.u32.u32 %r, %r, %r2, %r;'
probe madint-two-types                       err 'mad.lo.u32.s32 %r, %r, %r2, %r;'
probe madint-b16                             err 'mad.lo.b16 %bh, %bh, %bh, %bh;'
probe madint-b32                             err 'mad.lo.b32 %br, %br, %br, %br;'
probe madint-b64                             err 'mad.hi.b64 %bd, %bd, %bd, %bd;'
probe madint-u8                              err 'mad.lo.u8 %b, %b, %b, %b;'
probe madint-s8                              err 'mad.lo.s8 %b, %b, %b, %b;'
probe madint-pred                            err 'mad.lo.pred %p, %p, %p2, %p;'
probe madint-u16x2                           err 'mad.lo.u16x2 %br, %br, %br, %br;'
probe madint-s16x2                           err 'mad.lo.s16x2 %br, %br, %br, %br;'
probe madint-rounded                         err 'mad.lo.rn.u32 %r, %r, %r2, %r;'
probe madint-ftz                             err 'mad.lo.ftz.u32 %r, %r, %r2, %r;'
probe madint-not-a-mode                      err 'mad.sync.u32 %r, %r, %r2, %r;'
# a mode makes the `mad` integer `mad`
probe madint-hi-f32                          err 'mad.hi.f32 %f, %f, %f, %f;'
probe madint-lo-f64                          err 'mad.lo.f64 %fd, %fd, %fd, %fd;'
probe madint-integer-and-float               err 'mad.lo.u32.f32 %r, %r, %r2, %r;'
probe madint-float-and-integer               err 'mad.f32.u32 %r, %r, %r2, %r;'
# floating-point `mad` (9.7.3.7, `Tests/Instructions/MadFloat.lean`)
probe madint-float                           ok  'mad.rn.f32 %f, %f, %f, %f;'
# floating-point `mad` (9.7.3.7)
probe madint-float-sat                       ok  'mad.rn.sat.f32 %f, %f, %f, %f;'
# PART: `mad.cc` (9.7.2.5), an instruction no file defines yet
probe madint-cc                              ok  'mad.lo.cc.u32 %r, %r, %r2, %r;'
# PART: `mad.cc` (9.7.2.5)
probe madint-hi-cc                           ok  'mad.hi.cc.s64 %d, %d, %d, %d;'
# PART: a `mad` with `.cc` is left to `mad.cc` (9.7.2.5), which no file defines yet; ptxas refuses this one ("Modifier '.cc' cannot be combined with modifier '.sat'"), which is for that unit to say
probe madint-cc-sat                          err 'mad.hi.sat.cc.s32 %s, %s, %s, %s;'
# PART: left to `mad.cc` (9.7.2.5); ptxas refuses it ("Modifier '.cc' applies only to mad.lo integer types")
probe madint-cc-u16                          err 'mad.lo.cc.u16 %h, %h, %h, %h;'
probe madint-bits-registers                  ok  'mad.lo.u32 %br, %br, %r, %br;'
probe madint-signed-unsigned                 ok  'mad.hi.s32 %r, %r, %s, %br;'
probe madint-unsigned-signed-16              ok  'mad.hi.u16 %sh, %bh, %h, %sh;'
probe madint-wide-bits                       ok  'mad.wide.u32 %bd, %r, %br, %bd;'
probe madint-wide-u16-bits                   ok  'mad.wide.u16 %br, %h, %bh, %br;'
probe madint-wide-unsigned-addend            ok  'mad.wide.s16 %r, %sh, %h, %s;'
probe madint-sat-unsigned-registers          ok  'mad.hi.sat.s32 %r, %r, %br, %r;'
probe madint-wide-narrow-addend              err 'mad.wide.u32 %d, %r, %r, %r;'
probe madint-wide-u16-narrow-addend          err 'mad.wide.u16 %r, %h, %h, %h;'
probe madint-wide-u16-64-addend              err 'mad.wide.u16 %r, %h, %h, %d;'
probe madint-wide-narrow-destination         err 'mad.wide.u32 %r, %r, %r, %d;'
probe madint-wide-u16-64                     err 'mad.wide.u16 %d, %h, %h, %d;'
probe madint-wide-wide-source                err 'mad.wide.u32 %d, %d, %r, %d;'
probe madint-wide-wide-second-source         err 'mad.wide.u32 %d, %r, %d, %d;'
probe madint-wide-b128                       err 'mad.wide.u32 %q, %r, %r, %q;'
probe madint-hi-wide-addend                  err 'mad.hi.u32 %r, %r, %r, %d;'
probe madint-hi-wide-destination             err 'mad.hi.u32 %d, %r, %r, %r;'
probe madint-lo-narrow-addend                err 'mad.lo.u32 %r, %r, %r, %h;'
probe madint-narrow-source                   err 'mad.lo.u32 %r, %h, %r, %r;'
probe madint-byte-addend                     err 'mad.lo.u16 %h, %h, %h, %b;'
probe madint-b128-register                   err 'mad.lo.u64 %q, %d, %d, %d;'
probe madint-predicate-addend                err 'mad.lo.u32 %r, %r, %r, %p;'
probe madint-float-addend                    err 'mad.lo.u32 %r, %r, %r, %f;'
probe madint-float-register                  err 'mad.lo.u32 %r, %f, %r, %r;'
probe madint-float-destination               err 'mad.lo.u32 %f, %r, %r, %r;'
probe madint-double-addend                   err 'mad.lo.u64 %d, %d, %d, %fd;'
probe madint-half-addend                     err 'mad.lo.u16 %h, %h, %h, %fh;'
probe madint-wide-single-addend              err 'mad.wide.u16 %r, %h, %h, %f;'
probe madint-wide-double-addend              err 'mad.wide.u32 %d, %r, %r, %fd;'
probe madint-wide-double-destination         err 'mad.wide.u32 %fd, %r, %r, %d;'
# STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
probe madint-half-pair-register              ok  'mad.lo.u32 %r, %hx, %r, %r;'
# STRICTER
probe madint-half-pair-addend                ok  'mad.lo.u32 %r, %r, %r, %hx;'
# STRICTER
probe madint-half-pair-destination           ok  'mad.hi.s32 %hx, %s, %s, %s;'
# STRICTER
probe madint-wide-half-pair-destination      ok  'mad.wide.u16 %hx, %h, %h, %r;'
# STRICTER
probe madint-wide-half-pair-addend           ok  'mad.wide.u16 %r, %h, %h, %hx;'
probe madint-constants                       ok  'mad.lo.u32 %r, 3, 5, 7;'
probe madint-constant-addend                 ok  'mad.hi.s64 %d, %d, %d, -7;'
probe madint-constant-first                  ok  'mad.lo.s16 %sh, -7, %sh, %sh;'
# `c` is read with the type of the destination: `2^32 + 1`
probe madint-wide-constant-addend            ok  'mad.wide.u32 %d, %r, %r, 0x100000001;'
# cut to 32 bits: 1
probe madint-wide-u16-constant-addend        ok  'mad.wide.u16 %r, %h, %h, 0x100000001;'
# the low 32 bits: `-2^31`
probe madint-sat-constant                    ok  'mad.hi.sat.s32 %s, %s, %s, 2147483648;'
probe madint-negative-constant               ok  'mad.lo.u16 %h, -1, %h, %h;'
probe madint-warp-size                       ok  'mad.lo.u32 %r, %r, %r, WARP_SZ;'
probe madint-float-constant                  err 'mad.lo.u32 %r, %r, %r, 1.5;'
probe madint-single-constant                 err 'mad.lo.u32 %r, %r, %r, 0f3F800000;'
probe madint-double-constant                 err 'mad.wide.u32 %d, %r, %r, 0d3FF0000000000000;'
probe madint-component-sources               ok  'mad.lo.u32 %r, %v.x, %v.y, %v.z;'
probe madint-component-destination           ok  'mad.hi.u32 %v.w, %r, %r2, %r;'
probe madint-wide-component                  ok  'mad.wide.u32 %vd.x, %v.y, %r, %vd.y;'
probe madint-wide-16-component               ok  'mad.wide.u16 %v.y, %vh.x, 7, %vb.x;'
probe madint-wide-component-addend-narrow    err 'mad.wide.u32 %d, %r, %r, %v.x;'
probe madint-wide-component-source-wide      err 'mad.wide.u32 %d, %vd.x, %r, %d;'
probe madint-sat-component-sources           ok  'mad.hi.sat.s32 %s, %v.x, %v.y, %vb.x;'
# DEVICE: D2. With a component as destination the device does not limit the sum (`scripts/probes/mad.py`).
probe madint-sat-component                   ok  'mad.hi.sat.s32 %vb.y, %s, %s, %s;'
# DEVICE: D2. The first component is not limited either.
probe madint-sat-first-component             ok  'mad.hi.sat.s32 %v.x, %s, %s, %s;'
probe madint-bucket                          err 'mad.lo.u32 _, %r, %r, %r;'
probe madint-wide-bucket                     err 'mad.wide.u32 _, %r, %r, %d;'
probe madint-special-register                err 'mad.lo.u32 %r, %r, %r, %laneid;'
probe madint-not-predicate                   err 'mad.lo.u32 %r, %r, %r, !%p;'
probe madint-three-operands                  err 'mad.lo.u32 %r, %r, %r;'
probe madint-five-operands                   err 'mad.lo.u32 %r, %r, %r, %r, %r;'
probe madint-address-operand                 err 'mad.lo.u32 %r, %r, %r, [%r];'
probe madint-vector-operand                  err 'mad.lo.u32 %r, %r, %r, {%r, %r2};'
probe madint-vector-register                 err 'mad.lo.u32 %w, %w, %w, %w;'
probe madint-variable                        err 'mad.lo.u64 %d, %d, %d, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe madint-variable-offset                 ok  'mad.lo.u64 %d, %d, %d, g+4;'
# STRICTER
probe madint-variable-offset-32              ok  'mad.lo.u32 %r, g+4, %r, %r;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe madint-function                        ok  'mad.lo.u64 %d, %d, inc, %d;'
# STRICTER
probe madint-kernel                          ok  'mad.lo.u32 %r, %r, %r, k;'
probe madint-guard                           ok  '@%p mad.lo.u32 %r, %r, %r, 3;'
probe madint-guard-negated                   ok  '@!%p mad.wide.s32 %d, %s, %s, %d;'
probe madint-guard-sat                       ok  '@%p mad.hi.sat.s32 %s, %s, %s, %s;'
probe madint-guard-component-source          ok  '@%p mad.hi.u32 %r, %v.x, %r, %v.y;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/mad.py`).
probe madint-guard-component                 ok  '@%p mad.lo.u32 %v.y, %r, %r2, %r;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe madint-guard-first-component           ok  '@%p mad.hi.u32 %v.x, %r, %r2, %r;'
# DEVICE: D1
probe madint-guard-wide-component            ok  '@!%p mad.wide.u32 %vd.y, %r, %r2, %vd.x;'
# DEVICE: D1 and D2
probe madint-guard-sat-component             ok  '@%p mad.hi.sat.s32 %vb.y, %s, %s, %s;'
# the operands are checked before the guard
probe madint-guard-not-ptx                   err '@%p mad.lo.u32 %v.y, %r, %r, %f;'

## clmad (9.7.1.5): from PTX 9.3, which this ptxas does not know; examples in Tests/Instructions/Clmad.lean
# ptxas of CUDA 13.2 takes .version 9.2 at most and refuses every case ("Not a name of any known
# instruction: 'clmad.lo'"). NEWER on a case: the decoder accepts it and names the feature clmad,
# which the feature table gives PTX 9.3 and sm_80; on the others the decoder says invalid.
# NEWER: a module of the version and the target of the section (probev, with the register
# declared in the statement): this ptxas refuses the version ("Unsupported .version 9.3; current
# version is '9.2'"), the decoder accepts the instruction and the feature table its version and
# target (Tests/Instructions/Clmad.lean, clmadOn and the stepped kernel). A ptxas that knows
# PTX 9.3 makes this case fail, and the unit can then be checked against it.
probev clmad-version-9-3                    err 9.3 sm_80 '.reg .u64 %d; clmad.lo.u64 %d, 1, 1, 0;'
# Modes and types
# NEWER
probe clmad-lo                               err 'clmad.lo.u64 %d, %d, %d, %d;'
# NEWER
probe clmad-hi                               err 'clmad.hi.u64 %d, %d, %d, %d;'
probe clmad-no-mode                          err 'clmad.u64 %d, %d, %d, %d;'
probe clmad-no-type                          err 'clmad.lo %d, %d, %d, %d;'
probe clmad-nothing                          err 'clmad %d, %d, %d, %d;'
probe clmad-type-first                       err 'clmad.u64.lo %d, %d, %d, %d;'
probe clmad-wide                             err 'clmad.wide.u64 %d, %d, %d, %d;'
probe clmad-two-modes                        err 'clmad.hi.lo.u64 %d, %d, %d, %d;'
probe clmad-mode-twice                       err 'clmad.lo.lo.u64 %d, %d, %d, %d;'
probe clmad-type-twice                       err 'clmad.lo.u64.u64 %d, %d, %d, %d;'
probe clmad-b64                              err 'clmad.lo.b64 %bd, %bd, %bd, %bd;'
probe clmad-s64                              err 'clmad.lo.s64 %d, %d, %d, %d;'
probe clmad-u32                              err 'clmad.lo.u32 %r, %r, %r, %r;'
probe clmad-u128                             err 'clmad.lo.b128 %q, %q, %q, %q;'
probe clmad-sat                              err 'clmad.lo.sat.u64 %d, %d, %d, %d;'
probe clmad-cc                               err 'clmad.lo.cc.u64 %d, %d, %d, %d;'
probe clmad-rn                               err 'clmad.rn.u64 %d, %d, %d, %d;'
# Operands
# NEWER
probe clmad-b64-registers                    err 'clmad.lo.u64 %bd, %bd, %d, %bd;'
# NEWER
probe clmad-constants                        err 'clmad.hi.u64 %d, 5, -1, 0xffffffffffffffff;'
# NEWER
probe clmad-components                       err 'clmad.lo.u64 %vd.x, %vd.y, %d, %vd.x;'
probe clmad-u32-source                       err 'clmad.lo.u64 %d, %r, %d, %d;'
probe clmad-u32-addend                       err 'clmad.lo.u64 %d, %d, %d, %r;'
probe clmad-u32-destination                  err 'clmad.hi.u64 %r, %d, %d, %d;'
probe clmad-double-source                    err 'clmad.lo.u64 %d, %d, %fd, %d;'
probe clmad-double-destination               err 'clmad.lo.u64 %fd, %d, %d, %d;'
probe clmad-b128-source                      err 'clmad.lo.u64 %d, %q, %d, %d;'
probe clmad-predicate                        err 'clmad.lo.u64 %d, %d, %d, %p;'
probe clmad-not-predicate                    err 'clmad.lo.u64 %d, %d, %d, !%p;'
probe clmad-double-constant                  err 'clmad.lo.u64 %d, %d, %d, 1.5;'
probe clmad-constant-destination             err 'clmad.lo.u64 1, %d, %d, %d;'
probe clmad-bucket                           err 'clmad.lo.u64 _, %d, %d, %d;'
probe clmad-special-register                 err 'clmad.lo.u64 %d, %d, %d, %laneid;'
probe clmad-address-operand                  err 'clmad.lo.u64 %d, %d, %d, [%d];'
probe clmad-vector-operand                   err 'clmad.lo.u64 %d, %d, %d, {%d, %bd};'
probe clmad-vector-register                  err 'clmad.lo.u64 %d, %vd, %d, %d;'
probe clmad-three-operands                   err 'clmad.lo.u64 %d, %d, %d;'
probe clmad-five-operands                    err 'clmad.lo.u64 %d, %d, %d, %d, %d;'
# Guards
# NEWER
probe clmad-guard                            err '@%p clmad.lo.u64 %d, %d, %d, %d;'
# NEWER
probe clmad-guard-negated                    err '@!%p clmad.hi.u64 %d, %d, %d, %d;'
# NEWER
probe clmad-guard-component-source           err '@%p clmad.hi.u64 %d, %vd.y, %d, %d;'
# NEWER; under a guard a component is not defined (D1)
probe clmad-guard-component                  err '@%p clmad.lo.u64 %vd.y, %d, %d, %d;'
# NEWER; D1, the first component with the others
probe clmad-guard-first-component            err '@!%p clmad.hi.u64 %vd.x, %d, %d, %d;'
# the operands are checked before the guard
probe clmad-guard-not-ptx                    err '@%p clmad.lo.u64 %vd.y, %r, %d, %d;'

## mul24 (9.7.1.6); examples in Tests/Instructions/Mul24.lean
# Modes and types
probe mul24-hi-u32                           ok  'mul24.hi.u32 %r, %r, %r;'
probe mul24-hi-s32                           ok  'mul24.hi.s32 %s, %s, %s;'
probe mul24-lo-u32                           ok  'mul24.lo.u32 %r, %r, %r;'
probe mul24-lo-s32                           ok  'mul24.lo.s32 %s, %s, %s;'
probe mul24-u64                              err 'mul24.lo.u64 %d, %d, %d;'
probe mul24-s64                              err 'mul24.lo.s64 %d, %d, %d;'
probe mul24-b32                              err 'mul24.lo.b32 %br, %br, %br;'
probe mul24-u16                              err 'mul24.lo.u16 %h, %h, %h;'
probe mul24-s16                              err 'mul24.lo.s16 %sh, %sh, %sh;'
probe mul24-u8                               err 'mul24.lo.u8 %b, %b, %b;'
probe mul24-b64                              err 'mul24.lo.b64 %bd, %bd, %bd;'
probe mul24-f32                              err 'mul24.lo.f32 %f, %f, %f;'
probe mul24-pred                             err 'mul24.lo.pred %p, %p, %p2;'
probe mul24-wide                             err 'mul24.wide.u32 %d, %r, %r2;'
probe mul24-wide-32                          err 'mul24.wide.u32 %r, %r, %r2;'
probe mul24-no-mode                          err 'mul24.u32 %r, %r, %r2;'
probe mul24-no-type                          err 'mul24.lo %r, %r, %r2;'
probe mul24-no-modifier                      err 'mul24 %r, %r, %r2;'
probe mul24-type-first                       err 'mul24.u32.lo %r, %r, %r2;'
probe mul24-two-modes                        err 'mul24.lo.hi.u32 %r, %r, %r2;'
probe mul24-type-twice                       err 'mul24.lo.u32.u32 %r, %r, %r2;'
probe mul24-two-types                        err 'mul24.lo.u32.s32 %r, %r, %r2;'
probe mul24-hi-sat                           err 'mul24.hi.sat.s32 %s, %s, %s;'
probe mul24-cc                               err 'mul24.lo.cc.u32 %r, %r, %r2;'
probe mul24-rounded                          err 'mul24.lo.rn.u32 %r, %r, %r2;'
probe mul24-ftz                              err 'mul24.lo.ftz.u32 %r, %r, %r2;'
# Operands
probe mul24-bits-registers                   ok  'mul24.lo.u32 %br, %br, %r;'
probe mul24-signed-unsigned                  ok  'mul24.hi.s32 %r, %br, %s;'
probe mul24-unsigned-signed                  ok  'mul24.hi.u32 %s, %s, %r;'
probe mul24-wide-destination                 err 'mul24.lo.u32 %d, %r, %r2;'
probe mul24-wide-source                      err 'mul24.lo.u32 %r, %d, %r2;'
probe mul24-bits64-source                    err 'mul24.hi.s32 %s, %s, %bd;'
probe mul24-narrow-source                    err 'mul24.lo.u32 %r, %h, %r2;'
probe mul24-narrow-destination               err 'mul24.lo.u32 %h, %r, %r2;'
probe mul24-float-register                   err 'mul24.lo.u32 %r, %f, %r2;'
probe mul24-float-destination                err 'mul24.lo.u32 %f, %r, %r2;'
probe mul24-predicate-source                 err 'mul24.lo.u32 %r, %p, %r2;'
probe mul24-half-pair-register               ok  'mul24.lo.u32 %r, %hx, %r2;'   # STRICTER
probe mul24-constants                        ok  'mul24.lo.u32 %r, 3, 5;'
probe mul24-negative-constant                ok  'mul24.hi.s32 %s, -7, %s;'
probe mul24-constant-beyond-24               ok  'mul24.lo.u32 %r, %r, 16777216;'   # PART: not a 24-bit value of the type
probe mul24-constant-first-beyond-24         ok  'mul24.hi.u32 %r, 16777216, %r;'   # PART: not a 24-bit value of the type
probe mul24-negative-constant-u32            ok  'mul24.lo.u32 %r, %r, -1;'   # PART: not a 24-bit value of the type
probe mul24-constant-s32-bit23               ok  'mul24.lo.s32 %s, %s, 8388608;'   # PART: not a 24-bit value of the type
probe mul24-constant-u32-bit23               ok  'mul24.lo.u32 %r, %r, 8388608;'
probe mul24-constant-s32-min                 ok  'mul24.hi.s32 %s, -8388608, %s;'
probe mul24-constant-beyond-not-ptx          err 'mul24.lo.u32 %r, %f, 16777216;'
probe mul24-constant-beyond-32               ok  'mul24.lo.s32 %s, %s, 4294967301;'
probe mul24-warp-size                        ok  'mul24.lo.u32 %r, WARP_SZ, %r;'
probe mul24-float-constant                   err 'mul24.lo.u32 %r, %r, 1.5;'
probe mul24-single-constant                  err 'mul24.lo.u32 %r, %r, 0f3F800000;'
probe mul24-component-source                 ok  'mul24.lo.u32 %r, %v.x, %v.w;'
probe mul24-component-source-v2              ok  'mul24.hi.s32 %s, %w.y, %vb.x;'
probe mul24-component-destination            ok  'mul24.hi.u32 %v.z, %r, %r2;'
probe mul24-component-destination-wide       err 'mul24.lo.u32 %vd.x, %r, %r2;'
probe mul24-bucket                           err 'mul24.lo.u32 _, %r, %r2;'
probe mul24-special-register                 err 'mul24.lo.u32 %r, %laneid, %r2;'
probe mul24-not-predicate                    err 'mul24.lo.u32 %r, !%p, %r2;'
probe mul24-two-operands                     err 'mul24.lo.u32 %r, %r2;'
probe mul24-four-operands                    err 'mul24.lo.u32 %r, %r, %r, %r;'
probe mul24-vector-register                  err 'mul24.lo.u32 %w, %w, %w;'
probe mul24-address-operand                  err 'mul24.lo.u32 %r, [%r], %r2;'
probe mul24-variable                         err 'mul24.lo.u32 %r, g, %r2;'
probe mul24-variable-offset                  ok  'mul24.lo.u32 %r, g+4, %r2;'   # STRICTER
probe mul24-function                         ok  'mul24.lo.u32 %r, %r, inc;'   # STRICTER
probe mul24-kernel                           ok  'mul24.lo.u32 %r, k, %r2;'   # STRICTER
# Guards, and writes to a component of a vector register
probe mul24-guard                            ok  '@%p mul24.lo.u32 %r, %r, 3;'
probe mul24-guard-negated                    ok  '@!%p mul24.hi.s32 %s, %s, %s;'
probe mul24-guard-component-source           ok  '@%p mul24.hi.u32 %r, %v.y, %r;'
probe mul24-guard-component                  ok  '@%p mul24.lo.u32 %w.y, %r, %r2;'   # DEVICE: D1
probe mul24-guard-first-component            ok  '@!%p mul24.hi.s32 %w.x, %s, %s;'   # DEVICE: D1
probe mul24-guard-not-ptx                    err '@%p mul24.lo.u32 %w.y, %f, %r;'

## mad24 (9.7.1.7); examples in Tests/Instructions/Mad24.lean
# Modes and types
probe mad24-hi-u32                             ok  'mad24.hi.u32 %r, %r, %r, %r;'
probe mad24-hi-s32                             ok  'mad24.hi.s32 %s, %s, %s, %s;'
probe mad24-lo-u32                             ok  'mad24.lo.u32 %r, %r, %r, %r;'
# the example of the section, `mad24.lo.s32 d,a,b,c;`
probe mad24-lo-s32                             ok  'mad24.lo.s32 %s, %s, %s, %s;'
probe mad24-hi-sat-s32                         ok  'mad24.hi.sat.s32 %s, %s, %s, %s;'
# `.sat` "applies only to .s32 type in .hi mode"; ptxas: "Illegal modifier '.sat' for instruction 'mad24.lo'"
probe mad24-lo-sat-s32                         err 'mad24.lo.sat.s32 %s, %s, %s, %s;'
# ptxas: "Modifier '.sat' does not apply to '.u32' type"
probe mad24-hi-sat-u32                         err 'mad24.hi.sat.u32 %r, %r, %r, %r;'
probe mad24-lo-sat-u32                         err 'mad24.lo.sat.u32 %r, %r, %r, %r;'
probe mad24-sat-after-type                     ok  'mad24.hi.s32.sat %s, %s, %s, %s;'   # STRICTER: the syntax has `.sat` between `.hi` and `.s32` only
probe mad24-sat-twice                          ok  'mad24.hi.sat.sat.s32 %s, %s, %s, %s;'   # STRICTER
probe mad24-sat-before-and-after               ok  'mad24.hi.sat.s32.sat %s, %s, %s, %s;'   # STRICTER
# ptxas: "Not a name of any known instruction: 'mad24'"
probe mad24-sat-first                          err 'mad24.sat.hi.s32 %s, %s, %s, %s;'
probe mad24-sat-no-mode                        err 'mad24.sat.s32 %s, %s, %s, %s;'
# `.type = { .u32, .s32 }`; ptxas: "Unexpected instruction types specified for 'mad24.lo'"
probe mad24-u64                                err 'mad24.lo.u64 %d, %d, %d, %d;'
probe mad24-s64                                err 'mad24.lo.s64 %d, %d, %d, %d;'
probe mad24-b32                                err 'mad24.lo.b32 %br, %br, %br, %br;'
probe mad24-u16                                err 'mad24.lo.u16 %h, %h, %h, %h;'
probe mad24-f32                                err 'mad24.lo.f32 %f, %f, %f, %f;'
# `.mode = { .hi, .lo }`; ptxas: "Unknown modifier '.wide'"
probe mad24-wide                               err 'mad24.wide.u32 %d, %r, %r, %d;'
probe mad24-wide-32                            err 'mad24.wide.u32 %r, %r, %r, %r;'
# the mode is required; ptxas: "Not a name of any known instruction: 'mad24'"
probe mad24-no-mode                            err 'mad24.u32 %r, %r, %r, %r;'
probe mad24-no-type                            err 'mad24.lo %r, %r, %r, %r;'
probe mad24-no-modifier                        err 'mad24 %r, %r, %r, %r;'
# the mode comes before the type
probe mad24-type-first                         err 'mad24.u32.lo %r, %r, %r, %r;'
probe mad24-two-modes                          err 'mad24.lo.hi.u32 %r, %r, %r, %r;'
probe mad24-type-twice                         err 'mad24.lo.u32.u32 %r, %r, %r, %r;'
probe mad24-cc                                 err 'mad24.lo.cc.u32 %r, %r, %r, %r;'
probe mad24-rounded                            err 'mad24.lo.rn.u32 %r, %r, %r, %r;'
probe mad24-ftz                                err 'mad24.lo.ftz.u32 %r, %r, %r, %r;'
# Operands
probe mad24-bits-registers                     ok  'mad24.lo.u32 %br, %br, %r, %br;'
probe mad24-signed-unsigned                    ok  'mad24.hi.s32 %r, %br, %s, %r;'
# ptxas: "Arguments mismatch for instruction 'mad24.lo'"
probe mad24-wide-addend                        err 'mad24.lo.u32 %r, %r, %r, %d;'
probe mad24-wide-destination                   err 'mad24.lo.u32 %d, %r, %r, %r;'
probe mad24-wide-source                        err 'mad24.hi.s32 %s, %d, %s, %s;'
probe mad24-narrow-addend                      err 'mad24.lo.u32 %r, %r, %r, %h;'
probe mad24-narrow-source                      err 'mad24.lo.u32 %r, %r, %h, %r;'
probe mad24-float-addend                       err 'mad24.lo.u32 %r, %r, %r, %f;'
probe mad24-float-destination                  err 'mad24.lo.u32 %f, %r, %r, %r;'
probe mad24-float-constant                     err 'mad24.lo.u32 %r, %r, %r, 1.5;'
probe mad24-single-constant                    err 'mad24.lo.u32 %r, %r, %r, 0f3F800000;'
probe mad24-predicate-addend                   err 'mad24.lo.u32 %r, %r, %r, %p;'
probe mad24-not-predicate                      err 'mad24.lo.u32 %r, %r, %r, !%p;'
probe mad24-half-pair-addend                   ok  'mad24.lo.u32 %r, %r, %r, %hx;'   # STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type
probe mad24-half-pair-source                   ok  'mad24.lo.u32 %r, %hx, %r, %r;'   # STRICTER
probe mad24-half-pair-destination              ok  'mad24.lo.u32 %hx, %r, %r, %r;'   # STRICTER
probe mad24-constants                          ok  'mad24.lo.u32 %r, 3, 5, 7;'
probe mad24-negative-constants                 ok  'mad24.hi.s32 %s, -7, %s, -1;'
# `c` is a 32-bit value, a constant cut to its low 32 bits: 5
probe mad24-addend-beyond-32                   ok  'mad24.lo.u32 %r, %r, %r, 4294967301;'
probe mad24-negative-addend-u32                ok  'mad24.lo.u32 %r, %r, %r, -1;'
probe mad24-sat-addend-min                     ok  'mad24.hi.sat.s32 %s, %s, %s, -2147483648;'
probe mad24-sat-addend-2-31                    ok  'mad24.hi.sat.s32 %s, %s, %s, 2147483648;'
probe mad24-constant-beyond-24                 ok  'mad24.hi.u32 %r, 16777216, %r, %r;'   # PART: not a 24-bit value of the type
probe mad24-constant-b-beyond-24               ok  'mad24.lo.u32 %r, %r, 16777216, %r;'   # PART: not a 24-bit value of the type
probe mad24-negative-constant-u32              ok  'mad24.lo.u32 %r, -1, %r, %r;'   # PART: not a 24-bit value of the type
probe mad24-constant-s32-bit23                 ok  'mad24.hi.sat.s32 %s, %s, 8388608, %s;'   # PART: not a 24-bit value of the type
probe mad24-constant-s32-min                   ok  'mad24.hi.sat.s32 %s, -8388608, %s, %s;'
probe mad24-constant-beyond-not-ptx            err 'mad24.lo.u32 %r, 16777216, %r, %f;'
probe mad24-warp-size                          ok  'mad24.lo.u32 %r, %r, WARP_SZ, WARP_SZ;'
probe mad24-component-source                   ok  'mad24.lo.u32 %r, %v.x, %w.y, %v.w;'
probe mad24-component-destination              ok  'mad24.hi.u32 %v.z, %r, %r2, %r;'
probe mad24-component-destination-wide         err 'mad24.lo.u32 %vd.x, %r, %r, %r;'
probe mad24-sat-component                      ok  'mad24.hi.sat.s32 %vb.y, %s, %s, %s;'   # DEVICE: D2
# ptxas: "Result discard mode is not allowed for instruction 'mad24.lo'"
probe mad24-bucket                             err 'mad24.lo.u32 _, %r, %r, %r;'
probe mad24-special-register                   err 'mad24.lo.u32 %r, %r, %r, %laneid;'
probe mad24-three-operands                     err 'mad24.lo.u32 %r, %r, %r;'
probe mad24-five-operands                      err 'mad24.lo.u32 %r, %r, %r, %r, %r;'
probe mad24-vector-register                    err 'mad24.lo.u32 %r, %r, %r, %w;'
probe mad24-address-operand                    err 'mad24.lo.u32 %r, %r, %r, [%r];'
probe mad24-variable                           err 'mad24.lo.u32 %r, %r, %r, g;'
probe mad24-variable-offset                    ok  'mad24.lo.u32 %r, %r, %r, g+4;'   # STRICTER
probe mad24-function                           ok  'mad24.lo.u32 %r, %r, %r, inc;'   # STRICTER
probe mad24-kernel                             ok  'mad24.lo.u32 %r, k, %r, %r;'   # STRICTER
# Guards, and writes to a component of a vector register
probe mad24-guard                              ok  '@%p mad24.lo.u32 %r, %r, %r, 3;'
probe mad24-guard-negated                      ok  '@!%p mad24.hi.s32 %s, %s, %s, %s;'
probe mad24-guard-sat                          ok  '@%p mad24.hi.sat.s32 %s, %s, %s, %s;'
probe mad24-guard-component-source             ok  '@%p mad24.hi.u32 %r, %v.y, %r, %v.x;'
probe mad24-guard-component                    ok  '@%p mad24.lo.u32 %w.y, %r, %r2, %r;'   # DEVICE: D1
probe mad24-guard-first-component              ok  '@!%p mad24.hi.s32 %w.x, %s, %s, %s;'   # DEVICE: D1
probe mad24-guard-sat-component                ok  '@%p mad24.hi.sat.s32 %vb.y, %s, %s, %s;'   # DEVICE: D1 and D2
# the operands are checked before the guard
probe mad24-guard-not-ptx                      err '@%p mad24.lo.u32 %w.y, %r, %r, %f;'

## div: integer (9.7.1.9); examples in Tests/Instructions/DivInt.lean

probe divint-u16                           ok  'div.u16 %h, %h, %h;'
probe divint-u32                           ok  'div.u32 %r, %r, %r2;'
probe divint-u64                           ok  'div.u64 %d, %d, %d;'
probe divint-s16                           ok  'div.s16 %sh, %sh, %sh;'
# the example of the section, `div.s32 b,n,i;`
probe divint-s32                           ok  'div.s32 %s, %s, %s;'
probe divint-s64                           ok  'div.s64 %bd, %d, %bd;'
probe divint-no-type                       err 'div %r, %r, %r2;'
probe divint-type-twice                    err 'div.u32.u32 %r, %r, %r2;'
probe divint-two-types                     err 'div.u32.s32 %r, %r, %r2;'
probe divint-b16                           err 'div.b16 %bh, %bh, %bh;'
probe divint-b32                           err 'div.b32 %br, %br, %br;'
probe divint-b64                           err 'div.b64 %bd, %bd, %bd;'
probe divint-u8                            err 'div.u8 %b, %b, %b;'
probe divint-s8                            err 'div.s8 %b, %b, %b;'
probe divint-pred                          err 'div.pred %p, %p, %p2;'
probe divint-u128                          err 'div.u128 %q, %q, %q;'
probe divint-u16x2                         err 'div.u16x2 %br, %br, %br;'
probe divint-s16x2                         err 'div.s16x2 %br, %br, %br;'
probe divint-u8x4                          err 'div.u8x4 %br, %br, %br;'
probe divint-s8x4                          err 'div.s8x4 %br, %br, %br;'
probe divint-lo                            err 'div.lo.u32 %r, %r, %r2;'
probe divint-hi                            err 'div.hi.s32 %s, %s, %s;'
probe divint-wide                          err 'div.wide.u32 %d, %r, %r2;'
probe divint-sat                           err 'div.sat.s32 %s, %s, %s;'
probe divint-cc                            err 'div.cc.u32 %r, %r, %r2;'
probe divint-rounded                       err 'div.rn.u32 %r, %r, %r2;'
probe divint-rz                            err 'div.rz.s32 %s, %s, %s;'
probe divint-full                          err 'div.full.u32 %r, %r, %r2;'
probe divint-approx                        err 'div.approx.u32 %r, %r, %r2;'
probe divint-ftz                           err 'div.ftz.u32 %r, %r, %r2;'
probe divint-type-first                    err 'div.u32.rn %r, %r, %r2;'
probe divint-integer-and-float             err 'div.u32.f32 %r, %r, %r2;'
probe divint-float-and-integer             err 'div.f32.u32 %r, %r, %r2;'
probe divint-rounded-integer-and-float     err 'div.rn.f32.s32 %f, %f, %f;'
probe divint-bits-registers                ok  'div.u32 %br, %br, %r;'
probe divint-signed-unsigned               ok  'div.s32 %r, %r, %s;'
probe divint-unsigned-signed-16            ok  'div.u16 %sh, %bh, %h;'
probe divint-signed-bits-64                ok  'div.s64 %d, %bd, %d;'
probe divint-wide-destination              err 'div.u32 %d, %r, %r;'
probe divint-wide-source                   err 'div.u64 %d, %r, %d;'
probe divint-narrow-source                 err 'div.u32 %r, %h, %r;'
probe divint-byte-register                 err 'div.u16 %h, %b, %h;'
probe divint-b128-register                 err 'div.u64 %q, %d, %d;'
probe divint-predicate-source              err 'div.u32 %r, %p, %r;'
probe divint-float-register                err 'div.u32 %r, %f, %r;'
probe divint-float-destination             err 'div.u32 %f, %r, %r;'
probe divint-double-register               err 'div.u64 %d, %fd, %d;'
probe divint-half-register                 err 'div.u16 %h, %fh, %h;'
probe divint-half-destination              err 'div.s16 %fh, %sh, %sh;'
# STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
probe divint-half-pair-register            ok  'div.u32 %r, %hx, %r;'
# STRICTER
probe divint-half-pair-destination         ok  'div.s32 %hx, %s, %s;'
probe divint-constants                     ok  'div.u32 %r, 7, 2;'
probe divint-constant-first                ok  'div.s64 %d, -7, %d;'
# the low 32 bits: `0xffffffff`
probe divint-negative-constant             ok  'div.u32 %r, %r, -1;'
# a constant is cut to the type: 70000 is 4464 as a `.u16`
probe divint-constant-too-big              ok  'div.u16 %h, %h, 70000;'
# the low 16 bits of 65536 are zero: a division by zero
probe divint-constant-cut-to-zero          ok  'div.u16 %h, %h, 65536;'
# a constant divisor of zero is assembled, also with a constant dividend
probe divint-constant-zero                 ok  'div.u32 %r, %r, 0;'
probe divint-constants-by-zero             ok  'div.s64 %d, 7, 0;'
# the smallest signed number and -1, as constants
probe divint-constant-overflow             ok  'div.s32 %s, -2147483648, -1;'
probe divint-signed-constant               ok  'div.s16 %sh, 65535, %sh;'
probe divint-warp-size                     ok  'div.u32 %r, %r, WARP_SZ;'
probe divint-float-constant                err 'div.u32 %r, %r, 1.5;'
probe divint-single-constant               err 'div.u32 %r, 0f3F800000, %r;'
probe divint-double-constant               err 'div.u64 %d, 0d3FF0000000000000, %d;'
probe divint-component-source              ok  'div.u32 %r, %v.x, %v.y;'
probe divint-bits-component-source         ok  'div.u32 %r, %vb.x, %v.z;'
probe divint-component-destination         ok  'div.u32 %v.w, %r, %r2;'
probe divint-16-component                  ok  'div.u16 %vh.y, %vh.x, 7;'
# with a 64-bit type ptxas takes no component: its `<builtin>` subroutine does not parse it
probe divint-64-component-destination      err 'div.u64 %vd.x, %d, %d;'
probe divint-64-component-source           err 'div.s64 %d, %d, %vd.y;'
probe divint-64-component-dividend         err 'div.u64 %d, %vd.x, %bd;'
probe divint-64-guard-component            err '@%p div.u64 %vd.y, %d, %d;'
probe divint-64-u64-component-destination  err '.reg .v2 .u64 %vu; div.u64 %vu.y, %d, %d;'
probe divint-64-u64-component-source       err '.reg .v2 .u64 %vu; div.u64 %d, %vu.x, %d;'
probe divint-64-s64-component-source       err '.reg .v2 .s64 %vs; div.s64 %d, %d, %vs.x;'
probe divint-64-s64-guard-component        err '.reg .v2 .s64 %vs; @!%p div.s64 %vs.x, %d, %d;'
probe divint-bucket                        err 'div.u32 _, %r, %r;'
probe divint-special-register              err 'div.u32 %r, %r, %laneid;'
probe divint-not-predicate                 err 'div.u32 %r, !%p, %r;'
probe divint-two-operands                  err 'div.u32 %r, %r;'
probe divint-four-operands                 err 'div.u32 %r, %r, %r, %r;'
probe divint-address-operand               err 'div.u32 %r, [%r], %r;'
probe divint-vector-operand                err 'div.u32 %r, {%r, %r2}, %r;'
probe divint-vector-register               err 'div.u32 %w, %w, %w;'
probe divint-variable                      err 'div.u64 %d, %d, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe divint-variable-offset               ok  'div.u32 %r, %r, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe divint-function                      ok  'div.u32 %r, inc, %r;'
# STRICTER
probe divint-kernel                        ok  'div.u32 %r, %r, k;'
probe divint-guard                         ok  '@%p div.u32 %r, %r, 3;'
probe divint-guard-negated                 ok  '@!%p div.s64 %d, %d, %d;'
probe divint-guard-component-source        ok  '@%p div.u32 %r, %v.x, %r;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/div.py`).
probe divint-guard-component               ok  '@%p div.u32 %v.y, %r, %r2;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe divint-guard-first-component         ok  '@%p div.s32 %v.x, %r, %r2;'
# DEVICE: D1
probe divint-guard-16-component            ok  '@!%p div.u16 %vh.y, %h, %h;'
# the operands are checked before the guard
probe divint-guard-not-ptx                 err '@%p div.u32 %v.y, %f, %r;'
# floating-point `div` (9.7.3.8), which has a file of its own
probe divint-float                         ok  'div.rn.f32 %f, %f, %f;'
probe divint-float-full                    ok  'div.full.f32 %f, %f, %f;'
probe divint-float-approx                  ok  'div.approx.ftz.f32 %f, %f, %f;'
probe divint-double                        ok  'div.rn.f64 %fd, %fd, %fd;'
# floating-point `div` (9.7.3.8): one of `.approx`, `.full` and a rounding modifier is required
probe divint-float-no-rounding             err 'div.f32 %f, %f, %f;'

## sad (9.7.1.8); examples in Tests/Instructions/Sad.lean

probe sad-u16                                ok  'sad.u16 %h, %h, %h, %h;'
probe sad-u32                                ok  'sad.u32 %r, %r, %r2, %r;'
probe sad-u64                                ok  'sad.u64 %d, %d, %d, %d;'
probe sad-s16                                ok  'sad.s16 %sh, %sh, %sh, %sh;'
probe sad-s32                                ok  'sad.s32 %s, %s, %s, %s;'
probe sad-s64                                ok  'sad.s64 %bd, %d, %bd, %d;'
# the example of the section, `sad.s32 d,a,b,c;`
probe sad-example                            ok  'sad.s32 %s, %r, %r2, %br;'
# the example of the section, `sad.u32 d,a,b,d; // running sum`
probe sad-example-running-sum                ok  'sad.u32 %r, %r2, %br, %r;'
probe sad-b16                                err 'sad.b16 %bh, %bh, %bh, %bh;'
probe sad-b32                                err 'sad.b32 %br, %br, %br, %br;'
probe sad-b64                                err 'sad.b64 %bd, %bd, %bd, %bd;'
probe sad-u8                                 err 'sad.u8 %h, %h, %h, %h;'
probe sad-s8                                 err 'sad.s8 %h, %h, %h, %h;'
probe sad-f16                                err 'sad.f16 %fh, %fh, %fh, %fh;'
probe sad-f32                                err 'sad.f32 %f, %f, %f, %f;'
probe sad-f64                                err 'sad.f64 %fd, %fd, %fd, %fd;'
probe sad-pred                               err 'sad.pred %p, %p, %p2, %p;'
probe sad-u16x2                              err 'sad.u16x2 %br, %br, %br, %br;'
probe sad-s16x2                              err 'sad.s16x2 %br, %br, %br, %br;'
probe sad-u8x4                               err 'sad.u8x4 %br, %br, %br, %br;'
probe sad-u128                               err 'sad.u128 %q, %q, %q, %q;'
probe sad-no-type                            err 'sad %r, %r, %r2, %r;'
probe sad-type-twice                         err 'sad.u32.u32 %r, %r, %r2, %r;'
probe sad-two-types                          err 'sad.u32.s32 %r, %r, %r2, %r;'
probe sad-sat                                err 'sad.sat.u32 %r, %r, %r2, %r;'
probe sad-sat-last                           err 'sad.s32.sat %s, %s, %s, %s;'
probe sad-hi                                 err 'sad.hi.u32 %r, %r, %r2, %r;'
probe sad-lo                                 err 'sad.lo.s32 %s, %s, %s, %s;'
probe sad-lo-last                            err 'sad.u32.lo %r, %r, %r2, %r;'
probe sad-wide                               err 'sad.wide.u32 %d, %r, %r2, %d;'
probe sad-cc                                 err 'sad.cc.u32 %r, %r, %r2, %r;'
probe sad-rounded                            err 'sad.rn.u32 %r, %r, %r2, %r;'
probe sad-ftz                                err 'sad.ftz.u32 %r, %r, %r2, %r;'
probe sad-relu                               err 'sad.relu.s32 %s, %s, %s, %s;'
probe sad-vector                             err 'sad.v2.u32 %w, %w, %w, %w;'
probe sad-bits-registers                     ok  'sad.u32 %br, %br, %r, %s;'
probe sad-signed-unsigned-16                 ok  'sad.s16 %h, %bh, %sh, %h;'
probe sad-narrow-source                      err 'sad.u32 %r, %h, %r, %r;'
probe sad-wide-addend                        err 'sad.u32 %r, %r, %r, %d;'
probe sad-wide-destination                   err 'sad.u32 %d, %r, %r, %r;'
probe sad-wide-addend-16                     err 'sad.u16 %h, %h, %h, %r;'
probe sad-byte-addend                        err 'sad.u16 %h, %h, %h, %b;'
probe sad-b128-register                      err 'sad.u64 %q, %d, %d, %d;'
probe sad-predicate-addend                   err 'sad.u32 %r, %r, %r, %p;'
probe sad-float-register                     err 'sad.u32 %r, %f, %r, %r;'
probe sad-float-addend                       err 'sad.u32 %r, %r, %r, %f;'
probe sad-float-destination                  err 'sad.u32 %f, %r, %r, %r;'
probe sad-double-addend                      err 'sad.u64 %d, %d, %d, %fd;'
probe sad-half-addend                        err 'sad.u16 %h, %h, %h, %fh;'
# STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
probe sad-half-pair-register                 ok  'sad.u32 %r, %hx, %r, %r;'
# STRICTER
probe sad-half-pair-addend                   ok  'sad.u32 %r, %r, %r, %hx;'
# STRICTER
probe sad-half-pair-destination              ok  'sad.s32 %hx, %s, %s, %s;'
probe sad-constants                          ok  'sad.u32 %r, 3, 5, 7;'
# the low 16 bits of 70000: 4464
probe sad-constants-16                       ok  'sad.s16 %sh, -7, 70000, -1;'
# the low 32 bits: 1
probe sad-constant-addend                    ok  'sad.u32 %r, %r, %r, 0x100000001;'
probe sad-negative-constant                  ok  'sad.u64 %d, -1, %d, %d;'
probe sad-warp-size                          ok  'sad.u32 %r, %r, %r, WARP_SZ;'
probe sad-float-constant                     err 'sad.u32 %r, %r, %r, 1.5;'
probe sad-single-constant                    err 'sad.u32 %r, %r, %r, 0f3F800000;'
probe sad-double-constant                    err 'sad.u64 %d, %d, %d, 0d3FF0000000000000;'
probe sad-component-sources                  ok  'sad.u32 %r, %v.x, %v.y, %v.z;'
probe sad-component-destination              ok  'sad.u32 %v.w, %r, %r2, %r;'
probe sad-component-64                       ok  'sad.u64 %vd.x, %vd.y, %d, %vd.x;'
probe sad-component-16                       ok  'sad.u16 %vh.y, %vh.x, 7, %h;'
probe sad-component-bits                     ok  'sad.s32 %r, %r, %r, %vb.x;'
probe sad-component-float                    err 'sad.u32 %r, %vb.y, %vf.x, %r;'
probe sad-bucket                             err 'sad.u32 _, %r, %r, %r;'
probe sad-special-register                   err 'sad.u32 %r, %r, %r, %laneid;'
probe sad-not-predicate                      err 'sad.u32 %r, %r, %r, !%p;'
probe sad-three-operands                     err 'sad.u32 %r, %r, %r;'
probe sad-five-operands                      err 'sad.u32 %r, %r, %r, %r, %r;'
probe sad-address-operand                    err 'sad.u32 %r, %r, %r, [%r];'
probe sad-vector-operand                     err 'sad.u32 %r, %r, %r, {%r, %r2};'
probe sad-vector-register                    err 'sad.u32 %w, %w, %w, %w;'
probe sad-variable                           err 'sad.u64 %d, %d, %d, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe sad-variable-offset                    ok  'sad.u64 %d, %d, %d, g+4;'
# STRICTER
probe sad-variable-offset-32                 ok  'sad.u32 %r, g+4, %r, %r;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe sad-function                           ok  'sad.u64 %d, %d, inc, %d;'
# STRICTER
probe sad-kernel                             ok  'sad.u32 %r, %r, %r, k;'
probe sad-guard                              ok  '@%p sad.u32 %r, %r, %r, 3;'
probe sad-guard-negated                      ok  '@!%p sad.s64 %d, %d, %bd, %d;'
probe sad-guard-running-sum                  ok  '@%p sad.u32 %r, %r2, %br, %r;'
probe sad-guard-component-source             ok  '@%p sad.u32 %r, %v.x, %r, %v.y;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/sad.py`).
probe sad-guard-component                    ok  '@%p sad.u32 %v.y, %r, %r2, %r;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe sad-guard-first-component              ok  '@%p sad.s32 %v.x, %r, %r2, %r;'
# DEVICE: D1
probe sad-guard-16-component                 ok  '@!%p sad.u16 %vh.y, %h, %h, %h;'
# DEVICE: D1
probe sad-guard-64-component                 ok  '@%p sad.s64 %vd.x, %d, %d, %d;'
# the operands are checked before the guard
probe sad-guard-not-ptx                      err '@%p sad.u32 %v.y, %f, %r, %r;'

## rem: integer (9.7.1.10); examples in Tests/Instructions/RemInt.lean

probe remint-u16                           ok  'rem.u16 %h, %h, %h;'
probe remint-u32                           ok  'rem.u32 %r, %r, %r2;'
probe remint-u64                           ok  'rem.u64 %d, %d, %d;'
probe remint-s16                           ok  'rem.s16 %sh, %sh, %sh;'
probe remint-s32                           ok  'rem.s32 %s, %s, %s;'
# the example of the section, `rem.s32 x,x,8;`
probe remint-example                       ok  'rem.s32 %s, %s, 8;'
probe remint-s64                           ok  'rem.s64 %bd, %d, %bd;'
probe remint-no-type                       err 'rem %r, %r, %r2;'
probe remint-type-twice                    err 'rem.u32.u32 %r, %r, %r2;'
probe remint-two-types                     err 'rem.u32.s32 %r, %r, %r2;'
probe remint-b16                           err 'rem.b16 %bh, %bh, %bh;'
probe remint-b32                           err 'rem.b32 %br, %br, %br;'
probe remint-b64                           err 'rem.b64 %bd, %bd, %bd;'
probe remint-u8                            err 'rem.u8 %b, %b, %b;'
probe remint-s8                            err 'rem.s8 %b, %b, %b;'
probe remint-pred                          err 'rem.pred %p, %p, %p2;'
probe remint-u128                          err 'rem.u128 %q, %q, %q;'
probe remint-u16x2                         err 'rem.u16x2 %br, %br, %br;'
probe remint-s16x2                         err 'rem.s16x2 %br, %br, %br;'
probe remint-u8x4                          err 'rem.u8x4 %br, %br, %br;'
probe remint-s8x4                          err 'rem.s8x4 %br, %br, %br;'
probe remint-lo                            err 'rem.lo.u32 %r, %r, %r2;'
probe remint-hi                            err 'rem.hi.s32 %s, %s, %s;'
probe remint-wide                          err 'rem.wide.u32 %d, %r, %r2;'
probe remint-sat                           err 'rem.sat.s32 %s, %s, %s;'
probe remint-cc                            err 'rem.cc.u32 %r, %r, %r2;'
probe remint-rounded                       err 'rem.rn.u32 %r, %r, %r2;'
probe remint-rz                            err 'rem.rz.s32 %s, %s, %s;'
probe remint-full                          err 'rem.full.u32 %r, %r, %r2;'
probe remint-approx                        err 'rem.approx.u32 %r, %r, %r2;'
probe remint-ftz                           err 'rem.ftz.u32 %r, %r, %r2;'
probe remint-type-first                    err 'rem.u32.rn %r, %r, %r2;'
probe remint-integer-and-float             err 'rem.u32.f32 %r, %r, %r2;'
probe remint-float-and-integer             err 'rem.f32.u32 %r, %r, %r2;'
probe remint-rounded-integer-and-float     err 'rem.rn.f32.s32 %f, %f, %f;'
probe remint-bits-registers                ok  'rem.u32 %br, %br, %r;'
probe remint-signed-unsigned               ok  'rem.s32 %r, %r, %s;'
probe remint-unsigned-signed-16            ok  'rem.u16 %sh, %bh, %h;'
probe remint-signed-bits-64                ok  'rem.s64 %d, %bd, %d;'
probe remint-wide-destination              err 'rem.u32 %d, %r, %r;'
probe remint-wide-source                   err 'rem.u64 %d, %r, %d;'
probe remint-narrow-source                 err 'rem.u32 %r, %h, %r;'
probe remint-byte-register                 err 'rem.u16 %h, %b, %h;'
probe remint-b128-register                 err 'rem.u64 %q, %d, %d;'
probe remint-predicate-source              err 'rem.u32 %r, %p, %r;'
probe remint-float-register                err 'rem.u32 %r, %f, %r;'
probe remint-float-destination             err 'rem.u32 %f, %r, %r;'
probe remint-double-register               err 'rem.u64 %d, %fd, %d;'
probe remint-half-register                 err 'rem.u16 %h, %fh, %h;'
probe remint-half-destination              err 'rem.s16 %fh, %sh, %sh;'
# STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
probe remint-half-pair-register            ok  'rem.u32 %r, %hx, %r;'
# STRICTER
probe remint-half-pair-destination         ok  'rem.s32 %hx, %s, %s;'
probe remint-constants                     ok  'rem.u32 %r, 7, 2;'
probe remint-constant-first                ok  'rem.s64 %d, -7, %d;'
# the low 32 bits: `0xffffffff`
probe remint-negative-constant             ok  'rem.u32 %r, %r, -1;'
# a constant is cut to the type: 70000 is 4464 as a `.u16`
probe remint-constant-too-big              ok  'rem.u16 %h, %h, 70000;'
# the low 16 bits of 65536 are zero: a remainder by zero
probe remint-constant-cut-to-zero          ok  'rem.u16 %h, %h, 65536;'
# a constant divisor of zero is assembled, also with a constant dividend
probe remint-constant-zero                 ok  'rem.u32 %r, %r, 0;'
probe remint-constants-by-zero             ok  'rem.s64 %d, 7, 0;'
# the smallest signed number and -1, as constants
probe remint-constant-overflow             ok  'rem.s32 %s, -2147483648, -1;'
probe remint-signed-constant               ok  'rem.s16 %sh, 65535, %sh;'
probe remint-warp-size                     ok  'rem.u32 %r, %r, WARP_SZ;'
probe remint-float-constant                err 'rem.u32 %r, %r, 1.5;'
probe remint-single-constant               err 'rem.u32 %r, 0f3F800000, %r;'
probe remint-double-constant               err 'rem.u64 %d, 0d3FF0000000000000, %d;'
probe remint-component-source              ok  'rem.u32 %r, %v.x, %v.y;'
probe remint-bits-component-source         ok  'rem.u32 %r, %vb.x, %v.z;'
probe remint-component-destination         ok  'rem.u32 %v.w, %r, %r2;'
probe remint-16-component                  ok  'rem.u16 %vh.y, %vh.x, 7;'
# with a 64-bit type ptxas takes no component: its `<builtin>` subroutine does not parse it, as for `div`
probe remint-64-component-destination      err 'rem.u64 %vd.x, %d, %d;'
probe remint-64-component-source           err 'rem.s64 %d, %d, %vd.y;'
probe remint-64-component-dividend         err 'rem.u64 %d, %vd.x, %bd;'
probe remint-64-guard-component            err '@%p rem.u64 %vd.y, %d, %d;'
probe remint-64-u64-component-destination  err '.reg .v2 .u64 %vu; rem.u64 %vu.y, %d, %d;'
probe remint-64-u64-component-source       err '.reg .v2 .u64 %vu; rem.u64 %d, %vu.x, %d;'
probe remint-64-s64-component-source       err '.reg .v2 .s64 %vs; rem.s64 %d, %d, %vs.x;'
probe remint-64-s64-guard-component        err '.reg .v2 .s64 %vs; @!%p rem.s64 %vs.x, %d, %d;'
probe remint-bucket                        err 'rem.u32 _, %r, %r;'
probe remint-special-register              err 'rem.u32 %r, %r, %laneid;'
probe remint-not-predicate                 err 'rem.u32 %r, !%p, %r;'
probe remint-two-operands                  err 'rem.u32 %r, %r;'
probe remint-four-operands                 err 'rem.u32 %r, %r, %r, %r;'
probe remint-address-operand               err 'rem.u32 %r, [%r], %r;'
probe remint-vector-operand                err 'rem.u32 %r, {%r, %r2}, %r;'
probe remint-vector-register               err 'rem.u32 %w, %w, %w;'
probe remint-variable                      err 'rem.u64 %d, %d, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe remint-variable-offset               ok  'rem.u32 %r, %r, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe remint-function                      ok  'rem.u32 %r, inc, %r;'
# STRICTER
probe remint-kernel                        ok  'rem.u32 %r, %r, k;'
probe remint-guard                         ok  '@%p rem.u32 %r, %r, 3;'
probe remint-guard-negated                 ok  '@!%p rem.s64 %d, %d, %d;'
probe remint-guard-component-source        ok  '@%p rem.u32 %r, %v.x, %r;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/rem.py`).
probe remint-guard-component               ok  '@%p rem.u32 %v.y, %r, %r2;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe remint-guard-first-component         ok  '@%p rem.s32 %v.x, %r, %r2;'
# DEVICE: D1
probe remint-guard-16-component            ok  '@!%p rem.u16 %vh.y, %h, %h;'
# the operands are checked before the guard
probe remint-guard-not-ptx                 err '@%p rem.u32 %v.y, %f, %r;'
# `rem` has no floating-point form in chapter 9.7: a floating-point type is no type of it
probe remint-float                         err 'rem.f32 %f, %f, %f;'
probe remint-float-rounded                 err 'rem.rn.f32 %f, %f, %f;'
probe remint-double                        err 'rem.f64 %fd, %fd, %fd;'
probe remint-half                          err 'rem.f16 %fh, %fh, %fh;'
probe remint-float-approx                  err 'rem.approx.f32 %f, %f, %f;'
probe remint-integer-registers-float-type  err 'rem.f32 %r, %r, %r2;'

## mad, floating point (9.7.3.7): rounding, modifiers and types; examples in Tests/Instructions/MadFloat.lean
probe madf-rn-f32                          ok  'mad.rn.f32 %f, %f, %f, %f;'
probe madf-rn-f64                          ok  'mad.rn.f64 %fd, %fd, %fd, %fd;'
probe madf-rz-f32                          ok  'mad.rz.f32 %f, %f, %f, %f;'
probe madf-rz-f64                          ok  'mad.rz.f64 %fd, %fd, %fd, %fd;'
probe madf-rm-f32                          ok  'mad.rm.f32 %f, %f, %f, %f;'
probe madf-rm-f64                          ok  'mad.rm.f64 %fd, %fd, %fd, %fd;'
probe madf-rp-f32                          ok  'mad.rp.f32 %f, %f, %f, %f;'
probe madf-rp-f64                          ok  'mad.rp.f64 %fd, %fd, %fd, %fd;'
probe madf-ftz                             ok  'mad.rn.ftz.f32 %f, %f, %f, %f;'
probe madf-sat                             ok  'mad.rz.sat.f32 %f, %f, %f, %f;'
probe madf-ftz-sat                         ok  'mad.rm.ftz.sat.f32 %f, %f, %f, %f;'
# the form of `.target sm_1x`: for sm_20 and higher a rounding modifier is required from PTX 2.0 (`units/9.7.3.7.marks`, SPEC)
probe madf-no-rounding                     err 'mad.f32 %f, %f, %f, %f;'
probe madf-ftz-no-rounding                 err 'mad.ftz.f32 %f, %f, %f, %f;'
probe madf-sat-no-rounding                 err 'mad.sat.f32 %f, %f, %f, %f;'
probe madf-ftz-sat-no-rounding             err 'mad.ftz.sat.f32 %f, %f, %f, %f;'
# a rounding modifier is required for `mad.f64` from PTX 1.4
probe madf-f64-no-rounding                 err 'mad.f64 %fd, %fd, %fd, %fd;'
probe madf-two-roundings                   err 'mad.rn.rz.f32 %f, %f, %f, %f;'
probe madf-rn-twice                        err 'mad.rn.rn.f32 %f, %f, %f, %f;'
probe madf-rna                             err 'mad.rna.f32 %f, %f, %f, %f;'
probe madf-approx                          err 'mad.approx.f32 %f, %f, %f, %f;'
probe madf-ftz-twice                       err 'mad.rn.ftz.ftz.f32 %f, %f, %f, %f;'
# STRICTER: the syntax has `.sat` once
probe madf-sat-twice                       ok  'mad.rn.sat.sat.f32 %f, %f, %f, %f;'
# STRICTER
probe madf-sat-twice-after-type            ok  'mad.rn.sat.f32.sat %f, %f, %f, %f;'
# the syntax has `.sat` with `.f32` only
probe madf-f64-sat                         err 'mad.rn.sat.f64 %fd, %fd, %fd, %fd;'
probe madf-f64-ftz                         err 'mad.rn.ftz.f64 %fd, %fd, %fd, %fd;'
probe madf-f64-ftz-after-type              err 'mad.rn.f64.ftz %fd, %fd, %fd, %fd;'
# no half-precision `mad` (9.7.4)
probe madf-f16                             err 'mad.rn.f16 %fh, %fh, %fh, %fh;'
probe madf-f16x2                           err 'mad.rn.f16x2 %hx, %hx, %hx, %hx;'
probe madf-bf16                            err 'mad.rn.bf16 %bh, %bh, %bh, %bh;'
# `fma` has `.f32x2`, `mad` does not
probe madf-f32x2                           err 'mad.rn.f32x2 %bd, %bd, %bd, %bd;'
probe madf-two-types                       err 'mad.rn.f32.f64 %f, %f, %f, %f;'
probe madf-mixed                           err 'mad.rn.f32.f16 %f, %fh, %fh, %f;'
probe madf-relu                            err 'mad.rn.relu.f32 %f, %f, %f, %f;'
probe madf-satfinite                       err 'mad.rn.satfinite.f32 %f, %f, %f, %f;'
probe madf-oob                             err 'mad.rn.oob.f32 %f, %f, %f, %f;'
# `.cc` goes with the integer types of `mad.cc` (9.7.2.5)
probe madf-cc                              err 'mad.rn.cc.f32 %f, %f, %f, %f;'
probe madf-pred-modifier                   err 'mad.rn.pred.f32 %f, %f, %f, %f;'

## mad, floating point (9.7.3.7): operands
# a `.b32` register goes with `.f32`
probe madf-bits-registers                  ok  'mad.rn.f32 %br, %br, %f, %br;'
probe madf-b64-registers                   ok  'mad.rz.f64 %bd, %bd, %fd, %bd;'
probe madf-u32-source                      err 'mad.rn.f32 %f, %r, %f, %f;'
probe madf-u32-destination                 err 'mad.rn.f32 %r, %f, %f, %f;'
probe madf-f64-source-in-f32               err 'mad.rn.f32 %f, %f, %fd, %f;'
probe madf-constants                       ok  'mad.rn.f32 %f, %f, 2.5, 0f3f800000;'
probe madf-all-constants                   ok  'mad.rp.f32 %f, 1.5, 2.5, 3.5;'
probe madf-integer-constant                err 'mad.rn.f32 %f, %f, 2, %f;'
probe madf-double-constant                 ok  'mad.rn.f32 %f, %f, 0d4004000000000000, %f;'
probe madf-f64-decimal-constant            ok  'mad.rm.f64 %fd, 1.5, %fd, 0d3ff0000000000000;'
# STRICTER: ptxas zero-extends the 32 bits
probe madf-single-constant-f64             ok  'mad.rn.f64 %fd, %fd, 0f40200000, %fd;'
probe madf-special-register                err 'mad.rn.f32 %f, %clock, %f, %f;'
# ptxas is narrower than the text: no bit bucket as destination
probe madf-bucket                          err 'mad.rn.f32 _, %f, %f, %f;'
probe madf-variable                        err 'mad.rn.f32 %f, %f, g, %f;'
probe madf-predicate                       err 'mad.rn.f32 %f, %f, %f, %p;'
probe madf-three-operands                  err 'mad.rn.f32 %f, %f, %f;'
probe madf-five-operands                   err 'mad.rn.f32 %f, %f, %f, %f, %f;'
probe madf-guarded                         ok  '@%p mad.rn.f32 %f, %f, %f, %f;'
probe madf-f64-guarded                     ok  '@!%p mad.rp.f64 %fd, %fd, %fd, %fd;'
probe madf-component-source                ok  'mad.rn.f32 %f, %vb.x, %vb.y, %f;'
probe madf-component-destination           ok  'mad.rn.f32 %vb.x, %f, %f, %f;'
probe madf-component-destination-second    ok  'mad.rz.ftz.f32 %vb.y, %f, %f, %f;'
probe madf-v4-component-destination        ok  'mad.rp.f32 %vf.w, %vf.z, %f, %vf.x;'
probe madf-f64-component-destination       ok  'mad.rm.f64 %vd.y, %fd, %fd, %fd;'
# a component with a directed rounding mode, which `ptxas` takes for `mad` (it does not for `div` and `sqrt.f64`)
probe madf-rz-component-source             ok  'mad.rz.f32 %f, %vf.x, %vf.y, %vf.z;'
probe madf-rm-f64-component-source         ok  'mad.rm.f64 %fd, %vd.x, %fd, %vd.y;'
probe madf-rp-f64-component-destination    ok  'mad.rp.f64 %vd.x, %vd.y, %fd, %fd;'
# DEVICE: under a guard that does not hold the device writes the first component into the second (D1)
probe madf-component-destination-guard     ok  '@%p mad.rn.f32 %vb.y, %f, %f, %f;'
# DEVICE: refused with the others (D1)
probe madf-component-destination-guard-first ok  '@!%p mad.rn.f32 %vb.x, %f, %f, %f;'
# DEVICE: (D1)
probe madf-f64-component-guard             ok  '@%p mad.rz.f64 %vd.y, %fd, %fd, %fd;'
# DEVICE: `.sat` does not clamp a result written to a component (D2)
probe madf-sat-component                   ok  'mad.rn.sat.f32 %vb.y, %f, %f, %f;'
# DEVICE: (D2)
probe madf-sat-component-ftz               ok  'mad.rm.ftz.sat.f32 %vb.x, %f, %f, %f;'
probe madf-sat-component-source            ok  'mad.rn.sat.f32 %f, %vb.x, %vb.y, %f;'
# the example of the section, `@p mad.f32 d,a,b,c;`, which is of `.target sm_1x`: on sm_120 a rounding modifier is required
probe madf-example                         err '@%p mad.f32 %f, %f, %f, %f;'

## mad, floating point (9.7.3.7): the order of the modifiers, and operands ptxas takes beyond the spec
# STRICTER: .sat after the type
probe madf-sat-after-type                  ok  'mad.rn.f32.sat %f, %f, %f, %f;'
# STRICTER: the rounding modifier after the type
probe madf-rounding-after-type             ok  'mad.f32.rn %f, %f, %f, %f;'
# STRICTER
probe madf-f64-rounding-after-type         ok  'mad.f64.rz %fd, %fd, %fd, %fd;'
# STRICTER: the rounding modifier after .ftz
probe madf-ftz-before-rounding             ok  'mad.ftz.rn.f32 %f, %f, %f, %f;'
# STRICTER: the rounding modifier after .sat
probe madf-sat-before-rounding             ok  'mad.sat.rz.f32 %f, %f, %f, %f;'
# STRICTER: .ftz after .sat
probe madf-sat-before-ftz                  ok  'mad.rn.sat.ftz.f32 %f, %f, %f, %f;'
# STRICTER: the order of the syntax reversed
probe madf-reversed                        ok  'mad.f32.sat.ftz.rm %f, %f, %f, %f;'
# STRICTER: the name of a device function or of the kernel as a source (6.4.4: a function name is an operand of call and mov)
probe madf-function                        ok  'mad.rn.f32 %f, %f, inc, %f;'
# STRICTER
probe madf-kernel                          ok  'mad.rz.f32 %f, k, %f, %f;'
# STRICTER
probe madf-f64-function                    ok  'mad.rm.f64 %fd, %fd, %fd, inc;'

## mad, floating point (9.7.3.7): other targets and versions. ptxas assembles a module of .target sm_10 to sm_13 for sm_120
# PART: the form of `sm_1x`, whose result the text does not fix (MadFloat.lean)
probev madf-sm10-no-rounding              ok  7.0 sm_10 'mad.f32 %f, %f, %f, %f;'
# PART
probev madf-sm13-ftz-sat-no-rounding      ok  9.2 sm_13 'mad.ftz.sat.f32 %f, %f, %f, %f;'
# PART: the example of the section
probev madf-sm10-example                  ok  9.2 sm_10 '@%p mad.f32 %f, %f, %f, %f;'
# TARGET: the rounding modifiers of `mad.f32` require sm_20 (a feature)
probev madf-sm13-rounded                  err 9.2 sm_13 'mad.rn.f32 %f, %f, %f, %f;'
probev madf-sm20-no-rounding              err 7.0 sm_20 'mad.f32 %f, %f, %f, %f;'
probev madf-sm20-rounded                  ok  7.0 sm_20 'mad.rz.ftz.sat.f32 %f, %f, %f, %f;'
probev madf-sm13-f64                      ok  9.2 sm_13 'mad.rn.f64 %fd, %fd, %fd, %fd;'
# STRICTER: ptxas takes `.f64` on sm_10 in a module without the option `map_f64_to_f32`, and assembles a double-precision DFMA; the section says "mad.f64 requires sm_13 or higher" (the feature of the type)
probev madf-sm10-f64                      ok  9.2 sm_10 'mad.rn.f64 %fd, %fd, %fd, %fd;'
probev madf-sm13-f64-no-rounding          err 9.2 sm_13 'mad.f64 %fd, %fd, %fd, %fd;'
# outside the range of the project (PTX 7.0 to 9.5), from the text; before PTX 1.4 `mad.f64` without a rounding modifier "will map to mad.rn.f64"
probev madf-v13-f64-no-rounding           ok  1.3 sm_13 'mad.f64 %fd, %fd, %fd, %fd;'
# outside the range of the project (PTX 7.0 to 9.5), from the text
probev madf-v14-f64-no-rounding           err 1.4 sm_13 'mad.f64 %fd, %fd, %fd, %fd;'
# PART: outside the range of the project (PTX 7.0 to 9.5), from the text
probev madf-v13-sat-no-rounding           ok  1.3 sm_13 'mad.sat.f32 %f, %f, %f, %f;'
# outside the range of the project (PTX 7.0 to 9.5), from the text; ptxas asks PTX 1.4 for `.ftz` ("Feature '.ftz' requires PTX ISA .version 1.4 or later"), which the section does not say; the model follows ptxas
probev madf-v13-ftz-no-rounding           err 1.3 sm_13 'mad.ftz.f32 %f, %f, %f, %f;'
# STRICTER: outside the range of the project (PTX 7.0 to 9.5), from the text; the Errata: "for PTX ISA version 3.0 and earlier, ptxas does not enforce this requirement"
probev madf-v30-sm20-no-rounding          ok  3.0 sm_20 'mad.f32 %f, %f, %f, %f;'
# outside the range of the project (PTX 7.0 to 9.5), from the text
probev madf-v32-sm20-no-rounding          err 3.2 sm_20 'mad.f32 %f, %f, %f, %f;'

## div, floating point (9.7.3.8); examples in Tests/Instructions/DivFloat.lean; more under div, integer
probe divf-approx                        ok  'div.approx.f32 %f, %f, %f;'
probe divf-approx-ftz                    ok  'div.approx.ftz.f32 %f, %f, %f;'
probe divf-full                          ok  'div.full.f32 %f, %f, %f;'
probe divf-full-ftz                      ok  'div.full.ftz.f32 %f, %f, %f;'
probe divf-rn                            ok  'div.rn.f32 %f, %f, %f;'
probe divf-rz                            ok  'div.rz.f32 %f, %f, %f;'
probe divf-rm                            ok  'div.rm.f32 %f, %f, %f;'
probe divf-rp                            ok  'div.rp.f32 %f, %f, %f;'
probe divf-rn-ftz                        ok  'div.rn.ftz.f32 %f, %f, %f;'
probe divf-rz-ftz                        ok  'div.rz.ftz.f32 %f, %f, %f;'
probe divf-rm-ftz                        ok  'div.rm.ftz.f32 %f, %f, %f;'
probe divf-rp-ftz                        ok  'div.rp.ftz.f32 %f, %f, %f;'
probe divf-f64-rn                        ok  'div.rn.f64 %fd, %fd, %fd;'
probe divf-f64-rz                        ok  'div.rz.f64 %fd, %fd, %fd;'
probe divf-f64-rm                        ok  'div.rm.f64 %fd, %fd, %fd;'
probe divf-f64-rp                        ok  'div.rp.f64 %fd, %fd, %fd;'
probe divf-f64-ftz                       err 'div.rn.ftz.f64 %fd, %fd, %fd;'
probe divf-f64-approx                    err 'div.approx.f64 %fd, %fd, %fd;'
probe divf-f64-approx-ftz                err 'div.approx.ftz.f64 %fd, %fd, %fd;'
probe divf-f64-full                      err 'div.full.f64 %fd, %fd, %fd;'
# one of `.approx`, `.full` and a rounding modifier is required (PTX 1.4 and later)
probe divf-no-mode                       err 'div.f32 %f, %f, %f;'
probe divf-no-mode-ftz                   err 'div.ftz.f32 %f, %f, %f;'
probe divf-no-mode-f64                   err 'div.f64 %fd, %fd, %fd;'
probe divf-approx-rounded                err 'div.approx.rn.f32 %f, %f, %f;'
probe divf-approx-rounded-ftz            err 'div.approx.rn.ftz.f32 %f, %f, %f;'
probe divf-full-rounded                  err 'div.full.rz.f32 %f, %f, %f;'
probe divf-approx-full                   err 'div.approx.full.f32 %f, %f, %f;'
probe divf-full-approx                   err 'div.full.approx.f32 %f, %f, %f;'
# STRICTER: the syntax of the spec has `.approx` once
probe divf-approx-twice                  ok  'div.approx.approx.f32 %f, %f, %f;'
# STRICTER: the same, with `.ftz` between
probe divf-approx-ftz-approx             ok  'div.approx.ftz.approx.f32 %f, %f, %f;'
probe divf-full-twice                    err 'div.full.full.f32 %f, %f, %f;'
probe divf-ftz-twice                     err 'div.rn.ftz.ftz.f32 %f, %f, %f;'
probe divf-full-ftz-twice                err 'div.full.ftz.ftz.f32 %f, %f, %f;'
probe divf-rounding-twice                err 'div.rn.rn.f32 %f, %f, %f;'
probe divf-two-roundings                 err 'div.rn.rz.f32 %f, %f, %f;'
probe divf-sat                           err 'div.rn.sat.f32 %f, %f, %f;'
probe divf-approx-sat                    err 'div.approx.sat.f32 %f, %f, %f;'
probe divf-cc                            err 'div.rn.cc.f32 %f, %f, %f;'
probe divf-satfinite                     err 'div.rn.satfinite.f32 %f, %f, %f;'
probe divf-pred-modifier                 err 'div.rn.pred.f32 %f, %f, %f;'
probe divf-f16                           err 'div.rn.f16 %fh, %fh, %fh;'
probe divf-f16x2                         err 'div.rn.f16x2 %hx, %hx, %hx;'
probe divf-bf16                          err 'div.rn.bf16 %bh, %bh, %bh;'
probe divf-f32x2                         err 'div.rn.f32x2 %bd, %bd, %bd;'
probe divf-approx-f16                    err 'div.approx.f16 %fh, %fh, %fh;'
probe divf-type-twice                    err 'div.rn.f32.f32 %f, %f, %f;'
probe divf-approx-type-twice             err 'div.approx.f32.f32 %f, %f, %f;'
probe divf-two-types                     err 'div.rn.f32.f64 %f, %f, %f;'
# STRICTER: `.ftz` before `.approx`; the syntax has `div.approx{.ftz}.f32`
probe divf-order-ftz-approx              ok  'div.ftz.approx.f32 %f, %f, %f;'
# STRICTER: `.approx` after the type
probe divf-order-type-approx             ok  'div.f32.approx %f, %f, %f;'
# STRICTER: `.ftz` after the type
probe divf-order-approx-type-ftz         ok  'div.approx.f32.ftz %f, %f, %f;'
# STRICTER: the same with `.approx` last
probe divf-order-ftz-type-approx         ok  'div.ftz.f32.approx %f, %f, %f;'
probe divf-order-ftz-full                err 'div.ftz.full.f32 %f, %f, %f;'
probe divf-order-type-full               err 'div.f32.full %f, %f, %f;'
# STRICTER: `.ftz` after the type, with `.full`
probe divf-order-full-type-ftz           ok  'div.full.f32.ftz %f, %f, %f;'
probe divf-reversed                      err 'div.f32.ftz.full %f, %f, %f;'
# STRICTER: `.ftz` before the rounding modifier; the syntax has `div.rnd{.ftz}.f32`
probe divf-order-ftz-rounding            ok  'div.ftz.rn.f32 %f, %f, %f;'
# STRICTER: the rounding modifier after the type
probe divf-order-type-rounding           ok  'div.f32.rn %f, %f, %f;'
# STRICTER: `.ftz` after the type
probe divf-order-type-ftz                ok  'div.rn.f32.ftz %f, %f, %f;'
# STRICTER: the rounding modifier after the type, with `.f64`
probe divf-order-f64                     ok  'div.f64.rz %fd, %fd, %fd;'
probe divf-order-ftz-twice-after-type    err 'div.rz.ftz.f32.ftz %f, %f, %f;'
probe divf-bits-registers                ok  'div.rn.f32 %br, %br, %br;'
probe divf-bits-and-float                ok  'div.approx.f32 %f, %br, %f;'
probe divf-f64-bits-registers            ok  'div.rn.f64 %bd, %bd, %fd;'
probe divf-integer-register              err 'div.rn.f32 %r, %r, %r;'
probe divf-integer-source                err 'div.full.f32 %f, %f, %r;'
probe divf-unsigned-64                   err 'div.rn.f64 %fd, %d, %fd;'
probe divf-double-register               err 'div.rn.f32 %f, %fd, %f;'
probe divf-single-register-f64           err 'div.rn.f64 %fd, %f, %fd;'
probe divf-half-register                 err 'div.approx.f32 %f, %fh, %f;'
probe divf-constant                      ok  'div.rn.f32 %f, %f, 0f40490fd0;'
probe divf-decimal-constant              ok  'div.approx.ftz.f32 %f, %f, 3.14159;'
probe divf-double-constant               ok  'div.full.f32 %f, 0d3ff8000000000000, %f;'
probe divf-full-constants                ok  'div.full.ftz.f32 %f, 3.14159, 0d400921f9f01b866e;'
probe divf-integer-constant              err 'div.rn.f32 %f, %f, 3;'
probe divf-constants                     ok  'div.rn.f32 %f, 1.5, 2.5;'
probe divf-rz-constant                   ok  'div.rz.f32 %f, 0f3f800000, %f;'
probe divf-f64-constant                  ok  'div.rn.f64 %fd, %fd, 0d4008000000000000;'
probe divf-f64-decimal                   ok  'div.rz.f64 %fd, 1.0, %fd;'
# STRICTER: a single-precision constant where a double is expected
probe divf-single-constant-f64           ok  'div.rn.f64 %fd, %fd, 0f40400000;'
# STRICTER: the same, as both sources
probe divf-single-constants-f64          ok  'div.rn.f64 %fd, 0f40400000, 0f40400000;'
probe divf-component-source              ok  'div.rn.f32 %f, %vb.x, %vb.y;'
probe divf-v4-component-source           ok  'div.approx.f32 %f, %vf.z, %vf.w;'
probe divf-full-component-source         ok  'div.full.ftz.f32 %f, %f, %vb.x;'
probe divf-component-destination         ok  'div.full.f32 %vb.x, %f, %f;'
probe divf-component-destination-second  ok  'div.rn.f32 %vb.y, %f, %f;'
probe divf-v4-component-destination      ok  'div.approx.ftz.f32 %vf.w, %f, %f;'
probe divf-rn-ftz-components             ok  'div.rn.ftz.f32 %vf.z, %vf.w, %f;'
probe divf-f64-component-destination     ok  'div.rn.f64 %vd.y, %fd, %fd;'
probe divf-f64-component-sources         ok  'div.rn.f64 %vd.x, %vd.y, %fd;'
probe divf-f64-bits-component-source     ok  'div.rn.f64 %bd, %fd, %vd.y;'
# `ptxas` takes no component of a vector register as an operand of `div` with `.rz`, `.rm`
# or `.rp`, for either type, with `.ftz` and without ("Parsing error near '.x'")
probe divf-rz-component-destination      err 'div.rz.f32 %vb.x, %f, %f;'
probe divf-rm-component-source           err 'div.rm.f32 %f, %vb.y, %f;'
probe divf-rp-component-source           err 'div.rp.ftz.f32 %f, %f, %vb.x;'
probe divf-rz-ftz-v4-component           err 'div.rz.ftz.f32 %vf.z, %vf.w, %f;'
probe divf-f64-rz-component-destination  err 'div.rz.f64 %vd.x, %fd, %fd;'
probe divf-f64-rm-component-source       err 'div.rm.f64 %fd, %vd.x, %fd;'
probe divf-f64-rp-component-source       err 'div.rp.f64 %fd, %fd, %vd.y;'
# the same under a guard, holding or negated
probe divf-guard-rz-component-destination  err '@%p div.rz.f32 %vb.x, %f, %f;'
probe divf-guard-rm-f64-component-source   err '@!%p div.rm.f64 %fd, %vd.y, %fd;'
probe divf-guard-rp-ftz-v4-component       err '@%p div.rp.ftz.f32 %vf.w, %f, %f;'
probe divf-guard-rz-f64-component-destination err '@!%p div.rz.f64 %vd.y, %fd, %fd;'
probe divf-guard                         ok  '@%p div.rn.f32 %f, %f, %f;'
probe divf-guard-negated                 ok  '@!%p div.approx.f32 %f, %f, %f;'
probe divf-guard-rz                      ok  '@%p div.rz.f64 %fd, %fd, %fd;'
probe divf-guard-component-source        ok  '@%p div.full.f32 %f, %vb.y, %f;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/div-float.py`).
probe divf-guard-component               ok  '@%p div.rn.f32 %vb.y, %f, %f;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe divf-guard-first-component         ok  '@%p div.full.f32 %vb.x, %f, %f;'
# DEVICE: D1, as above
probe divf-guard-approx-component        ok  '@!%p div.approx.f32 %vf.z, %f, %f;'
# DEVICE: D1, as above
probe divf-guard-f64-component           ok  '@%p div.rn.f64 %vd.y, %fd, %fd;'
probe divf-vector                        err 'div.rn.f32 %f, %vb, %f;'
probe divf-vector-destination            err 'div.rn.f32 %vb, %f, %f;'
probe divf-bucket                        err 'div.rn.f32 _, %f, %f;'
probe divf-special-register              err 'div.rn.f32 %f, %f, %laneid;'
probe divf-predicate                     err 'div.rn.f32 %f, %f, %p;'
probe divf-negated-predicate             err 'div.rn.f32 %f, %f, !%p;'
probe divf-two-operands                  err 'div.rn.f32 %f, %f;'
probe divf-four-operands                 err 'div.rn.f32 %f, %f, %f, %f;'
probe divf-address-operand               err 'div.rn.f32 %f, [g], %f;'
probe divf-variable                      err 'div.rn.f32 %f, g, %f;'
probe divf-variable-offset               err 'div.approx.f32 %f, g+4, %f;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe divf-function                      ok  'div.rn.f32 %f, %f, inc;'
# STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
probe divf-kernel                        ok  'div.full.f32 %f, k, %f;'
# STRICTER: the same with `.f64`
probe divf-f64-function                  ok  'div.rn.f64 %fd, %fd, inc;'
# the examples of the section
probe divf-examples                      ok  'div.approx.ftz.f32 %f, %f, 3.14159; div.full.ftz.f32 %f, %f, %f; div.rn.f64 %fd, %fd, %fd;'

## abs: integer (9.7.1.11); examples in Tests/Instructions/AbsInt.lean

probe absint-s16                             ok  'abs.s16 %sh, %sh;'
# the example of the section, `abs.s32 r0,a;`
probe absint-s32                             ok  'abs.s32 %s, %s;'
probe absint-s64                             ok  'abs.s64 %d, %bd;'
# "only for signed integers"; `ptxas`: "Instruction 'abs' applies only to signed numeric types"
probe absint-u16                             err 'abs.u16 %h, %h;'
probe absint-u32                             err 'abs.u32 %r, %r;'
probe absint-u64                             err 'abs.u64 %d, %d;'
probe absint-b16                             err 'abs.b16 %bh, %bh;'
probe absint-b32                             err 'abs.b32 %br, %br;'
probe absint-b64                             err 'abs.b64 %bd, %bd;'
probe absint-s8                              err 'abs.s8 %b, %b;'
probe absint-s128                            err 'abs.s128 %q, %q;'
probe absint-pred                            err 'abs.pred %p, %p2;'
probe absint-s16x2                           err 'abs.s16x2 %br, %br;'
probe absint-s8x4                            err 'abs.s8x4 %br, %br;'
probe absint-no-type                         err 'abs %s, %s;'
probe absint-type-twice                      err 'abs.s32.s32 %s, %s;'
probe absint-two-types                       err 'abs.s32.s16 %s, %s;'
probe absint-sat                             err 'abs.sat.s32 %s, %s;'
probe absint-ftz                             err 'abs.ftz.s32 %s, %s;'
probe absint-rounded                         err 'abs.rn.s32 %s, %s;'
probe absint-cc                              err 'abs.cc.s32 %s, %s;'
probe absint-relu                            err 'abs.relu.s32 %s, %s;'
probe absint-vector-modifier                 err 'abs.v2.s32 %w, %w;'
probe absint-not-a-type                      err 'abs.sync %s, %s;'
# STRICTER: the syntax of 9.7.1.11 has one modifier, the type
probe absint-pred-modifier                   ok  'abs.pred.s32 %s, %s;'
# STRICTER
probe absint-pred-after                      ok  'abs.s32.pred %s, %s;'
probe absint-unsigned-registers              ok  'abs.s32 %r, %r2;'
probe absint-bits-registers                  ok  'abs.s32 %br, %br;'
probe absint-mixed-registers                 ok  'abs.s32 %r, %br;'
probe absint-s16-registers                   ok  'abs.s16 %h, %bh;'
probe absint-s64-registers                   ok  'abs.s64 %bd, %d;'
probe absint-component-source                ok  'abs.s32 %s, %v.x;'
probe absint-component-destination           ok  'abs.s32 %v.y, %s;'
probe absint-component-bits                  ok  'abs.s32 %vb.x, %vb.y;'
probe absint-component-64                    ok  'abs.s64 %vd.y, %d;'
probe absint-component-16                    ok  'abs.s16 %vh.x, %sh;'
# `ptxas`: "Arguments mismatch for instruction 'abs'"
probe absint-float-registers                 err 'abs.s32 %f, %f;'
probe absint-float-source                    err 'abs.s32 %s, %f;'
probe absint-half-register                   err 'abs.s16 %fh, %sh;'
probe absint-double-register                 err 'abs.s64 %fd, %d;'
probe absint-float-component                 err 'abs.s32 %r, %vf.x;'
# STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type
probe absint-half-pair-destination           ok  'abs.s32 %hx, %s;'
# STRICTER
probe absint-half-pair-source                ok  'abs.s32 %s, %hx;'
probe absint-wider-source                    err 'abs.s32 %s, %d;'
probe absint-wider-destination               err 'abs.s32 %d, %s;'
probe absint-narrower-type                   err 'abs.s16 %sh, %s;'
probe absint-narrower-source                 err 'abs.s32 %s, %sh;'
probe absint-byte-source                     err 'abs.s16 %sh, %b;'
probe absint-predicate-source                err 'abs.s32 %s, %p;'
probe absint-predicate-destination           err 'abs.s32 %p, %s;'
probe absint-pred-not                        err 'abs.s32 %s, !%p;'
# `ptxas`: "Vector operand is not allowed for instruction 'abs'"
probe absint-vector-register                 err 'abs.s32 %w, %w;'
probe absint-vector-source                   err 'abs.s32 %r, %w;'
# special registers are "accessed through mov or cvt instructions" (chapter 10)
probe absint-special-register                err 'abs.s32 %r, %laneid;'
# `ptxas`: "Result discard mode is not allowed for instruction 'abs'"
probe absint-bucket                          err 'abs.s32 _, %s;'
probe absint-constant-destination            err 'abs.s32 0, %s;'
probe absint-constant                        ok  'abs.s32 %s, 5;'
probe absint-negative-constant               ok  'abs.s32 %s, -5;'
probe absint-smallest-constant               ok  'abs.s32 %s, -2147483648;'
probe absint-sign-constant                   ok  'abs.s32 %s, 0x80000000;'
probe absint-smallest-constant-64            ok  'abs.s64 %d, -9223372036854775808;'
# a constant is cut to the type
probe absint-constant-too-big                ok  'abs.s16 %sh, 70000;'
probe absint-wide-constant                   ok  'abs.s32 %s, 0x1ffffffff;'
probe absint-warp-size                       ok  'abs.s32 %s, WARP_SZ;'
probe absint-single-constant                 err 'abs.s32 %s, 0f3F800000;'
probe absint-double-constant                 err 'abs.s64 %d, 0d3FF0000000000000;'
probe absint-decimal-constant                err 'abs.s64 %d, 1.5;'
probe absint-one-operand                     err 'abs.s32 %s;'
probe absint-three-operands                  err 'abs.s32 %s, %s, %s;'
probe absint-address-operand                 err 'abs.s32 %r, [%r];'
probe absint-vector-operand                  err 'abs.s32 %r, {%r, %r2};'
probe absint-variable                        err 'abs.s64 %d, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe absint-variable-offset                 ok  'abs.s64 %d, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe absint-function                        ok  'abs.s64 %d, inc;'
# STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
probe absint-kernel                          ok  'abs.s64 %d, k;'
# STRICTER
probe absint-kernel-s32                      ok  'abs.s32 %r, k;'
probe absint-guard                           ok  '@%p abs.s32 %s, %s;'
probe absint-guard-negated                   ok  '@!%p abs.s16 %sh, %h;'
probe absint-guard-component-source          ok  '@%p abs.s32 %r, %v.w;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/abs.py`).
probe absint-guard-component                 ok  '@%p abs.s32 %v.y, %s;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe absint-guard-first-component           ok  '@%p abs.s32 %v.x, %s;'
# DEVICE: D1
probe absint-guard-64-component              ok  '@!%p abs.s64 %vd.y, %d;'
# DEVICE: D1
probe absint-guard-16-component              ok  '@%p abs.s16 %vh.y, %sh;'
# the type and the operands are checked before the guard
probe absint-guard-not-ptx                   err '@%p abs.u32 %v.y, %r;'
probe absint-guard-float-not-ptx             err '@%p abs.s32 %v.y, %f;'
# the other instructions with the opcode: floating point (9.7.3.9, `Instructions/AbsFloat.lean`), half precision (9.7.4.6)
probe absint-f32                             ok  'abs.f32 %f, %f;'
probe absint-ftz-f32                         ok  'abs.ftz.f32 %f, %f;'
probe absint-f64                             ok  'abs.f64 %fd, %fd;'
# half precision (9.7.4.6, `Instructions/AbsHalf.lean`)
probe absint-f16                             ok  'abs.f16 %fh, %fh;'
probe absint-f16x2                           ok  'abs.f16x2 %hx, %hx;'
probe absint-bf16                            ok  'abs.bf16 %bh, %bh;'
probe absint-bf16x2                          ok  'abs.bf16x2 %br, %br;'
probe absint-sat-f32                         err 'abs.sat.f32 %f, %f;'
probe absint-relu-f32                        err 'abs.relu.f32 %f, %f;'
# an integer type beside a floating-point one: this file's, and not PTX
probe absint-int-and-float                   err 'abs.s32.f32 %s, %s;'
probe absint-float-and-int                   err 'abs.f32.s32 %f, %f;'

## abs: floating point (9.7.3.9); examples in Tests/Instructions/AbsFloat.lean

probe absf-f32                               ok  'abs.f32 %f, %f;'
# the example of the section, `abs.ftz.f32 x,f0;`
probe absf-ftz-f32                           ok  'abs.ftz.f32 %f, %f;'
probe absf-f64                               ok  'abs.f64 %fd, %fd;'
probe absf-ftz-f64                           err 'abs.ftz.f64 %fd, %fd;'
probe absf-ftz-twice                         err 'abs.ftz.ftz.f32 %f, %f;'
# STRICTER: the syntax of 9.7.3.9 has `.ftz` before the type
probe absf-type-first                        ok  'abs.f32.ftz %f, %f;'
probe absf-type-twice                        err 'abs.f32.f32 %f, %f;'
probe absf-two-types                         err 'abs.f32.f64 %f, %f;'
# `ptxas`: "Illegal modifier", "Illegal rounding modifier", "Unexpected instruction types"
probe absf-sat                               err 'abs.sat.f32 %f, %f;'
probe absf-relu                              err 'abs.relu.f32 %f, %f;'
probe absf-rounded                           err 'abs.rn.f32 %f, %f;'
probe absf-rounded-f64                       err 'abs.rn.f64 %fd, %fd;'
probe absf-approx                            err 'abs.approx.f32 %f, %f;'
probe absf-cc                                err 'abs.cc.f32 %f, %f;'
probe absf-nan-modifier                      err 'abs.NaN.f32 %f, %f;'
probe absf-satfinite                         err 'abs.satfinite.f32 %f, %f;'
probe absf-vector-modifier                   err 'abs.v2.f32 %f, %f;'
probe absf-not-a-type                        err 'abs.sync.f32 %f, %f;'
# STRICTER: the syntax of 9.7.3.9 has no modifier but `.ftz` and the type
probe absf-pred-modifier                     ok  'abs.pred.f32 %f, %f;'
# STRICTER
probe absf-pred-after                        ok  'abs.f32.pred %f, %f;'
probe absf-f32x2                             err 'abs.f32x2 %bd, %bd;'
# a half-precision type beside `.f32`: this file's, and not PTX
probe absf-f16-f32                           err 'abs.f16.f32 %f, %f;'
# half precision (9.7.4.6, `Instructions/AbsHalf.lean`)
probe absf-ftz-f16                           ok  'abs.ftz.f16 %fh, %fh;'
probe absf-bits-registers                    ok  'abs.f32 %br, %br;'
probe absf-bits-source                       ok  'abs.ftz.f32 %f, %br;'
probe absf-bits-destination                  ok  'abs.f32 %br, %f;'
probe absf-f64-bits                          ok  'abs.f64 %bd, %bd;'
probe absf-integer-destination               err 'abs.f32 %r, %f;'
probe absf-integer-source                    err 'abs.f32 %f, %r;'
probe absf-signed-source                     err 'abs.f32 %f, %s;'
probe absf-double-source                     err 'abs.f32 %f, %fd;'
probe absf-double-destination                err 'abs.f32 %fd, %f;'
probe absf-f64-single-source                 err 'abs.f64 %fd, %f;'
probe absf-f64-integer-source                err 'abs.f64 %fd, %d;'
probe absf-half-register                     err 'abs.f32 %f, %hx;'
probe absf-constant                          ok  'abs.f32 %f, 0fBF800000;'
probe absf-decimal-constant                  ok  'abs.f32 %f, -2.5;'
probe absf-double-constant                   ok  'abs.ftz.f32 %f, 0dBFF0000000000000;'
probe absf-integer-constant                  err 'abs.f32 %f, 2;'
probe absf-constant-f64                      ok  'abs.f64 %fd, 0dBFF0000000000000;'
probe absf-decimal-constant-f64              ok  'abs.f64 %fd, -2.5;'
# STRICTER: a single-precision constant keeps its 32 bits (4.5.2); the device reads them extended with zeros (`scripts/probes/abs-float.py`)
probe absf-single-constant-f64               ok  'abs.f64 %fd, 0fBF800000;'
probe absf-integer-constant-f64              err 'abs.f64 %fd, -2;'
probe absf-component-source                  ok  'abs.f32 %f, %vf.z;'
probe absf-component-destination             ok  'abs.f32 %vf.y, %f;'
probe absf-bits-component                    ok  'abs.ftz.f32 %vb.y, %vb.x;'
probe absf-f64-component-destination         ok  'abs.f64 %vd.y, %fd;'
probe absf-f64-component-source              ok  'abs.f64 %fd, %vd.x;'
# `ptxas`: "Vector operand is not allowed"
probe absf-vector-register                   err 'abs.f32 %vf, %vf;'
probe absf-vector-source                     err 'abs.f32 %f, %vf;'
# `ptxas`: "Result discard mode is not allowed for instruction 'abs'"
probe absf-bucket                            err 'abs.f32 _, %f;'
probe absf-constant-destination              err 'abs.f32 0f00000000, %f;'
# special registers are "accessed through mov or cvt instructions" (chapter 10)
probe absf-special-register                  err 'abs.f32 %f, %laneid;'
probe absf-one-operand                       err 'abs.f32 %f;'
probe absf-three-operands                    err 'abs.f32 %f, %f, %f;'
probe absf-address-operand                   err 'abs.f32 %f, [%r];'
probe absf-vector-operand                    err 'abs.f32 %f, {%f, %f};'
probe absf-variable                          err 'abs.f64 %fd, g;'
probe absf-variable-offset                   err 'abs.f64 %fd, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe absf-function                          ok  'abs.f32 %f, inc;'
# STRICTER
probe absf-kernel                            ok  'abs.f64 %fd, k;'
probe absf-pred-not                          err 'abs.f32 %f, !%p;'
probe absf-guard                             ok  '@%p abs.f32 %f, %f;'
probe absf-guard-negated                     ok  '@!%p abs.f64 %fd, %bd;'
probe absf-guard-component-source            ok  '@%p abs.ftz.f32 %f, %vf.w;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/abs-float.py`).
probe absf-guard-component                   ok  '@%p abs.f32 %vf.y, %f;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
probe absf-guard-first-component             ok  '@%p abs.ftz.f32 %vf.x, %f;'
# DEVICE: D1
probe absf-guard-f64-component               ok  '@!%p abs.f64 %vd.y, %fd;'
# the modifiers and the operands are checked before the guard
probe absf-guard-not-ptx                     err '@%p abs.ftz.f64 %vd.y, %fd;'

## abs: half precision (9.7.4.6); examples in Tests/Instructions/AbsHalf.lean

probeh absh-f16                             ok  'abs.f16 %fh, %fh;'
# the examples of the section: `abs.ftz.f16 x,f0;`, `abs.bf16 x,b0;`, `abs.bf16x2 x1,b1;`
probeh absh-ftz-f16                         ok  'abs.ftz.f16 %fh, %fh;'
probeh absh-bf16                            ok  'abs.bf16 %bh, %bh;'
probeh absh-bf16x2                          ok  'abs.bf16x2 %br, %br;'
probeh absh-f16x2                           ok  'abs.f16x2 %br, %br;'
probeh absh-ftz-f16x2                       ok  'abs.ftz.f16x2 %br, %br;'
# "For .f16x2 instruction type, operands d and a have .f16x2 or .b32 type"
probeh absh-ftz-f16x2-register              ok  'abs.ftz.f16x2 %hx, %hx;'
# `ptxas`: "Illegal modifier '.ftz' for instruction 'abs'"
probeh absh-ftz-bf16                        err 'abs.ftz.bf16 %bh, %bh;'
probeh absh-ftz-bf16x2                      err 'abs.ftz.bf16x2 %br, %br;'
# `ptxas`: "Duplicate .ftz modifier"
probeh absh-ftz-twice                       err 'abs.ftz.ftz.f16 %fh, %fh;'
# STRICTER: the syntax of 9.7.4.6 has `.ftz` before the type
probeh absh-type-first                      ok  'abs.f16.ftz %fh, %fh;'
# STRICTER
probeh absh-f16x2-type-first                ok  'abs.f16x2.ftz %br, %br;'
# `ptxas`: "Unexpected instruction types specified for 'abs'"
probeh absh-type-twice                      err 'abs.f16.f16 %fh, %fh;'
probeh absh-two-types                       err 'abs.bf16.bf16x2 %br, %br;'
probeh absh-half-and-bits                   err 'abs.f16.b16 %fh, %fh;'
# `ptxas`: "Illegal rounding modifier for instruction 'abs'"
probeh absh-rounded                         err 'abs.rn.f16 %fh, %fh;'
# `ptxas`: "Illegal modifier '.sat' for instruction 'abs'"
probeh absh-sat                             err 'abs.sat.f16 %fh, %fh;'
probeh absh-relu                            err 'abs.relu.f16x2 %br, %br;'
probeh absh-cc                              err 'abs.cc.f16 %fh, %fh;'
# STRICTER: the syntax of 9.7.4.6 has no modifier but `.ftz` and the type
probeh absh-pred-modifier                   ok  'abs.pred.f16 %fh, %fh;'
# STRICTER
probeh absh-pred-after                      ok  'abs.bf16x2.pred %br, %br;'
# STRICTER: the name of the kernel as the source; the operands of 9.7.4.6 are registers (6.4.4)
probeh absh-kernel                          ok  'abs.f16 %fh, k;'
# STRICTER: the name of a device function as the source
probeh absh-function                        ok  'abs.bf16 %bh, inc;'
# `ptxas` takes no constant for any of the four types: "Arguments mismatch for instruction 'abs'"
probeh absh-constant                        err 'abs.f16 %fh, 0x3c00;'
probeh absh-single-constant                 err 'abs.f16 %fh, 0f3f800000;'
probeh absh-decimal-constant                err 'abs.f16 %fh, 1.0;'
probeh absh-f16x2-constant                  err 'abs.f16x2 %br, 0x3c003c00;'
probeh absh-bf16-constant                   err 'abs.bf16 %bh, 0x3f80;'
probeh absh-bf16x2-constant                 err 'abs.bf16x2 %br, 0x3f803f80;'
probeh absh-f16x2-single-constant           err 'abs.f16x2 %br, 0f3f800000;'
probeh absh-f16x2-decimal-constant          err 'abs.f16x2 %br, 1.0;'
probeh absh-bf16-single-constant            err 'abs.bf16 %bh, 0f3f800000;'
probeh absh-bf16-decimal-constant           err 'abs.bf16 %bh, 1.0;'
probeh absh-bf16x2-single-constant          err 'abs.bf16x2 %br, 0f3f800000;'
probeh absh-bf16x2-decimal-constant         err 'abs.bf16x2 %br, 1.0;'
# `ptxas`: "Result discard mode is not allowed for instruction 'abs'"
probeh absh-bucket                          err 'abs.f16 _, %fh;'
probeh absh-special-register                err 'abs.f16x2 %br, %laneid;'
probeh absh-three-operands                  err 'abs.f16 %fh, %fh, %fh;'
probeh absh-component-source                ok  'abs.f16 %fh, %vh.y;'
probeh absh-component-destination           ok  'abs.ftz.f16x2 %vb.y, %br;'
probeh absh-bf16-component                  ok  'abs.bf16 %vh.x, %vh.y;'
probeh absh-guard                           ok  '@%p abs.ftz.f16 %fh, %fh;'
probeh absh-guard-component-source          ok  '@!%p abs.bf16x2 %br, %vb.y;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/abs-half.py`)
probeh absh-guard-component                 ok  '@%p abs.f16 %vh.y, %fh;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others
probeh absh-guard-first-component           ok  '@!%p abs.f16x2 %vb.x, %br;'
# DEVICE: D1
probeh absh-guard-bf16-component            ok  '@%p abs.bf16 %vh.x, %bh;'
# the modifiers and the operands are checked before the guard
probeh absh-guard-not-ptx                   err '@%p abs.ftz.bf16 %vh.y, %bh;'
# the matrix: a register declared `.f16`, `.b16`, `.u16`, `.b32`, `.f16x2`, `.b64`, and a component of a `.v2` register of `.f16`, `.b16`, `.b32`, `.f16x2`, `.b64`, `.u32`, against the four types, as the source and as the destination; `ptxas` takes what the section lists and nothing else
probeh absh-m-f16-f16-src                   ok  'abs.f16 %fh, %fh;'
probeh absh-m-f16-f16-dst                   ok  'abs.f16 %fh, %fh;'
probeh absh-m-f16-b16-src                   ok  'abs.f16 %fh, %bh;'
probeh absh-m-f16-b16-dst                   ok  'abs.f16 %bh, %fh;'
probeh absh-m-f16-u16-src                   err 'abs.f16 %fh, %h;'
probeh absh-m-f16-u16-dst                   err 'abs.f16 %h, %fh;'
probeh absh-m-f16-b32-src                   err 'abs.f16 %fh, %br;'
probeh absh-m-f16-b32-dst                   err 'abs.f16 %br, %fh;'
probeh absh-m-f16-f16x2-src                 err 'abs.f16 %fh, %hx;'
probeh absh-m-f16-f16x2-dst                 err 'abs.f16 %hx, %fh;'
probeh absh-m-f16-b64-src                   err 'abs.f16 %fh, %bd;'
probeh absh-m-f16-b64-dst                   err 'abs.f16 %bd, %fh;'
probeh absh-m-f16-vf16-src                  ok  'abs.f16 %fh, %vfh.y;'
probeh absh-m-f16-vf16-dst                  ok  'abs.f16 %vfh.y, %fh;'
probeh absh-m-f16-vb16-src                  ok  'abs.f16 %fh, %vh.y;'
probeh absh-m-f16-vb16-dst                  ok  'abs.f16 %vh.y, %fh;'
probeh absh-m-f16-vb32-src                  err 'abs.f16 %fh, %vb.y;'
probeh absh-m-f16-vb32-dst                  err 'abs.f16 %vb.y, %fh;'
probeh absh-m-f16-vf16x2-src                err 'abs.f16 %fh, %vhx.y;'
probeh absh-m-f16-vf16x2-dst                err 'abs.f16 %vhx.y, %fh;'
probeh absh-m-f16-vb64-src                  err 'abs.f16 %fh, %vd.y;'
probeh absh-m-f16-vb64-dst                  err 'abs.f16 %vd.y, %fh;'
probeh absh-m-f16-vu32-src                  err 'abs.f16 %fh, %w.y;'
probeh absh-m-f16-vu32-dst                  err 'abs.f16 %w.y, %fh;'
probeh absh-m-f16x2-f16-src                 err 'abs.f16x2 %br, %fh;'
probeh absh-m-f16x2-f16-dst                 err 'abs.f16x2 %fh, %br;'
probeh absh-m-f16x2-b16-src                 err 'abs.f16x2 %br, %bh;'
probeh absh-m-f16x2-b16-dst                 err 'abs.f16x2 %bh, %br;'
probeh absh-m-f16x2-u16-src                 err 'abs.f16x2 %br, %h;'
probeh absh-m-f16x2-u16-dst                 err 'abs.f16x2 %h, %br;'
probeh absh-m-f16x2-b32-src                 ok  'abs.f16x2 %br, %br;'
probeh absh-m-f16x2-b32-dst                 ok  'abs.f16x2 %br, %br;'
probeh absh-m-f16x2-f16x2-src               ok  'abs.f16x2 %br, %hx;'
probeh absh-m-f16x2-f16x2-dst               ok  'abs.f16x2 %hx, %br;'
probeh absh-m-f16x2-b64-src                 err 'abs.f16x2 %br, %bd;'
probeh absh-m-f16x2-b64-dst                 err 'abs.f16x2 %bd, %br;'
probeh absh-m-f16x2-vf16-src                err 'abs.f16x2 %br, %vfh.y;'
probeh absh-m-f16x2-vf16-dst                err 'abs.f16x2 %vfh.y, %br;'
probeh absh-m-f16x2-vb16-src                err 'abs.f16x2 %br, %vh.y;'
probeh absh-m-f16x2-vb16-dst                err 'abs.f16x2 %vh.y, %br;'
probeh absh-m-f16x2-vb32-src                ok  'abs.f16x2 %br, %vb.y;'
probeh absh-m-f16x2-vb32-dst                ok  'abs.f16x2 %vb.y, %br;'
probeh absh-m-f16x2-vf16x2-src              ok  'abs.f16x2 %br, %vhx.y;'
probeh absh-m-f16x2-vf16x2-dst              ok  'abs.f16x2 %vhx.y, %br;'
probeh absh-m-f16x2-vb64-src                err 'abs.f16x2 %br, %vd.y;'
probeh absh-m-f16x2-vb64-dst                err 'abs.f16x2 %vd.y, %br;'
probeh absh-m-f16x2-vu32-src                err 'abs.f16x2 %br, %w.y;'
probeh absh-m-f16x2-vu32-dst                err 'abs.f16x2 %w.y, %br;'
probeh absh-m-bf16-f16-src                  err 'abs.bf16 %bh, %fh;'
probeh absh-m-bf16-f16-dst                  err 'abs.bf16 %fh, %bh;'
probeh absh-m-bf16-b16-src                  ok  'abs.bf16 %bh, %bh;'
probeh absh-m-bf16-b16-dst                  ok  'abs.bf16 %bh, %bh;'
probeh absh-m-bf16-u16-src                  err 'abs.bf16 %bh, %h;'
probeh absh-m-bf16-u16-dst                  err 'abs.bf16 %h, %bh;'
probeh absh-m-bf16-b32-src                  err 'abs.bf16 %bh, %br;'
probeh absh-m-bf16-b32-dst                  err 'abs.bf16 %br, %bh;'
probeh absh-m-bf16-f16x2-src                err 'abs.bf16 %bh, %hx;'
probeh absh-m-bf16-f16x2-dst                err 'abs.bf16 %hx, %bh;'
probeh absh-m-bf16-b64-src                  err 'abs.bf16 %bh, %bd;'
probeh absh-m-bf16-b64-dst                  err 'abs.bf16 %bd, %bh;'
probeh absh-m-bf16-vf16-src                 err 'abs.bf16 %bh, %vfh.y;'
probeh absh-m-bf16-vf16-dst                 err 'abs.bf16 %vfh.y, %bh;'
probeh absh-m-bf16-vb16-src                 ok  'abs.bf16 %bh, %vh.y;'
probeh absh-m-bf16-vb16-dst                 ok  'abs.bf16 %vh.y, %bh;'
probeh absh-m-bf16-vb32-src                 err 'abs.bf16 %bh, %vb.y;'
probeh absh-m-bf16-vb32-dst                 err 'abs.bf16 %vb.y, %bh;'
probeh absh-m-bf16-vf16x2-src               err 'abs.bf16 %bh, %vhx.y;'
probeh absh-m-bf16-vf16x2-dst               err 'abs.bf16 %vhx.y, %bh;'
probeh absh-m-bf16-vb64-src                 err 'abs.bf16 %bh, %vd.y;'
probeh absh-m-bf16-vb64-dst                 err 'abs.bf16 %vd.y, %bh;'
probeh absh-m-bf16-vu32-src                 err 'abs.bf16 %bh, %w.y;'
probeh absh-m-bf16-vu32-dst                 err 'abs.bf16 %w.y, %bh;'
probeh absh-m-bf16x2-f16-src                err 'abs.bf16x2 %br, %fh;'
probeh absh-m-bf16x2-f16-dst                err 'abs.bf16x2 %fh, %br;'
probeh absh-m-bf16x2-b16-src                err 'abs.bf16x2 %br, %bh;'
probeh absh-m-bf16x2-b16-dst                err 'abs.bf16x2 %bh, %br;'
probeh absh-m-bf16x2-u16-src                err 'abs.bf16x2 %br, %h;'
probeh absh-m-bf16x2-u16-dst                err 'abs.bf16x2 %h, %br;'
probeh absh-m-bf16x2-b32-src                ok  'abs.bf16x2 %br, %br;'
probeh absh-m-bf16x2-b32-dst                ok  'abs.bf16x2 %br, %br;'
probeh absh-m-bf16x2-f16x2-src              err 'abs.bf16x2 %br, %hx;'
probeh absh-m-bf16x2-f16x2-dst              err 'abs.bf16x2 %hx, %br;'
probeh absh-m-bf16x2-b64-src                err 'abs.bf16x2 %br, %bd;'
probeh absh-m-bf16x2-b64-dst                err 'abs.bf16x2 %bd, %br;'
probeh absh-m-bf16x2-vf16-src               err 'abs.bf16x2 %br, %vfh.y;'
probeh absh-m-bf16x2-vf16-dst               err 'abs.bf16x2 %vfh.y, %br;'
probeh absh-m-bf16x2-vb16-src               err 'abs.bf16x2 %br, %vh.y;'
probeh absh-m-bf16x2-vb16-dst               err 'abs.bf16x2 %vh.y, %br;'
probeh absh-m-bf16x2-vb32-src               ok  'abs.bf16x2 %br, %vb.y;'
probeh absh-m-bf16x2-vb32-dst               ok  'abs.bf16x2 %vb.y, %br;'
probeh absh-m-bf16x2-vf16x2-src             err 'abs.bf16x2 %br, %vhx.y;'
probeh absh-m-bf16x2-vf16x2-dst             err 'abs.bf16x2 %vhx.y, %br;'
probeh absh-m-bf16x2-vb64-src               err 'abs.bf16x2 %br, %vd.y;'
probeh absh-m-bf16x2-vb64-dst               err 'abs.bf16x2 %vd.y, %br;'
probeh absh-m-bf16x2-vu32-src               err 'abs.bf16x2 %br, %w.y;'
probeh absh-m-bf16x2-vu32-dst               err 'abs.bf16x2 %w.y, %br;'

## tanh: half precision (9.7.4.9); examples in Tests/Instructions/TanhHalf.lean

# the examples of the section: `tanh.approx.f16 h1, h0;`, `tanh.approx.f16x2 hd1, hd0;`, `tanh.approx.bf16 b1, b0;`, `tanh.approx.bf16x2 hb1, hb0;`
probeh tanhh-f16                            ok  'tanh.approx.f16 %fh, %fh;'
probeh tanhh-f16x2                          ok  'tanh.approx.f16x2 %br, %br;'
# "For .f16x2 instruction type, operands d and a have .f16x2 or .b32 type"
probeh tanhh-f16x2-register                 ok  'tanh.approx.f16x2 %hx, %hx;'
probeh tanhh-bf16                           ok  'tanh.approx.bf16 %bh, %bh;'
probeh tanhh-bf16x2                         ok  'tanh.approx.bf16x2 %br, %br;'
probeh tanhh-f16-bits                       ok  'tanh.approx.f16 %bh, %bh;'
# `ptxas`: ".approx modifier required for instruction 'tanh'"
probeh tanhh-no-approx                      err 'tanh.f16 %fh, %fh;'
probeh tanhh-bf16x2-no-approx               err 'tanh.bf16x2 %br, %br;'
# STRICTER: the syntax of 9.7.4.9 has `.approx` before the type
probeh tanhh-type-first                     ok  'tanh.f16.approx %fh, %fh;'
# STRICTER
probeh tanhh-bf16-type-first                ok  'tanh.bf16.approx %bh, %bh;'
# STRICTER: the syntax of 9.7.4.9 has `.approx` once
probeh tanhh-approx-twice                   ok  'tanh.approx.approx.f16x2 %br, %br;'
# `ptxas`: "Illegal modifier '.ftz' for instruction 'tanh'"
probeh tanhh-ftz                            err 'tanh.approx.ftz.f16 %fh, %fh;'
probeh tanhh-ftz-f16x2                      err 'tanh.approx.ftz.f16x2 %br, %br;'
probeh tanhh-ftz-bf16                       err 'tanh.approx.ftz.bf16 %bh, %bh;'
probeh tanhh-rn                             err 'tanh.approx.rn.f16 %fh, %fh;'
probeh tanhh-rn-only                        err 'tanh.rn.f16 %fh, %fh;'
probeh tanhh-sat                            err 'tanh.approx.sat.f16 %fh, %fh;'
probeh tanhh-relu                           err 'tanh.approx.relu.f16x2 %br, %br;'
probeh tanhh-cc                             err 'tanh.approx.cc.bf16 %bh, %bh;'
probeh tanhh-satfinite                      err 'tanh.approx.satfinite.bf16x2 %br, %br;'
probeh tanhh-full                           err 'tanh.full.f16 %fh, %fh;'
probeh tanhh-type-twice                     err 'tanh.approx.f16.f16 %fh, %fh;'
probeh tanhh-two-types                      err 'tanh.approx.bf16.bf16x2 %br, %br;'
probeh tanhh-half-and-bits                  err 'tanh.approx.f16.b16 %fh, %fh;'
probeh tanhh-bits-type                      err 'tanh.approx.b16 %bh, %bh;'
# STRICTER: the syntax of 9.7.4.9 has no modifier but `.approx` and the type
probeh tanhh-pred-modifier                  ok  'tanh.approx.pred.f16 %fh, %fh;'
# STRICTER
probeh tanhh-pred-after                     ok  'tanh.approx.bf16x2.pred %br, %br;'
# STRICTER: the name of the kernel as the source; the operands of 9.7.4.9 are registers (6.4.4)
probeh tanhh-kernel                         ok  'tanh.approx.f16 %fh, k;'
# STRICTER: the name of a device function as the source
probeh tanhh-function                       ok  'tanh.approx.bf16 %bh, inc;'
# `ptxas` takes no constant for any of the four types: "Arguments mismatch for instruction 'tanh'"
probeh tanhh-constant                       err 'tanh.approx.f16 %fh, 0x3c00;'
probeh tanhh-single-constant                err 'tanh.approx.f16 %fh, 0f3f800000;'
probeh tanhh-decimal-constant               err 'tanh.approx.f16 %fh, 1.0;'
probeh tanhh-f16x2-constant                 err 'tanh.approx.f16x2 %br, 0x3c003c00;'
probeh tanhh-f16x2-single-constant          err 'tanh.approx.f16x2 %br, 0f3f800000;'
probeh tanhh-f16x2-decimal-constant         err 'tanh.approx.f16x2 %br, 1.0;'
probeh tanhh-bf16-constant                  err 'tanh.approx.bf16 %bh, 0x3f80;'
probeh tanhh-bf16-single-constant           err 'tanh.approx.bf16 %bh, 0f3f800000;'
probeh tanhh-bf16-decimal-constant          err 'tanh.approx.bf16 %bh, 1.0;'
probeh tanhh-bf16x2-constant                err 'tanh.approx.bf16x2 %br, 0x3f803f80;'
probeh tanhh-bf16x2-single-constant         err 'tanh.approx.bf16x2 %br, 0f3f800000;'
probeh tanhh-bf16x2-decimal-constant        err 'tanh.approx.bf16x2 %br, 1.0;'
probeh tanhh-bucket                         err 'tanh.approx.f16 _, %fh;'
probeh tanhh-special-register               err 'tanh.approx.f16x2 %br, %laneid;'
probeh tanhh-one-operand                    err 'tanh.approx.f16 %fh;'
probeh tanhh-three-operands                 err 'tanh.approx.f16 %fh, %fh, %fh;'
probeh tanhh-vector                         err 'tanh.approx.f16x2 %br, %vb;'
probeh tanhh-component-source               ok  'tanh.approx.f16 %fh, %vh.y;'
probeh tanhh-component-destination          ok  'tanh.approx.f16x2 %vb.y, %br;'
probeh tanhh-bf16-component                 ok  'tanh.approx.bf16 %vh.x, %vh.y;'
probeh tanhh-guard                          ok  '@%p tanh.approx.f16 %fh, %fh;'
probeh tanhh-guard-component-source         ok  '@!%p tanh.approx.bf16x2 %br, %vb.y;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/tanh-half.py`)
probeh tanhh-guard-component                ok  '@%p tanh.approx.f16 %vh.y, %fh;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others
probeh tanhh-guard-first-component          ok  '@!%p tanh.approx.f16x2 %vb.x, %br;'
# DEVICE: D1
probeh tanhh-guard-bf16-component           ok  '@%p tanh.approx.bf16 %vh.x, %bh;'
# the modifiers and the operands are checked before the guard
probeh tanhh-guard-not-ptx                  err '@%p tanh.approx.ftz.bf16 %vh.y, %bh;'
# the matrix: a register declared `.f16`, `.b16`, `.u16`, `.b32`, `.f16x2`, `.b64`, and a component of a `.v2` register of `.f16`, `.b16`, `.b32`, `.f16x2`, `.b64`, `.u32`, against the four types, as the source and as the destination; `ptxas` takes what the section lists and nothing else
probeh tanhh-m-f16-f16-src                  ok  'tanh.approx.f16 %fh, %fh;'
probeh tanhh-m-f16-f16-dst                  ok  'tanh.approx.f16 %fh, %fh;'
probeh tanhh-m-f16-b16-src                  ok  'tanh.approx.f16 %fh, %bh;'
probeh tanhh-m-f16-b16-dst                  ok  'tanh.approx.f16 %bh, %fh;'
probeh tanhh-m-f16-u16-src                  err 'tanh.approx.f16 %fh, %h;'
probeh tanhh-m-f16-u16-dst                  err 'tanh.approx.f16 %h, %fh;'
probeh tanhh-m-f16-b32-src                  err 'tanh.approx.f16 %fh, %br;'
probeh tanhh-m-f16-b32-dst                  err 'tanh.approx.f16 %br, %fh;'
probeh tanhh-m-f16-f16x2-src                err 'tanh.approx.f16 %fh, %hx;'
probeh tanhh-m-f16-f16x2-dst                err 'tanh.approx.f16 %hx, %fh;'
probeh tanhh-m-f16-b64-src                  err 'tanh.approx.f16 %fh, %bd;'
probeh tanhh-m-f16-b64-dst                  err 'tanh.approx.f16 %bd, %fh;'
probeh tanhh-m-f16-vf16-src                 ok  'tanh.approx.f16 %fh, %vfh.y;'
probeh tanhh-m-f16-vf16-dst                 ok  'tanh.approx.f16 %vfh.y, %fh;'
probeh tanhh-m-f16-vb16-src                 ok  'tanh.approx.f16 %fh, %vh.y;'
probeh tanhh-m-f16-vb16-dst                 ok  'tanh.approx.f16 %vh.y, %fh;'
probeh tanhh-m-f16-vb32-src                 err 'tanh.approx.f16 %fh, %vb.y;'
probeh tanhh-m-f16-vb32-dst                 err 'tanh.approx.f16 %vb.y, %fh;'
probeh tanhh-m-f16-vf16x2-src               err 'tanh.approx.f16 %fh, %vhx.y;'
probeh tanhh-m-f16-vf16x2-dst               err 'tanh.approx.f16 %vhx.y, %fh;'
probeh tanhh-m-f16-vb64-src                 err 'tanh.approx.f16 %fh, %vd.y;'
probeh tanhh-m-f16-vb64-dst                 err 'tanh.approx.f16 %vd.y, %fh;'
probeh tanhh-m-f16-vu32-src                 err 'tanh.approx.f16 %fh, %w.y;'
probeh tanhh-m-f16-vu32-dst                 err 'tanh.approx.f16 %w.y, %fh;'
probeh tanhh-m-f16x2-f16-src                err 'tanh.approx.f16x2 %br, %fh;'
probeh tanhh-m-f16x2-f16-dst                err 'tanh.approx.f16x2 %fh, %br;'
probeh tanhh-m-f16x2-b16-src                err 'tanh.approx.f16x2 %br, %bh;'
probeh tanhh-m-f16x2-b16-dst                err 'tanh.approx.f16x2 %bh, %br;'
probeh tanhh-m-f16x2-u16-src                err 'tanh.approx.f16x2 %br, %h;'
probeh tanhh-m-f16x2-u16-dst                err 'tanh.approx.f16x2 %h, %br;'
probeh tanhh-m-f16x2-b32-src                ok  'tanh.approx.f16x2 %br, %br;'
probeh tanhh-m-f16x2-b32-dst                ok  'tanh.approx.f16x2 %br, %br;'
probeh tanhh-m-f16x2-f16x2-src              ok  'tanh.approx.f16x2 %br, %hx;'
probeh tanhh-m-f16x2-f16x2-dst              ok  'tanh.approx.f16x2 %hx, %br;'
probeh tanhh-m-f16x2-b64-src                err 'tanh.approx.f16x2 %br, %bd;'
probeh tanhh-m-f16x2-b64-dst                err 'tanh.approx.f16x2 %bd, %br;'
probeh tanhh-m-f16x2-vf16-src               err 'tanh.approx.f16x2 %br, %vfh.y;'
probeh tanhh-m-f16x2-vf16-dst               err 'tanh.approx.f16x2 %vfh.y, %br;'
probeh tanhh-m-f16x2-vb16-src               err 'tanh.approx.f16x2 %br, %vh.y;'
probeh tanhh-m-f16x2-vb16-dst               err 'tanh.approx.f16x2 %vh.y, %br;'
probeh tanhh-m-f16x2-vb32-src               ok  'tanh.approx.f16x2 %br, %vb.y;'
probeh tanhh-m-f16x2-vb32-dst               ok  'tanh.approx.f16x2 %vb.y, %br;'
probeh tanhh-m-f16x2-vf16x2-src             ok  'tanh.approx.f16x2 %br, %vhx.y;'
probeh tanhh-m-f16x2-vf16x2-dst             ok  'tanh.approx.f16x2 %vhx.y, %br;'
probeh tanhh-m-f16x2-vb64-src               err 'tanh.approx.f16x2 %br, %vd.y;'
probeh tanhh-m-f16x2-vb64-dst               err 'tanh.approx.f16x2 %vd.y, %br;'
probeh tanhh-m-f16x2-vu32-src               err 'tanh.approx.f16x2 %br, %w.y;'
probeh tanhh-m-f16x2-vu32-dst               err 'tanh.approx.f16x2 %w.y, %br;'
probeh tanhh-m-bf16-f16-src                 err 'tanh.approx.bf16 %bh, %fh;'
probeh tanhh-m-bf16-f16-dst                 err 'tanh.approx.bf16 %fh, %bh;'
probeh tanhh-m-bf16-b16-src                 ok  'tanh.approx.bf16 %bh, %bh;'
probeh tanhh-m-bf16-b16-dst                 ok  'tanh.approx.bf16 %bh, %bh;'
probeh tanhh-m-bf16-u16-src                 err 'tanh.approx.bf16 %bh, %h;'
probeh tanhh-m-bf16-u16-dst                 err 'tanh.approx.bf16 %h, %bh;'
probeh tanhh-m-bf16-b32-src                 err 'tanh.approx.bf16 %bh, %br;'
probeh tanhh-m-bf16-b32-dst                 err 'tanh.approx.bf16 %br, %bh;'
probeh tanhh-m-bf16-f16x2-src               err 'tanh.approx.bf16 %bh, %hx;'
probeh tanhh-m-bf16-f16x2-dst               err 'tanh.approx.bf16 %hx, %bh;'
probeh tanhh-m-bf16-b64-src                 err 'tanh.approx.bf16 %bh, %bd;'
probeh tanhh-m-bf16-b64-dst                 err 'tanh.approx.bf16 %bd, %bh;'
probeh tanhh-m-bf16-vf16-src                err 'tanh.approx.bf16 %bh, %vfh.y;'
probeh tanhh-m-bf16-vf16-dst                err 'tanh.approx.bf16 %vfh.y, %bh;'
probeh tanhh-m-bf16-vb16-src                ok  'tanh.approx.bf16 %bh, %vh.y;'
probeh tanhh-m-bf16-vb16-dst                ok  'tanh.approx.bf16 %vh.y, %bh;'
probeh tanhh-m-bf16-vb32-src                err 'tanh.approx.bf16 %bh, %vb.y;'
probeh tanhh-m-bf16-vb32-dst                err 'tanh.approx.bf16 %vb.y, %bh;'
probeh tanhh-m-bf16-vf16x2-src              err 'tanh.approx.bf16 %bh, %vhx.y;'
probeh tanhh-m-bf16-vf16x2-dst              err 'tanh.approx.bf16 %vhx.y, %bh;'
probeh tanhh-m-bf16-vb64-src                err 'tanh.approx.bf16 %bh, %vd.y;'
probeh tanhh-m-bf16-vb64-dst                err 'tanh.approx.bf16 %vd.y, %bh;'
probeh tanhh-m-bf16-vu32-src                err 'tanh.approx.bf16 %bh, %w.y;'
probeh tanhh-m-bf16-vu32-dst                err 'tanh.approx.bf16 %w.y, %bh;'
probeh tanhh-m-bf16x2-f16-src               err 'tanh.approx.bf16x2 %br, %fh;'
probeh tanhh-m-bf16x2-f16-dst               err 'tanh.approx.bf16x2 %fh, %br;'
probeh tanhh-m-bf16x2-b16-src               err 'tanh.approx.bf16x2 %br, %bh;'
probeh tanhh-m-bf16x2-b16-dst               err 'tanh.approx.bf16x2 %bh, %br;'
probeh tanhh-m-bf16x2-u16-src               err 'tanh.approx.bf16x2 %br, %h;'
probeh tanhh-m-bf16x2-u16-dst               err 'tanh.approx.bf16x2 %h, %br;'
probeh tanhh-m-bf16x2-b32-src               ok  'tanh.approx.bf16x2 %br, %br;'
probeh tanhh-m-bf16x2-b32-dst               ok  'tanh.approx.bf16x2 %br, %br;'
probeh tanhh-m-bf16x2-f16x2-src             err 'tanh.approx.bf16x2 %br, %hx;'
probeh tanhh-m-bf16x2-f16x2-dst             err 'tanh.approx.bf16x2 %hx, %br;'
probeh tanhh-m-bf16x2-b64-src               err 'tanh.approx.bf16x2 %br, %bd;'
probeh tanhh-m-bf16x2-b64-dst               err 'tanh.approx.bf16x2 %bd, %br;'
probeh tanhh-m-bf16x2-vf16-src              err 'tanh.approx.bf16x2 %br, %vfh.y;'
probeh tanhh-m-bf16x2-vf16-dst              err 'tanh.approx.bf16x2 %vfh.y, %br;'
probeh tanhh-m-bf16x2-vb16-src              err 'tanh.approx.bf16x2 %br, %vh.y;'
probeh tanhh-m-bf16x2-vb16-dst              err 'tanh.approx.bf16x2 %vh.y, %br;'
probeh tanhh-m-bf16x2-vb32-src              ok  'tanh.approx.bf16x2 %br, %vb.y;'
probeh tanhh-m-bf16x2-vb32-dst              ok  'tanh.approx.bf16x2 %vb.y, %br;'
probeh tanhh-m-bf16x2-vf16x2-src            err 'tanh.approx.bf16x2 %br, %vhx.y;'
probeh tanhh-m-bf16x2-vf16x2-dst            err 'tanh.approx.bf16x2 %vhx.y, %br;'
probeh tanhh-m-bf16x2-vb64-src              err 'tanh.approx.bf16x2 %br, %vd.y;'
probeh tanhh-m-bf16x2-vb64-dst              err 'tanh.approx.bf16x2 %vd.y, %br;'
probeh tanhh-m-bf16x2-vu32-src              err 'tanh.approx.bf16x2 %br, %w.y;'
probeh tanhh-m-bf16x2-vu32-dst              err 'tanh.approx.bf16x2 %w.y, %br;'

## neg: integer (9.7.1.12); examples in Tests/Instructions/Neg.lean

probe neg-s16                              ok  'neg.s16 %sh, %sh;'
# the example of the section, `neg.s32 r0,a;`
probe neg-s32                              ok  'neg.s32 %s, %s;'
probe neg-s64                              ok  'neg.s64 %d, %bd;'
# `.s8x4`: PTX 9.2, on sm_120f and higher in its family; the example of the section, `neg.s8x4 p, q;`
TARGET=sm_120f probe neg-s8x4              ok  'neg.s8x4 %br, %br;'
# TARGET: the decoder accepts it, and the feature table decides
probe neg-s8x4-base-target                 err 'neg.s8x4 %br, %br;'
# "Only for signed integers": "Instruction 'neg' applies only to signed numeric types"
probe neg-u16                              err 'neg.u16 %h, %h;'
probe neg-u32                              err 'neg.u32 %r, %r;'
probe neg-u64                              err 'neg.u64 %d, %d;'
probe neg-b16                              err 'neg.b16 %bh, %bh;'
probe neg-b32                              err 'neg.b32 %br, %br;'
probe neg-b64                              err 'neg.b64 %bd, %bd;'
probe neg-s8                               err 'neg.s8 %b, %b;'
probe neg-u8                               err 'neg.u8 %b, %b;'
TARGET=sm_120f probe neg-u8x4              err 'neg.u8x4 %br, %br;'
# STRICTER: the syntax of the section has no `.s16x2`
probe neg-s16x2                            ok  'neg.s16x2 %br, %br;'
# STRICTER: nor `.u16x2`, which is not signed
probe neg-u16x2                            ok  'neg.u16x2 %br, %br;'
probe neg-pred                             err 'neg.pred %p, %p;'
probe neg-b128                             err 'neg.b128 %q, %q;'
probe neg-no-type                          err 'neg %s, %s;'
probe neg-type-twice                       err 'neg.s32.s32 %s, %s;'
probe neg-two-types                        err 'neg.s32.s16 %s, %s;'
# STRICTER: ptxas accepts `.pred` as a modifier; the syntax has none but the type
probe neg-pred-modifier                    ok  'neg.pred.s32 %s, %s;'
# STRICTER
probe neg-pred-after                       ok  'neg.s32.pred %s, %s;'
# STRICTER
probe neg-pred-twice                       ok  'neg.pred.pred.s32 %s, %s;'
# STRICTER
TARGET=sm_120f probe neg-pred-s8x4         ok  'neg.pred.s8x4 %br, %br;'
probe neg-sat                              err 'neg.sat.s32 %s, %s;'
probe neg-ftz                              err 'neg.ftz.s32 %s, %s;'
probe neg-rounded                          err 'neg.rn.s32 %s, %s;'
probe neg-cc                               err 'neg.cc.s32 %s, %s;'
probe neg-relu                             err 'neg.relu.s32 %s, %s;'
probe neg-abs                              err 'neg.abs.s32 %s, %s;'
probe neg-vector-modifier                  err 'neg.v2.s32 %w, %w;'
probe neg-float-and-integer                err 'neg.s32.f32 %s, %s;'
probe neg-integer-and-half                 err 'neg.f16.s16 %sh, %sh;'
# the operands: a register of an integer or bit-size type of the size (5.2.1)
probe neg-unsigned-registers               ok  'neg.s32 %r, %r2;'
probe neg-bits-registers                   ok  'neg.s32 %br, %br;'
probe neg-signed-unsigned                  ok  'neg.s32 %s, %r;'
probe neg-unsigned-16                      ok  'neg.s16 %h, %bh;'
probe neg-unsigned-64                      ok  'neg.s64 %d, %d;'
probe neg-narrow-source                    err 'neg.s32 %s, %sh;'
probe neg-wide-source                      err 'neg.s32 %s, %d;'
probe neg-wide-destination                 err 'neg.s32 %d, %s;'
probe neg-byte-register                    err 'neg.s16 %sh, %b;'
probe neg-predicate-source                 err 'neg.s32 %s, %p;'
probe neg-predicate-destination            err 'neg.s32 %p, %s;'
probe neg-float-register                   err 'neg.s32 %s, %f;'
probe neg-float-destination                err 'neg.s32 %f, %s;'
probe neg-double-register                  err 'neg.s64 %d, %fd;'
probe neg-half-register                    err 'neg.s16 %sh, %fh;'
# STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
probe neg-half-pair-register               ok  'neg.s32 %s, %hx;'
# STRICTER
probe neg-half-pair-destination            ok  'neg.s32 %hx, %s;'
probe neg-constant                         ok  'neg.s32 %s, 1;'
probe neg-negative-constant                ok  'neg.s32 %s, -1;'
# the smallest number, written as a negative number and as its bits
probe neg-smallest-constant                ok  'neg.s32 %s, -2147483648;'
probe neg-smallest-bits                    ok  'neg.s32 %s, 0x80000000;'
probe neg-constant-too-big                 ok  'neg.s16 %sh, 70000;'
probe neg-wide-constant                    ok  'neg.s32 %s, 0x100000001;'
probe neg-64-constant                      ok  'neg.s64 %d, 18446744073709551615;'
probe neg-warp-size                        ok  'neg.s32 %s, WARP_SZ;'
probe neg-float-constant                   err 'neg.s32 %s, 1.0;'
probe neg-single-constant                  err 'neg.s32 %s, 0f3F800000;'
probe neg-double-constant                  err 'neg.s64 %d, 0d3FF0000000000000;'
probe neg-constant-destination             err 'neg.s32 1, %s;'
probe neg-component-source                 ok  'neg.s32 %s, %v.x;'
probe neg-component-destination            ok  'neg.s32 %v.y, %v.x;'
probe neg-16-component                     ok  'neg.s16 %vh.y, %vh.x;'
probe neg-64-component                     ok  'neg.s64 %vd.x, %vd.y;'
probe neg-bucket                           err 'neg.s32 _, %s;'
probe neg-special-register                 err 'neg.s32 %s, %laneid;'
probe neg-not-predicate                    err 'neg.s32 %s, !%p;'
probe neg-one-operand                      err 'neg.s32 %s;'
probe neg-three-operands                   err 'neg.s32 %s, %s, %s;'
probe neg-address-operand                  err 'neg.s32 %s, [%d];'
probe neg-vector-operand                   err 'neg.s32 %s, {%s, %s};'
probe neg-vector-register                  err 'neg.s32 %w, %w;'
probe neg-variable                         err 'neg.s64 %d, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe neg-variable-offset                  ok  'neg.s64 %d, g+4;'
# STRICTER
probe neg-variable-offset-32               ok  'neg.s32 %s, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe neg-function                         ok  'neg.s64 %d, inc;'
# STRICTER
probe neg-kernel                           ok  'neg.s32 %s, k;'
# `.s8x4`: "operands d and a have type .b32", registers
TARGET=sm_120f probe neg-s8x4-u32-register err 'neg.s8x4 %r, %r;'
TARGET=sm_120f probe neg-s8x4-s32-register err 'neg.s8x4 %s, %s;'
TARGET=sm_120f probe neg-s8x4-s32-source   err 'neg.s8x4 %br, %s;'
TARGET=sm_120f probe neg-s8x4-u32-destination err 'neg.s8x4 %r, %br;'
TARGET=sm_120f probe neg-s8x4-float-register err 'neg.s8x4 %br, %f;'
TARGET=sm_120f probe neg-s8x4-narrow       err 'neg.s8x4 %br, %bh;'
TARGET=sm_120f probe neg-s8x4-wide         err 'neg.s8x4 %br, %bd;'
# `.s8x4` takes no constant
TARGET=sm_120f probe neg-s8x4-constant     err 'neg.s8x4 %br, 1;'
TARGET=sm_120f probe neg-s8x4-negative-constant err 'neg.s8x4 %br, -1;'
TARGET=sm_120f probe neg-s8x4-warp-size    err 'neg.s8x4 %br, WARP_SZ;'
TARGET=sm_120f probe neg-s8x4-single-constant err 'neg.s8x4 %br, 0f3F800000;'
TARGET=sm_120f probe neg-s8x4-component    ok  'neg.s8x4 %vb.y, %vb.x;'
TARGET=sm_120f probe neg-s8x4-integer-component err 'neg.s8x4 %br, %v.x;'
TARGET=sm_120f probe neg-s8x4-bucket       err 'neg.s8x4 _, %br;'
TARGET=sm_120f probe neg-s8x4-special-register err 'neg.s8x4 %br, %laneid;'
TARGET=sm_120f probe neg-s8x4-variable-offset err 'neg.s8x4 %br, g+4;'
# STRICTER: `.f16x2` registers where the spec has `.b32`
TARGET=sm_120f probe neg-s8x4-half-pair    ok  'neg.s8x4 %br, %hx;'
# STRICTER
TARGET=sm_120f probe neg-s8x4-half-pair-destination ok 'neg.s8x4 %hx, %br;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
TARGET=sm_120f probe neg-s8x4-function     ok  'neg.s8x4 %br, inc;'
# STRICTER
TARGET=sm_120f probe neg-s8x4-kernel       ok  'neg.s8x4 %br, k;'
probe neg-guard                            ok  '@%p neg.s32 %s, %s;'
probe neg-guard-negated                    ok  '@!%p neg.s16 %sh, %sh;'
TARGET=sm_120f probe neg-guard-s8x4        ok  '@%p neg.s8x4 %br, %br;'
probe neg-guard-component-source           ok  '@%p neg.s32 %s, %v.x;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/neg.py`).
probe neg-guard-component                  ok  '@%p neg.s32 %v.y, %s;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe neg-guard-first-component            ok  '@%p neg.s32 %v.x, %s;'
# DEVICE: D1
TARGET=sm_120f probe neg-guard-s8x4-component ok '@!%p neg.s8x4 %vb.y, %br;'
# DEVICE: D1
probe neg-guard-64-component               ok  '@%p neg.s64 %vd.y, %d;'
# the operands and the type are checked before the guard
probe neg-guard-not-ptx                    err '@%p neg.s32 %v.y, %f;'
probe neg-guard-unsigned-not-ptx           err '@%p neg.u32 %v.y, %r;'
# the other instructions with the opcode: floating point (9.7.3.10, `NegFloat.lean`), half
# precision (9.7.4.5)
probe neg-f32                              ok  'neg.f32 %f, %f;'
probe neg-ftz-f32                          ok  'neg.ftz.f32 %f, %f;'
probe neg-f64                              ok  'neg.f64 %fd, %fd;'
# half precision (9.7.4.5, `NegHalf.lean`)
probe neg-f16                              ok  'neg.f16 %fh, %fh;'
# STRICTER: the operands of `neg.f16x2` "have `.b32` type" (9.7.4.5)
probe neg-f16x2                            ok  'neg.f16x2 %hx, %hx;'
probe neg-bf16                             ok  'neg.bf16 %bh, %bh;'
probe neg-bf16x2                           ok  'neg.bf16x2 %br, %br;'
# not PTX, and floating-point `neg` says so
probe neg-sat-f32                          err 'neg.sat.f32 %f, %f;'
probe neg-relu-f32                         err 'neg.relu.f32 %f, %f;'

## min: integer (9.7.1.13); examples in Tests/Instructions/MinInt.lean

probe minint-u16                           ok  'min.u16 %h, %h, %h;'
probe minint-u32                           ok  'min.u32 %r, %r, %r2;'
probe minint-u64                           ok  'min.u64 %d, %d, %d;'
probe minint-s16                           ok  'min.s16 %sh, %sh, %sh;'
# the example of the section, `min.s32 r0,a,b;`
probe minint-s32                           ok  'min.s32 %s, %s, %s;'
probe minint-s64                           ok  'min.s64 %bd, %d, %bd;'
probe minint-u16x2                         ok  'min.u16x2 %br, %br, %br;'
probe minint-s16x2                         ok  'min.s16x2 %br, %br, %br;'
probe minint-relu-s16x2                    ok  'min.relu.s16x2 %br, %br, %br;'
# the example of the section, `min.s16x2.relu u,v,w;`: `.relu` after the type
probe minint-s16x2-relu                    ok  'min.s16x2.relu %br, %br, %br;'
probe minint-relu-s32                      ok  'min.relu.s32 %s, %s, %s;'
probe minint-s32-relu                      ok  'min.s32.relu %s, %s, %s;'
# the packed types of four quarter words: PTX 9.2, on sm_120f and higher in its family;
# the example of the section, `min.u8x4 p, q, r;`
TARGET=sm_120f probe minint-u8x4           ok  'min.u8x4 %br, %br, %br;'
TARGET=sm_120f probe minint-s8x4           ok  'min.s8x4 %br, %br, %br;'
TARGET=sm_120f probe minint-relu-s8x4      ok  'min.relu.s8x4 %br, %br, %br;'
TARGET=sm_120f probe minint-s8x4-relu      ok  'min.s8x4.relu %br, %br, %br;'
# TARGET: the decoder accepts them, and the feature table decides
probe minint-u8x4-base-target              err 'min.u8x4 %br, %br, %br;'
# TARGET
probe minint-relu-s8x4-base-target         err 'min.relu.s8x4 %br, %br, %br;'
# `.relu` goes with `.type2` only
probe minint-relu-u16                      err 'min.relu.u16 %h, %h, %h;'
probe minint-relu-u32                      err 'min.relu.u32 %r, %r, %r2;'
probe minint-relu-u64                      err 'min.relu.u64 %d, %d, %d;'
probe minint-relu-s16                      err 'min.relu.s16 %sh, %sh, %sh;'
probe minint-relu-s64                      err 'min.relu.s64 %d, %d, %d;'
probe minint-relu-u16x2                    err 'min.relu.u16x2 %br, %br, %br;'
probe minint-u16x2-relu                    err 'min.u16x2.relu %br, %br, %br;'
TARGET=sm_120f probe minint-relu-u8x4      err 'min.relu.u8x4 %br, %br, %br;'
probe minint-u32-relu                      err 'min.u32.relu %r, %r, %r2;'
# STRICTER: the syntax has `.relu` once
probe minint-relu-twice                    ok  'min.relu.relu.s32 %s, %s, %s;'
# STRICTER
probe minint-relu-around                   ok  'min.relu.s32.relu %s, %s, %s;'
# STRICTER
probe minint-relu-twice-after              ok  'min.s32.relu.relu %s, %s, %s;'
probe minint-relu-only                     err 'min.relu %s, %s, %s;'
# STRICTER: ptxas accepts `.pred` as a modifier; the syntax has none but `.relu`
probe minint-pred-modifier                 ok  'min.pred.u32 %r, %r, %r2;'
# STRICTER
probe minint-pred-after                    ok  'min.s32.pred %s, %s, %s;'
probe minint-no-type                       err 'min %r, %r, %r2;'
probe minint-b16                           err 'min.b16 %bh, %bh, %bh;'
probe minint-b32                           err 'min.b32 %br, %br, %br;'
probe minint-b64                           err 'min.b64 %bd, %bd, %bd;'
probe minint-u8                            err 'min.u8 %b, %b, %b;'
probe minint-s8                            err 'min.s8 %b, %b, %b;'
probe minint-pred                          err 'min.pred %p, %p, %p2;'
probe minint-u128                          err 'min.u128 %q, %q, %q;'
probe minint-b16x2                         err 'min.b16x2 %br, %br, %br;'
probe minint-two-types                     err 'min.u32.s32 %r, %r, %r2;'
probe minint-type-twice                    err 'min.u32.u32 %r, %r, %r2;'
probe minint-sat                           err 'min.sat.s32 %s, %s, %s;'
probe minint-ftz                           err 'min.ftz.s32 %s, %s, %s;'
probe minint-rounded                       err 'min.rn.u32 %r, %r, %r2;'
probe minint-cc                            err 'min.cc.u32 %r, %r, %r2;'
probe minint-nan                           err 'min.NaN.s32 %s, %s, %s;'
probe minint-xorsign                       err 'min.xorsign.abs.s32 %s, %s, %s;'
probe minint-float-and-integer             err 'min.u32.f32 %r, %r, %r2;'
probe minint-integer-and-half              err 'min.f16.s16 %sh, %sh, %sh;'
# the operands: a register of an integer or bit-size type of the size (5.2.1)
probe minint-bits-registers                ok  'min.u32 %br, %br, %r;'
probe minint-signed-unsigned               ok  'min.s32 %r, %r, %s;'
probe minint-unsigned-signed-16            ok  'min.u16 %sh, %bh, %h;'
probe minint-relu-unsigned-registers       ok  'min.relu.s32 %r, %br, %r2;'
probe minint-narrow-source                 err 'min.u32 %r, %h, %r;'
probe minint-wide-source                   err 'min.u32 %r, %d, %r;'
probe minint-wide-destination              err 'min.u32 %d, %r, %r;'
probe minint-byte-register                 err 'min.u16 %h, %b, %h;'
probe minint-predicate-source              err 'min.u32 %r, %p, %r;'
probe minint-float-register                err 'min.s32 %s, %f, %s;'
probe minint-float-destination             err 'min.u32 %f, %r, %r;'
probe minint-double-register               err 'min.s64 %d, %fd, %d;'
probe minint-half-register                 err 'min.u16 %h, %fh, %h;'
# STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
probe minint-half-pair-register            ok  'min.u32 %r, %hx, %r;'
# STRICTER
probe minint-half-pair-destination         ok  'min.s32 %hx, %s, %s;'
probe minint-constants                     ok  'min.u32 %r, 3, 5;'
probe minint-constant-first                ok  'min.s64 %d, -7, %d;'
probe minint-negative-constant             ok  'min.u32 %r, %r, -1;'
probe minint-constant-too-big              ok  'min.u16 %h, %h, 70000;'
probe minint-relu-constant                 ok  'min.relu.s32 %s, %s, -5;'
probe minint-warp-size                     ok  'min.u32 %r, WARP_SZ, %r;'
probe minint-float-constant                err 'min.u32 %r, %r, 1.0;'
probe minint-single-constant               err 'min.s32 %s, %s, 0f3F800000;'
probe minint-double-constant               err 'min.u64 %d, 0d3FF0000000000000, %d;'
probe minint-component-source              ok  'min.u32 %r, %v.x, %v.y;'
probe minint-component-destination         ok  'min.s32 %v.w, %s, %s;'
probe minint-16-component                  ok  'min.u16 %vh.y, %vh.x, 7;'
probe minint-64-component                  ok  'min.s64 %vd.x, %vd.y, %d;'
probe minint-bucket                        err 'min.u32 _, %r, %r;'
probe minint-special-register              err 'min.u32 %r, %r, %laneid;'
probe minint-not-predicate                 err 'min.u32 %r, !%p, %r;'
probe minint-two-operands                  err 'min.u32 %r, %r;'
probe minint-four-operands                 err 'min.u32 %r, %r, %r, %r;'
probe minint-address-operand               err 'min.u32 %r, [%r], %r;'
probe minint-vector-operand                err 'min.u32 %r, {%r, %r2}, %r;'
probe minint-vector-register               err 'min.u32 %w, %w, %w;'
probe minint-variable                      err 'min.u64 %d, %d, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe minint-variable-offset               ok  'min.u64 %d, %d, g+4;'
# STRICTER
probe minint-variable-offset-32            ok  'min.u32 %r, g+4, %r;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe minint-function                      ok  'min.u64 %d, inc, %d;'
# STRICTER
probe minint-kernel                        ok  'min.u32 %r, %r, k;'
# the packed types: "operands d, a and b have type .b32", registers
probe minint-packed-u32-register           err 'min.u16x2 %r, %r, %r2;'
probe minint-packed-s32-register           err 'min.s16x2 %s, %s, %s;'
probe minint-packed-u32-destination        err 'min.u16x2 %r, %br, %br;'
probe minint-packed-u32-source             err 'min.relu.s16x2 %br, %br, %s;'
probe minint-packed-float-register         err 'min.u16x2 %br, %f, %br;'
probe minint-packed-narrow                 err 'min.s16x2 %br, %bh, %br;'
probe minint-packed-wide                   err 'min.u16x2 %br, %bd, %br;'
# a packed type takes no constant
probe minint-packed-constant               err 'min.u16x2 %br, %br, 1;'
probe minint-packed-two-constants          err 'min.s16x2 %br, 1, 2;'
probe minint-packed-relu-constant          err 'min.relu.s16x2 %br, -1, %br;'
probe minint-packed-warp-size              err 'min.s16x2 %br, %br, WARP_SZ;'
TARGET=sm_120f probe minint-packed-8-constant err 'min.u8x4 %br, %br, 1;'
probe minint-packed-component              ok  'min.s16x2 %vb.x, %vb.y, %br;'
probe minint-packed-integer-component      err 'min.u16x2 %br, %v.x, %br;'
probe minint-packed-bucket                 err 'min.u16x2 _, %br, %br;'
probe minint-packed-special-register       err 'min.u16x2 %br, %laneid, %br;'
# STRICTER: `.f16x2` registers where the spec has `.b32`
probe minint-packed-half-pair              ok  'min.u16x2 %hx, %hx, %hx;'
# STRICTER
probe minint-packed-half-pair-source       ok  'min.relu.s16x2 %br, %hx, %br;'
# STRICTER
TARGET=sm_120f probe minint-packed-8-half-pair ok 'min.s8x4 %br, %br, %hx;'
probe minint-guard                         ok  '@%p min.u32 %r, %r, 3;'
# the example of the section, `@p min.u16 h,i,j;`
probe minint-guard-u16                     ok  '@%p min.u16 %h, %h, %h;'
probe minint-guard-negated                 ok  '@!%p min.relu.s32 %s, %s, %s;'
probe minint-guard-packed                  ok  '@%p min.s16x2 %br, %br, %br;'
probe minint-guard-component-source        ok  '@%p min.s32 %s, %v.x, %s;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/min.py`).
probe minint-guard-component               ok  '@%p min.u32 %v.y, %r, %r2;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe minint-guard-first-component         ok  '@%p min.s32 %v.x, %s, %s;'
# DEVICE: D1
probe minint-guard-packed-component        ok  '@!%p min.relu.s16x2 %vb.y, %br, %br;'
# DEVICE: D1
probe minint-guard-64-component            ok  '@%p min.u64 %vd.y, %d, %d;'
# the operands and `.relu` are checked before the guard
probe minint-guard-not-ptx                 err '@%p min.u32 %v.y, %f, %r;'
probe minint-guard-relu-not-ptx            err '@%p min.relu.u32 %v.y, %r, %r;'
# the other instructions with the opcode: floating point (9.7.3.11), half precision
# (9.7.4.7), each defined in a file of its own (`MinFloat.lean`, `MinHalf.lean`)
probe minint-f32                           ok  'min.f32 %f, %f, %f;'
probe minint-f64                           ok  'min.f64 %fd, %fd, %fd;'
probe minint-nan-f32                       ok  'min.NaN.f32 %f, %f, %f;'
probe minint-f16                           ok  'min.f16 %fh, %fh, %fh;'
probe minint-bf16x2                        ok  'min.bf16x2 %br, %br, %br;'
probe minint-relu-f32                      err 'min.relu.f32 %f, %f, %f;'
# not PTX, for the decoder of half-precision `min`
probe minint-relu-f16x2                    err 'min.relu.f16x2 %hx, %hx, %hx;'

## max: integer (9.7.1.14); examples in Tests/Instructions/MaxInt.lean

probe maxint-u16                           ok  'max.u16 %h, %h, %h;'
# the example of the section, `max.u32 d,a,b;`
probe maxint-u32                           ok  'max.u32 %r, %r, %r2;'
probe maxint-u64                           ok  'max.u64 %d, %d, %d;'
probe maxint-s16                           ok  'max.s16 %sh, %sh, %sh;'
probe maxint-s32                           ok  'max.s32 %s, %s, %s;'
# the example of the section, `max.s32 q,q,0;`: a constant
probe maxint-s32-zero                      ok  'max.s32 %s, %s, 0;'
probe maxint-s64                           ok  'max.s64 %bd, %d, %bd;'
probe maxint-u16x2                         ok  'max.u16x2 %br, %br, %br;'
probe maxint-s16x2                         ok  'max.s16x2 %br, %br, %br;'
# the example of the section, `max.relu.s16x2 t,t,u;`
probe maxint-relu-s16x2                    ok  'max.relu.s16x2 %br, %br, %br;'
probe maxint-relu-s32                      ok  'max.relu.s32 %s, %s, %s;'
# STRICTER: `.relu` after the type. The syntax of 9.7.1.14 has `max{.relu}.type2` and its
# example `max.relu.s16x2 t,t,u;`, `.relu` before the type and nowhere after it
probe maxint-s16x2-relu                    ok  'max.s16x2.relu %br, %br, %br;'
# STRICTER
probe maxint-s32-relu                      ok  'max.s32.relu %s, %s, %s;'
# the packed types of four quarter words: PTX 9.2, on sm_120f and higher in its family;
# the example of the section, `max.u8x4 p, q, r;`
TARGET=sm_120f probe maxint-u8x4           ok  'max.u8x4 %br, %br, %br;'
TARGET=sm_120f probe maxint-s8x4           ok  'max.s8x4 %br, %br, %br;'
TARGET=sm_120f probe maxint-relu-s8x4      ok  'max.relu.s8x4 %br, %br, %br;'
# STRICTER: `.relu` after the type
TARGET=sm_120f probe maxint-s8x4-relu      ok  'max.s8x4.relu %br, %br, %br;'
# TARGET: the decoder accepts them, and the feature table decides
probe maxint-u8x4-base-target              err 'max.u8x4 %br, %br, %br;'
# TARGET
probe maxint-relu-s8x4-base-target         err 'max.relu.s8x4 %br, %br, %br;'
# `.relu` goes with `.type2` only
probe maxint-relu-u16                      err 'max.relu.u16 %h, %h, %h;'
probe maxint-relu-u32                      err 'max.relu.u32 %r, %r, %r2;'
probe maxint-relu-u64                      err 'max.relu.u64 %d, %d, %d;'
probe maxint-relu-s16                      err 'max.relu.s16 %sh, %sh, %sh;'
probe maxint-relu-s64                      err 'max.relu.s64 %d, %d, %d;'
probe maxint-relu-u16x2                    err 'max.relu.u16x2 %br, %br, %br;'
probe maxint-u16x2-relu                    err 'max.u16x2.relu %br, %br, %br;'
TARGET=sm_120f probe maxint-relu-u8x4      err 'max.relu.u8x4 %br, %br, %br;'
probe maxint-u32-relu                      err 'max.u32.relu %r, %r, %r2;'
# STRICTER: the syntax has `.relu` once, before the type
probe maxint-relu-twice                    ok  'max.relu.relu.s32 %s, %s, %s;'
# STRICTER
probe maxint-relu-around                   ok  'max.relu.s32.relu %s, %s, %s;'
# STRICTER
probe maxint-relu-twice-after              ok  'max.s32.relu.relu %s, %s, %s;'
probe maxint-relu-only                     err 'max.relu %s, %s, %s;'
# STRICTER: ptxas accepts `.pred` as a modifier; the syntax has none but `.relu`
probe maxint-pred-modifier                 ok  'max.pred.u32 %r, %r, %r2;'
# STRICTER
probe maxint-pred-after                    ok  'max.s32.pred %s, %s, %s;'
probe maxint-no-type                       err 'max %r, %r, %r2;'
probe maxint-b16                           err 'max.b16 %bh, %bh, %bh;'
probe maxint-b32                           err 'max.b32 %br, %br, %br;'
probe maxint-b64                           err 'max.b64 %bd, %bd, %bd;'
probe maxint-u8                            err 'max.u8 %b, %b, %b;'
probe maxint-s8                            err 'max.s8 %b, %b, %b;'
probe maxint-pred                          err 'max.pred %p, %p, %p2;'
probe maxint-u128                          err 'max.u128 %q, %q, %q;'
probe maxint-b16x2                         err 'max.b16x2 %br, %br, %br;'
probe maxint-two-types                     err 'max.u32.s32 %r, %r, %r2;'
probe maxint-type-twice                    err 'max.u32.u32 %r, %r, %r2;'
probe maxint-sat                           err 'max.sat.s32 %s, %s, %s;'
probe maxint-ftz                           err 'max.ftz.s32 %s, %s, %s;'
probe maxint-rounded                       err 'max.rn.u32 %r, %r, %r2;'
probe maxint-cc                            err 'max.cc.u32 %r, %r, %r2;'
probe maxint-nan                           err 'max.NaN.s32 %s, %s, %s;'
probe maxint-xorsign                       err 'max.xorsign.abs.s32 %s, %s, %s;'
probe maxint-float-and-integer             err 'max.u32.f32 %r, %r, %r2;'
probe maxint-integer-and-half              err 'max.f16.s16 %sh, %sh, %sh;'
# the operands: a register of an integer or bit-size type of the size (5.2.1)
probe maxint-bits-registers                ok  'max.u32 %br, %br, %r;'
probe maxint-signed-unsigned               ok  'max.s32 %r, %r, %s;'
probe maxint-unsigned-signed-16            ok  'max.u16 %sh, %bh, %h;'
probe maxint-relu-unsigned-registers       ok  'max.relu.s32 %r, %br, %r2;'
probe maxint-narrow-source                 err 'max.u32 %r, %h, %r;'
probe maxint-wide-source                   err 'max.u32 %r, %d, %r;'
probe maxint-wide-destination              err 'max.u32 %d, %r, %r;'
probe maxint-byte-register                 err 'max.u16 %h, %b, %h;'
probe maxint-predicate-source              err 'max.u32 %r, %p, %r;'
probe maxint-float-register                err 'max.s32 %s, %f, %s;'
probe maxint-float-destination             err 'max.u32 %f, %r, %r;'
probe maxint-double-register               err 'max.s64 %d, %fd, %d;'
probe maxint-half-register                 err 'max.u16 %h, %fh, %h;'
# STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
probe maxint-half-pair-register            ok  'max.u32 %r, %hx, %r;'
# STRICTER
probe maxint-half-pair-destination         ok  'max.s32 %hx, %s, %s;'
probe maxint-constants                     ok  'max.u32 %r, 3, 5;'
probe maxint-constant-first                ok  'max.s64 %d, -7, %d;'
probe maxint-negative-constant             ok  'max.u32 %r, %r, -1;'
probe maxint-constant-too-big              ok  'max.u16 %h, %h, 70000;'
probe maxint-relu-constant                 ok  'max.relu.s32 %s, %s, -5;'
probe maxint-warp-size                     ok  'max.u32 %r, WARP_SZ, %r;'
probe maxint-float-constant                err 'max.u32 %r, %r, 1.0;'
probe maxint-single-constant               err 'max.s32 %s, %s, 0f3F800000;'
probe maxint-double-constant               err 'max.u64 %d, 0d3FF0000000000000, %d;'
probe maxint-component-source              ok  'max.u32 %r, %v.x, %v.y;'
probe maxint-component-destination         ok  'max.s32 %v.w, %s, %s;'
probe maxint-16-component                  ok  'max.u16 %vh.y, %vh.x, 7;'
probe maxint-64-component                  ok  'max.s64 %vd.x, %vd.y, %d;'
probe maxint-bucket                        err 'max.u32 _, %r, %r;'
probe maxint-special-register              err 'max.u32 %r, %r, %laneid;'
probe maxint-not-predicate                 err 'max.u32 %r, !%p, %r;'
probe maxint-two-operands                  err 'max.u32 %r, %r;'
probe maxint-four-operands                 err 'max.u32 %r, %r, %r, %r;'
probe maxint-address-operand               err 'max.u32 %r, [%r], %r;'
probe maxint-vector-operand                err 'max.u32 %r, {%r, %r2}, %r;'
probe maxint-vector-register               err 'max.u32 %w, %w, %w;'
probe maxint-variable                      err 'max.u64 %d, %d, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe maxint-variable-offset               ok  'max.u64 %d, %d, g+4;'
# STRICTER
probe maxint-variable-offset-32            ok  'max.u32 %r, g+4, %r;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe maxint-function                      ok  'max.u64 %d, inc, %d;'
# STRICTER
probe maxint-kernel                        ok  'max.u32 %r, %r, k;'
# the packed types: "operands d, a and b have type .b32", registers
probe maxint-packed-u32-register           err 'max.u16x2 %r, %r, %r2;'
probe maxint-packed-s32-register           err 'max.s16x2 %s, %s, %s;'
probe maxint-packed-u32-destination        err 'max.u16x2 %r, %br, %br;'
probe maxint-packed-u32-source             err 'max.relu.s16x2 %br, %br, %s;'
probe maxint-packed-float-register         err 'max.u16x2 %br, %f, %br;'
probe maxint-packed-narrow                 err 'max.s16x2 %br, %bh, %br;'
probe maxint-packed-wide                   err 'max.u16x2 %br, %bd, %br;'
# a packed type takes no constant
probe maxint-packed-constant               err 'max.u16x2 %br, %br, 1;'
probe maxint-packed-two-constants          err 'max.s16x2 %br, 1, 2;'
probe maxint-packed-relu-constant          err 'max.relu.s16x2 %br, -1, %br;'
probe maxint-packed-warp-size              err 'max.s16x2 %br, %br, WARP_SZ;'
TARGET=sm_120f probe maxint-packed-8-constant err 'max.u8x4 %br, %br, 1;'
probe maxint-packed-component              ok  'max.s16x2 %vb.x, %vb.y, %br;'
probe maxint-packed-integer-component      err 'max.u16x2 %br, %v.x, %br;'
probe maxint-packed-bucket                 err 'max.u16x2 _, %br, %br;'
probe maxint-packed-special-register       err 'max.u16x2 %br, %laneid, %br;'
# STRICTER: `.f16x2` registers where the spec has `.b32`
probe maxint-packed-half-pair              ok  'max.u16x2 %hx, %hx, %hx;'
# STRICTER
probe maxint-packed-half-pair-source       ok  'max.relu.s16x2 %br, %hx, %br;'
# STRICTER
TARGET=sm_120f probe maxint-packed-8-half-pair ok 'max.s8x4 %br, %br, %hx;'
probe maxint-guard                         ok  '@%p max.u32 %r, %r, 3;'
probe maxint-guard-u16                     ok  '@%p max.u16 %h, %h, %h;'
probe maxint-guard-negated                 ok  '@!%p max.relu.s32 %s, %s, %s;'
probe maxint-guard-packed                  ok  '@%p max.s16x2 %br, %br, %br;'
probe maxint-guard-component-source        ok  '@%p max.s32 %s, %v.x, %s;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/max.py`).
probe maxint-guard-component               ok  '@%p max.u32 %v.y, %r, %r2;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe maxint-guard-first-component         ok  '@%p max.s32 %v.x, %s, %s;'
# DEVICE: D1
probe maxint-guard-packed-component        ok  '@!%p max.relu.s16x2 %vb.y, %br, %br;'
# DEVICE: D1
probe maxint-guard-64-component            ok  '@%p max.u64 %vd.y, %d, %d;'
# the operands and `.relu` are checked before the guard
probe maxint-guard-not-ptx                 err '@%p max.u32 %v.y, %f, %r;'
probe maxint-guard-relu-not-ptx            err '@%p max.relu.u32 %v.y, %r, %r;'
# STRICTER: `.relu` after the type is refused under a guard too
probe maxint-guard-relu-after               ok  '@%p max.s32.relu %s, %s, %s;'
# the other instructions with the opcode: floating point (9.7.3.12), half precision
# (9.7.4.8). Floating-point `max` is defined (`MaxFloat.lean`), and half-precision `max`
# (`MaxHalf.lean`)
probe maxint-f32                           ok  'max.f32 %f, %f, %f;'
probe maxint-f64                           ok  'max.f64 %fd, %fd, %fd;'
probe maxint-nan-f32                       ok  'max.NaN.f32 %f, %f, %f;'
probe maxint-f16                           ok  'max.f16 %fh, %fh, %fh;'
probe maxint-bf16x2                        ok  'max.bf16x2 %br, %br, %br;'
probe maxint-relu-f32                      err 'max.relu.f32 %f, %f, %f;'
# not PTX, for the decoder of half-precision `max`
probe maxint-relu-f16x2                    err 'max.relu.f16x2 %hx, %hx, %hx;'

## min, floating point (9.7.3.11); examples in Tests/Instructions/MinFloat.lean

# the forms of the section, and its examples `min.f64 a,b,c;`, `min.NaN.f32 f0,f1,f2;`
# and `min.xorsign.abs.f32 Rd, Ra, Rb;` (`@p min.ftz.f32 z,z,x;` is minf-example-guard)
probe minf-f32                             ok  'min.f32 %f, %f, %f;'
probe minf-ftz                             ok  'min.ftz.f32 %f, %f, %f;'
probe minf-nan                             ok  'min.NaN.f32 %f, %f, %f;'
probe minf-ftz-nan                         ok  'min.ftz.NaN.f32 %f, %f, %f;'
probe minf-xorsign-abs                     ok  'min.xorsign.abs.f32 %f, %f, %f;'
probe minf-ftz-xorsign-abs                 ok  'min.ftz.xorsign.abs.f32 %f, %f, %f;'
probe minf-nan-xorsign-abs                 ok  'min.NaN.xorsign.abs.f32 %f, %f, %f;'
probe minf-all                             ok  'min.ftz.NaN.xorsign.abs.f32 %f, %f, %f;'
probe minf-three                           ok  'min.f32 %f, %f, %f, %f;'
probe minf-three-abs                       ok  'min.abs.f32 %f, %f, %f, %f;'
probe minf-three-nan                       ok  'min.NaN.f32 %f, %f, %f, %f;'
probe minf-three-all                       ok  'min.ftz.NaN.abs.f32 %f, %f, %f, %f;'
probe minf-f64                             ok  'min.f64 %fd, %fd, %fd;'
# modifiers that do not go together, or not with the type
probe minf-abs-two                         err 'min.abs.f32 %f, %f, %f;'
probe minf-ftz-abs-two                     err 'min.ftz.abs.f32 %f, %f, %f;'
probe minf-xorsign-alone                   err 'min.xorsign.f32 %f, %f, %f;'
probe minf-three-xorsign                   err 'min.xorsign.abs.f32 %f, %f, %f, %f;'
probe minf-f64-ftz                         err 'min.ftz.f64 %fd, %fd, %fd;'
probe minf-f64-nan                         err 'min.NaN.f64 %fd, %fd, %fd;'
probe minf-f64-abs                         err 'min.xorsign.abs.f64 %fd, %fd, %fd;'
probe minf-f64-three                       err 'min.f64 %fd, %fd, %fd, %fd;'
probe minf-ftz-twice                       err 'min.ftz.ftz.f32 %f, %f, %f;'
probe minf-abs-twice                       err 'min.xorsign.abs.abs.f32 %f, %f, %f;'
probe minf-xorsign-twice                   err 'min.xorsign.xorsign.abs.f32 %f, %f, %f;'
probe minf-nan-lower-case                  err 'min.nan.f32 %f, %f, %f;'
probe minf-rounding                        err 'min.rn.f32 %f, %f, %f;'
probe minf-sat                             err 'min.sat.f32 %f, %f, %f;'
probe minf-cc                              err 'min.cc.f32 %f, %f, %f;'
probe minf-two-types                       err 'min.f32.f64 %f, %f, %f;'
probe minf-half-and-single                 err 'min.f16.f32 %f, %f, %f;'
# operands
probe minf-bits-register                   ok  'min.f32 %br, %br, %br;'
probe minf-f64-bits-register               ok  'min.f64 %fd, %bd, %fd;'
probe minf-constant                        ok  'min.f32 %f, %f, 0f3f800000;'
probe minf-decimal-constant                ok  'min.f32 %f, %f, 1.5;'
probe minf-double-constant                 ok  'min.f32 %f, %f, 0d3ff8000000000000;'
probe minf-constants                       ok  'min.f32 %f, 1.5, 2.5, 0f3f800000;'
probe minf-three-constant                  ok  'min.f32 %f, %f, %f, 1.5;'
probe minf-f64-decimal-constant            ok  'min.f64 %fd, %fd, 1.5;'
probe minf-f64-double-constant             ok  'min.f64 %fd, %fd, 0d3ff0000000000000;'
probe minf-integer-constant                err 'min.f32 %f, %f, 1;'
probe minf-f64-integer-constant            err 'min.f64 %fd, %fd, 1;'
probe minf-component-source                ok  'min.f32 %f, %vb.x, %vb.y;'
probe minf-components                      ok  'min.f32 %vf.y, %vf.x, %vf.z, %vf.w;'
probe minf-component-destination           ok  'min.NaN.f32 %vb.y, %f, %f;'
probe minf-integer-register                err 'min.f32 %r, %r, %r;'
probe minf-double-register                 err 'min.f32 %f, %fd, %f;'
probe minf-half-register                   err 'min.f32 %f, %fh, %f;'
probe minf-three-double-register           err 'min.f32 %f, %f, %f, %fd;'
probe minf-f64-u64-register                err 'min.f64 %fd, %fd, %d;'
probe minf-predicate                       err 'min.f32 %f, %f, %p;'
probe minf-not-predicate                   err 'min.f32 %f, %f, !%p;'
probe minf-special-register                err 'min.f32 %f, %f, %laneid;'
probe minf-variable                        err 'min.f32 %f, %f, g;'
probe minf-variable-offset                 err 'min.f32 %f, %f, g+4;'
probe minf-bucket                          err 'min.f32 _, %f, %f;'
probe minf-two-operands                    err 'min.f32 %f, %f;'
probe minf-five-operands                   err 'min.f32 %f, %f, %f, %f, %f;'
# guards
probe minf-guard                           ok  '@%p min.f32 %f, %f, %f;'
probe minf-three-guard                     ok  '@!%p min.abs.f32 %f, %f, %f, %f;'
# the first example of the section, `@p min.ftz.f32 z,z,x;`: a guard, and the destination the first source
probe minf-example-guard                   ok  '@%p min.ftz.f32 %f, %f, %f;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/min-float.py`).
probe minf-guard-component                 ok  '@%p min.f32 %vf.y, %f, %f;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
probe minf-guard-first-component           ok  '@!%p min.NaN.f32 %vb.x, %f, %f;'
# DEVICE: D1
probe minf-f64-guard-component             ok  '@%p min.f64 %vd.y, %fd, %fd;'
# DEVICE: D1
probe minf-three-guard-component           ok  '@%p min.ftz.abs.f32 %vf.w, %f, %f, %f;'
# the operands are checked before the guard
probe minf-guard-not-ptx                   err '@%p min.f32 %vf.y, %f, %r;'
# STRICTER: the modifiers in another order than the syntax's, `.ftz`, `.NaN`, `.xorsign`, `.abs`, the type
probe minf-nan-before-ftz                  ok  'min.NaN.ftz.f32 %f, %f, %f;'
# STRICTER
probe minf-abs-before-xorsign              ok  'min.abs.xorsign.f32 %f, %f, %f;'
# STRICTER
probe minf-xorsign-abs-before-nan          ok  'min.xorsign.abs.NaN.f32 %f, %f, %f;'
# STRICTER: ptxas takes `.NaN` between `.xorsign` and `.abs`
probe minf-nan-between                     ok  'min.xorsign.NaN.abs.f32 %f, %f, %f;'
# STRICTER
probe minf-ftz-after-type                  ok  'min.f32.ftz %f, %f, %f;'
# STRICTER
probe minf-nan-after-type                  ok  'min.f32.NaN %f, %f, %f;'
# STRICTER
probe minf-three-abs-after-type            ok  'min.f32.abs %f, %f, %f, %f;'
# STRICTER
probe minf-three-abs-before-ftz            ok  'min.abs.ftz.f32 %f, %f, %f, %f;'
# STRICTER: `.NaN` twice; the syntax has it once
probe minf-nan-twice                       ok  'min.NaN.NaN.f32 %f, %f, %f;'
# STRICTER: `.pred` is no modifier of the section
probe minf-pred-modifier                   ok  'min.pred.f32 %f, %f, %f;'
# STRICTER: a single-precision constant in `min.f64`; the device reads its 32 bits extended with zeros (`scripts/probes/min-float.py`)
probe minf-single-constant-f64             ok  'min.f64 %fd, %fd, 0f3f800000;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe minf-function                        ok  'min.f32 %f, %f, inc;'
# STRICTER: the same with the kernel and `.f64`
probe minf-kernel                          ok  'min.f64 %fd, k, %fd;'

## min: half precision (9.7.4.7); examples in Tests/Instructions/MinHalf.lean

# the 24 forms of the section; its examples are `min.ftz.f16 h0,h1,h2;`, `min.f16x2 b0,b1,b2;`, `min.NaN.f16x2 b0,b1,b2;`, `min.bf16 h0, h1, h2;`, `min.NaN.bf16x2 b0, b1, b2;`, `min.xorsign.abs.bf16 Rd, Ra, Rb;`
probeh minh-f16                             ok  'min.f16 %fh, %fh, %fh;'
probeh minh-xorsign-abs-f16                 ok  'min.xorsign.abs.f16 %fh, %fh, %fh;'
probeh minh-nan-f16                         ok  'min.NaN.f16 %fh, %fh, %fh;'
probeh minh-nan-xorsign-abs-f16             ok  'min.NaN.xorsign.abs.f16 %fh, %fh, %fh;'
probeh minh-ftz-f16                         ok  'min.ftz.f16 %fh, %fh, %fh;'
probeh minh-ftz-xorsign-abs-f16             ok  'min.ftz.xorsign.abs.f16 %fh, %fh, %fh;'
probeh minh-ftz-nan-f16                     ok  'min.ftz.NaN.f16 %fh, %fh, %fh;'
probeh minh-ftz-nan-xorsign-abs-f16         ok  'min.ftz.NaN.xorsign.abs.f16 %fh, %fh, %fh;'
probeh minh-f16x2                           ok  'min.f16x2 %br, %br, %br;'
probeh minh-xorsign-abs-f16x2               ok  'min.xorsign.abs.f16x2 %br, %br, %br;'
probeh minh-nan-f16x2                       ok  'min.NaN.f16x2 %br, %br, %br;'
probeh minh-nan-xorsign-abs-f16x2           ok  'min.NaN.xorsign.abs.f16x2 %br, %br, %br;'
probeh minh-ftz-f16x2                       ok  'min.ftz.f16x2 %br, %br, %br;'
probeh minh-ftz-xorsign-abs-f16x2           ok  'min.ftz.xorsign.abs.f16x2 %br, %br, %br;'
probeh minh-ftz-nan-f16x2                   ok  'min.ftz.NaN.f16x2 %br, %br, %br;'
probeh minh-ftz-nan-xorsign-abs-f16x2       ok  'min.ftz.NaN.xorsign.abs.f16x2 %br, %br, %br;'
probeh minh-bf16                            ok  'min.bf16 %bh, %bh, %bh;'
probeh minh-xorsign-abs-bf16                ok  'min.xorsign.abs.bf16 %bh, %bh, %bh;'
probeh minh-nan-bf16                        ok  'min.NaN.bf16 %bh, %bh, %bh;'
probeh minh-nan-xorsign-abs-bf16            ok  'min.NaN.xorsign.abs.bf16 %bh, %bh, %bh;'
probeh minh-bf16x2                          ok  'min.bf16x2 %br, %br, %br;'
probeh minh-xorsign-abs-bf16x2              ok  'min.xorsign.abs.bf16x2 %br, %br, %br;'
probeh minh-nan-bf16x2                      ok  'min.NaN.bf16x2 %br, %br, %br;'
probeh minh-nan-xorsign-abs-bf16x2          ok  'min.NaN.xorsign.abs.bf16x2 %br, %br, %br;'
# "For .f16x2 instruction type, operands d and a have .f16x2 or .b32 type"; read for b as well, which `ptxas` does
probeh minh-f16x2-register                  ok  'min.NaN.f16x2 %hx, %hx, %hx;'
# `ptxas`: "Arguments mismatch for instruction 'min'"; the syntax has no `.ftz` with `.bf16`
probeh minh-ftz-bf16                        err 'min.ftz.bf16 %bh, %bh, %bh;'
probeh minh-ftz-bf16x2                      err 'min.ftz.bf16x2 %br, %br, %br;'
# `ptxas`: "Modifier '.xorsign' requires modifier '.abs'"
probeh minh-xorsign-alone                   err 'min.xorsign.f16 %fh, %fh, %fh;'
# `ptxas`: "Modifier '.abs' requires modifier '.xorsign'"
probeh minh-abs-alone                       err 'min.abs.bf16 %bh, %bh, %bh;'
# `ptxas`: "Duplicate .ftz modifier"
probeh minh-ftz-twice                       err 'min.ftz.ftz.f16 %fh, %fh, %fh;'
# `ptxas`: "Multiple .xorsign modifiers specified"
probeh minh-xorsign-twice                   err 'min.xorsign.xorsign.abs.f16x2 %br, %br, %br;'
probeh minh-abs-twice                       err 'min.xorsign.abs.abs.bf16 %bh, %bh, %bh;'
# STRICTER: the syntax has {.NaN}, once
probeh minh-nan-twice                       ok  'min.NaN.NaN.f16 %fh, %fh, %fh;'
# STRICTER: the order of the syntax, {.ftz}{.NaN}{.xorsign.abs}.type
probeh minh-nan-before-ftz                  ok  'min.NaN.ftz.f16 %fh, %fh, %fh;'
# STRICTER
probeh minh-abs-before-xorsign              ok  'min.abs.xorsign.f16 %fh, %fh, %fh;'
# STRICTER
probeh minh-xorsign-abs-before-nan          ok  'min.xorsign.abs.NaN.bf16x2 %br, %br, %br;'
# STRICTER
probeh minh-nan-between                     ok  'min.xorsign.NaN.abs.f16 %fh, %fh, %fh;'
# STRICTER
probeh minh-ftz-after-type                  ok  'min.f16.ftz %fh, %fh, %fh;'
# STRICTER
probeh minh-nan-after-type                  ok  'min.f16x2.NaN %br, %br, %br;'
# STRICTER
probeh minh-xorsign-abs-after-type          ok  'min.bf16.xorsign.abs %bh, %bh, %bh;'
# `ptxas`: "Illegal rounding modifier for instruction 'min'"
probeh minh-rounded                         err 'min.rn.f16 %fh, %fh, %fh;'
# `ptxas`: "Illegal modifier '.sat' for instruction 'min'"
probeh minh-sat                             err 'min.sat.f16 %fh, %fh, %fh;'
probeh minh-cc                              err 'min.cc.f16 %fh, %fh, %fh;'
# `ptxas`: "Unexpected instruction types specified for 'min'"
probeh minh-relu                            err 'min.relu.f16 %fh, %fh, %fh;'
probeh minh-relu-bf16x2                     err 'min.relu.bf16x2 %br, %br, %br;'
# STRICTER: the syntax has no modifier but .ftz, .NaN, .xorsign and .abs
probeh minh-pred-modifier                   ok  'min.pred.f16 %fh, %fh, %fh;'
# STRICTER
probeh minh-pred-after                      ok  'min.f16.pred %fh, %fh, %fh;'
# `ptxas`: "Unexpected instruction types specified for 'min'"
probeh minh-type-twice                      err 'min.f16.f16 %fh, %fh, %fh;'
probeh minh-two-types                       err 'min.f16.bf16 %fh, %fh, %fh;'
# STRICTER: the name of the kernel as a source; the operands of 9.7.4.7 are registers (6.4.4)
probeh minh-kernel                          ok  'min.f16 %fh, %fh, k;'
# STRICTER: the name of a device function as a source
probeh minh-function                        ok  'min.bf16 %bh, inc, %bh;'
# `ptxas` takes no constant for any of the four types: "Arguments mismatch for instruction 'min'"
probeh minh-f16-hex-constant                err 'min.f16 %fh, %fh, 0x3c00;'
probeh minh-f16-single-constant             err 'min.f16 %fh, %fh, 0f3f800000;'
probeh minh-f16-decimal-constant            err 'min.f16 %fh, %fh, 1.0;'
probeh minh-f16x2-hex-constant              err 'min.f16x2 %br, %br, 0x3c003c00;'
probeh minh-f16x2-single-constant           err 'min.f16x2 %br, %br, 0f3f800000;'
probeh minh-f16x2-decimal-constant          err 'min.f16x2 %br, %br, 1.0;'
probeh minh-bf16-hex-constant               err 'min.bf16 %bh, %bh, 0x3f80;'
probeh minh-bf16-single-constant            err 'min.bf16 %bh, %bh, 0f3f800000;'
probeh minh-bf16-decimal-constant           err 'min.bf16 %bh, %bh, 1.0;'
probeh minh-bf16x2-hex-constant             err 'min.bf16x2 %br, %br, 0x3f803f80;'
probeh minh-bf16x2-single-constant          err 'min.bf16x2 %br, %br, 0f3f800000;'
probeh minh-bf16x2-decimal-constant         err 'min.bf16x2 %br, %br, 1.0;'
probeh minh-constant-first-source           err 'min.f16 %fh, 0x3c00, %fh;'
# `ptxas`: "Result discard mode is not allowed for instruction 'min'"
probeh minh-bucket                          err 'min.f16 _, %fh, %fh;'
# special registers are read by `mov` or `cvt` (chapter 10)
probeh minh-special-register                err 'min.f16x2 %br, %br, %laneid;'
probeh minh-two-operands                    err 'min.f16 %fh, %fh;'
# three sources are of single-precision `min` (9.7.3.11) only
probeh minh-four-operands                   err 'min.f16 %fh, %fh, %fh, %fh;'
probeh minh-pred-not                        err 'min.f16 %fh, %fh, !%p;'
probeh minh-same-register                   ok  'min.ftz.NaN.f16 %fh, %fh, %fh;'
probeh minh-component-a                     ok  'min.xorsign.abs.f16 %fh, %vh.y, %fh;'
probeh minh-component-b                     ok  'min.NaN.f16x2 %br, %br, %vb.y;'
probeh minh-component-destination           ok  'min.ftz.f16x2 %vb.y, %br, %br;'
probeh minh-bf16-components                 ok  'min.bf16 %vh.x, %vh.y, %vh.x;'
probeh minh-guard                           ok  '@%p min.ftz.NaN.f16 %fh, %fh, %fh;'
probeh minh-guard-negated                   ok  '@!%p min.xorsign.abs.bf16x2 %br, %br, %br;'
probeh minh-guard-component-source          ok  '@%p min.bf16x2 %br, %br, %vb.y;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/min-half.py`)
probeh minh-guard-component                 ok  '@%p min.f16 %vh.y, %fh, %fh;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others
probeh minh-guard-first-component           ok  '@!%p min.NaN.f16x2 %vb.x, %br, %br;'
# DEVICE: D1
probeh minh-guard-bf16-component            ok  '@%p min.xorsign.abs.bf16 %vh.y, %bh, %bh;'
# the modifiers and the operands are checked before the guard
probeh minh-guard-not-ptx                   err '@%p min.ftz.bf16 %vh.y, %bh, %bh;'
# the matrix: a register declared `.f16`, `.b16`, `.u16`, `.b32`, `.f16x2`, `.b64`, and a component of a `.v2` register of `.f16`, `.b16`, `.b32`, `.f16x2`, `.b64`, `.u32`, against the four types, as the destination, as `a` and as `b`; the section lists `.f16`/`.b16` for `.f16`, `.f16x2`/`.b32` for `.f16x2`, `.b16` for `.bf16`, `.b32` for `.bf16x2`
probeh minh-m-f16-f16-dst                   ok  'min.f16 %fh, %fh, %fh;'
probeh minh-m-f16-f16-a                     ok  'min.f16 %fh, %fh, %fh;'
probeh minh-m-f16-f16-b                     ok  'min.f16 %fh, %fh, %fh;'
probeh minh-m-f16-b16-dst                   ok  'min.f16 %bh, %fh, %fh;'
probeh minh-m-f16-b16-a                     ok  'min.f16 %fh, %bh, %fh;'
probeh minh-m-f16-b16-b                     ok  'min.f16 %fh, %fh, %bh;'
probeh minh-m-f16-u16-dst                   err 'min.f16 %h, %fh, %fh;'
probeh minh-m-f16-u16-a                     err 'min.f16 %fh, %h, %fh;'
probeh minh-m-f16-u16-b                     err 'min.f16 %fh, %fh, %h;'
probeh minh-m-f16-b32-dst                   err 'min.f16 %br, %fh, %fh;'
probeh minh-m-f16-b32-a                     err 'min.f16 %fh, %br, %fh;'
probeh minh-m-f16-b32-b                     err 'min.f16 %fh, %fh, %br;'
probeh minh-m-f16-f16x2-dst                 err 'min.f16 %hx, %fh, %fh;'
probeh minh-m-f16-f16x2-a                   err 'min.f16 %fh, %hx, %fh;'
probeh minh-m-f16-f16x2-b                   err 'min.f16 %fh, %fh, %hx;'
probeh minh-m-f16-b64-dst                   err 'min.f16 %bd, %fh, %fh;'
probeh minh-m-f16-b64-a                     err 'min.f16 %fh, %bd, %fh;'
probeh minh-m-f16-b64-b                     err 'min.f16 %fh, %fh, %bd;'
probeh minh-m-f16-vf16-dst                  ok  'min.f16 %vfh.y, %fh, %fh;'
probeh minh-m-f16-vf16-a                    ok  'min.f16 %fh, %vfh.y, %fh;'
probeh minh-m-f16-vf16-b                    ok  'min.f16 %fh, %fh, %vfh.y;'
probeh minh-m-f16-vb16-dst                  ok  'min.f16 %vh.y, %fh, %fh;'
probeh minh-m-f16-vb16-a                    ok  'min.f16 %fh, %vh.y, %fh;'
probeh minh-m-f16-vb16-b                    ok  'min.f16 %fh, %fh, %vh.y;'
probeh minh-m-f16-vb32-dst                  err 'min.f16 %vb.y, %fh, %fh;'
probeh minh-m-f16-vb32-a                    err 'min.f16 %fh, %vb.y, %fh;'
probeh minh-m-f16-vb32-b                    err 'min.f16 %fh, %fh, %vb.y;'
probeh minh-m-f16-vf16x2-dst                err 'min.f16 %vhx.y, %fh, %fh;'
probeh minh-m-f16-vf16x2-a                  err 'min.f16 %fh, %vhx.y, %fh;'
probeh minh-m-f16-vf16x2-b                  err 'min.f16 %fh, %fh, %vhx.y;'
probeh minh-m-f16-vb64-dst                  err 'min.f16 %vd.y, %fh, %fh;'
probeh minh-m-f16-vb64-a                    err 'min.f16 %fh, %vd.y, %fh;'
probeh minh-m-f16-vb64-b                    err 'min.f16 %fh, %fh, %vd.y;'
probeh minh-m-f16-vu32-dst                  err 'min.f16 %w.y, %fh, %fh;'
probeh minh-m-f16-vu32-a                    err 'min.f16 %fh, %w.y, %fh;'
probeh minh-m-f16-vu32-b                    err 'min.f16 %fh, %fh, %w.y;'
probeh minh-m-f16x2-f16-dst                 err 'min.f16x2 %fh, %br, %br;'
probeh minh-m-f16x2-f16-a                   err 'min.f16x2 %br, %fh, %br;'
probeh minh-m-f16x2-f16-b                   err 'min.f16x2 %br, %br, %fh;'
probeh minh-m-f16x2-b16-dst                 err 'min.f16x2 %bh, %br, %br;'
probeh minh-m-f16x2-b16-a                   err 'min.f16x2 %br, %bh, %br;'
probeh minh-m-f16x2-b16-b                   err 'min.f16x2 %br, %br, %bh;'
probeh minh-m-f16x2-u16-dst                 err 'min.f16x2 %h, %br, %br;'
probeh minh-m-f16x2-u16-a                   err 'min.f16x2 %br, %h, %br;'
probeh minh-m-f16x2-u16-b                   err 'min.f16x2 %br, %br, %h;'
probeh minh-m-f16x2-b32-dst                 ok  'min.f16x2 %br, %br, %br;'
probeh minh-m-f16x2-b32-a                   ok  'min.f16x2 %br, %br, %br;'
probeh minh-m-f16x2-b32-b                   ok  'min.f16x2 %br, %br, %br;'
probeh minh-m-f16x2-f16x2-dst               ok  'min.f16x2 %hx, %br, %br;'
probeh minh-m-f16x2-f16x2-a                 ok  'min.f16x2 %br, %hx, %br;'
probeh minh-m-f16x2-f16x2-b                 ok  'min.f16x2 %br, %br, %hx;'
probeh minh-m-f16x2-b64-dst                 err 'min.f16x2 %bd, %br, %br;'
probeh minh-m-f16x2-b64-a                   err 'min.f16x2 %br, %bd, %br;'
probeh minh-m-f16x2-b64-b                   err 'min.f16x2 %br, %br, %bd;'
probeh minh-m-f16x2-vf16-dst                err 'min.f16x2 %vfh.y, %br, %br;'
probeh minh-m-f16x2-vf16-a                  err 'min.f16x2 %br, %vfh.y, %br;'
probeh minh-m-f16x2-vf16-b                  err 'min.f16x2 %br, %br, %vfh.y;'
probeh minh-m-f16x2-vb16-dst                err 'min.f16x2 %vh.y, %br, %br;'
probeh minh-m-f16x2-vb16-a                  err 'min.f16x2 %br, %vh.y, %br;'
probeh minh-m-f16x2-vb16-b                  err 'min.f16x2 %br, %br, %vh.y;'
probeh minh-m-f16x2-vb32-dst                ok  'min.f16x2 %vb.y, %br, %br;'
probeh minh-m-f16x2-vb32-a                  ok  'min.f16x2 %br, %vb.y, %br;'
probeh minh-m-f16x2-vb32-b                  ok  'min.f16x2 %br, %br, %vb.y;'
probeh minh-m-f16x2-vf16x2-dst              ok  'min.f16x2 %vhx.y, %br, %br;'
probeh minh-m-f16x2-vf16x2-a                ok  'min.f16x2 %br, %vhx.y, %br;'
probeh minh-m-f16x2-vf16x2-b                ok  'min.f16x2 %br, %br, %vhx.y;'
probeh minh-m-f16x2-vb64-dst                err 'min.f16x2 %vd.y, %br, %br;'
probeh minh-m-f16x2-vb64-a                  err 'min.f16x2 %br, %vd.y, %br;'
probeh minh-m-f16x2-vb64-b                  err 'min.f16x2 %br, %br, %vd.y;'
probeh minh-m-f16x2-vu32-dst                err 'min.f16x2 %w.y, %br, %br;'
probeh minh-m-f16x2-vu32-a                  err 'min.f16x2 %br, %w.y, %br;'
probeh minh-m-f16x2-vu32-b                  err 'min.f16x2 %br, %br, %w.y;'
probeh minh-m-bf16-f16-dst                  err 'min.bf16 %fh, %bh, %bh;'
probeh minh-m-bf16-f16-a                    err 'min.bf16 %bh, %fh, %bh;'
probeh minh-m-bf16-f16-b                    err 'min.bf16 %bh, %bh, %fh;'
probeh minh-m-bf16-b16-dst                  ok  'min.bf16 %bh, %bh, %bh;'
probeh minh-m-bf16-b16-a                    ok  'min.bf16 %bh, %bh, %bh;'
probeh minh-m-bf16-b16-b                    ok  'min.bf16 %bh, %bh, %bh;'
probeh minh-m-bf16-u16-dst                  err 'min.bf16 %h, %bh, %bh;'
probeh minh-m-bf16-u16-a                    err 'min.bf16 %bh, %h, %bh;'
probeh minh-m-bf16-u16-b                    err 'min.bf16 %bh, %bh, %h;'
probeh minh-m-bf16-b32-dst                  err 'min.bf16 %br, %bh, %bh;'
probeh minh-m-bf16-b32-a                    err 'min.bf16 %bh, %br, %bh;'
probeh minh-m-bf16-b32-b                    err 'min.bf16 %bh, %bh, %br;'
probeh minh-m-bf16-f16x2-dst                err 'min.bf16 %hx, %bh, %bh;'
probeh minh-m-bf16-f16x2-a                  err 'min.bf16 %bh, %hx, %bh;'
probeh minh-m-bf16-f16x2-b                  err 'min.bf16 %bh, %bh, %hx;'
probeh minh-m-bf16-b64-dst                  err 'min.bf16 %bd, %bh, %bh;'
probeh minh-m-bf16-b64-a                    err 'min.bf16 %bh, %bd, %bh;'
probeh minh-m-bf16-b64-b                    err 'min.bf16 %bh, %bh, %bd;'
probeh minh-m-bf16-vf16-dst                 err 'min.bf16 %vfh.y, %bh, %bh;'
probeh minh-m-bf16-vf16-a                   err 'min.bf16 %bh, %vfh.y, %bh;'
probeh minh-m-bf16-vf16-b                   err 'min.bf16 %bh, %bh, %vfh.y;'
probeh minh-m-bf16-vb16-dst                 ok  'min.bf16 %vh.y, %bh, %bh;'
probeh minh-m-bf16-vb16-a                   ok  'min.bf16 %bh, %vh.y, %bh;'
probeh minh-m-bf16-vb16-b                   ok  'min.bf16 %bh, %bh, %vh.y;'
probeh minh-m-bf16-vb32-dst                 err 'min.bf16 %vb.y, %bh, %bh;'
probeh minh-m-bf16-vb32-a                   err 'min.bf16 %bh, %vb.y, %bh;'
probeh minh-m-bf16-vb32-b                   err 'min.bf16 %bh, %bh, %vb.y;'
probeh minh-m-bf16-vf16x2-dst               err 'min.bf16 %vhx.y, %bh, %bh;'
probeh minh-m-bf16-vf16x2-a                 err 'min.bf16 %bh, %vhx.y, %bh;'
probeh minh-m-bf16-vf16x2-b                 err 'min.bf16 %bh, %bh, %vhx.y;'
probeh minh-m-bf16-vb64-dst                 err 'min.bf16 %vd.y, %bh, %bh;'
probeh minh-m-bf16-vb64-a                   err 'min.bf16 %bh, %vd.y, %bh;'
probeh minh-m-bf16-vb64-b                   err 'min.bf16 %bh, %bh, %vd.y;'
probeh minh-m-bf16-vu32-dst                 err 'min.bf16 %w.y, %bh, %bh;'
probeh minh-m-bf16-vu32-a                   err 'min.bf16 %bh, %w.y, %bh;'
probeh minh-m-bf16-vu32-b                   err 'min.bf16 %bh, %bh, %w.y;'
probeh minh-m-bf16x2-f16-dst                err 'min.bf16x2 %fh, %br, %br;'
probeh minh-m-bf16x2-f16-a                  err 'min.bf16x2 %br, %fh, %br;'
probeh minh-m-bf16x2-f16-b                  err 'min.bf16x2 %br, %br, %fh;'
probeh minh-m-bf16x2-b16-dst                err 'min.bf16x2 %bh, %br, %br;'
probeh minh-m-bf16x2-b16-a                  err 'min.bf16x2 %br, %bh, %br;'
probeh minh-m-bf16x2-b16-b                  err 'min.bf16x2 %br, %br, %bh;'
probeh minh-m-bf16x2-u16-dst                err 'min.bf16x2 %h, %br, %br;'
probeh minh-m-bf16x2-u16-a                  err 'min.bf16x2 %br, %h, %br;'
probeh minh-m-bf16x2-u16-b                  err 'min.bf16x2 %br, %br, %h;'
probeh minh-m-bf16x2-b32-dst                ok  'min.bf16x2 %br, %br, %br;'
probeh minh-m-bf16x2-b32-a                  ok  'min.bf16x2 %br, %br, %br;'
probeh minh-m-bf16x2-b32-b                  ok  'min.bf16x2 %br, %br, %br;'
probeh minh-m-bf16x2-f16x2-dst              err 'min.bf16x2 %hx, %br, %br;'
probeh minh-m-bf16x2-f16x2-a                err 'min.bf16x2 %br, %hx, %br;'
probeh minh-m-bf16x2-f16x2-b                err 'min.bf16x2 %br, %br, %hx;'
probeh minh-m-bf16x2-b64-dst                err 'min.bf16x2 %bd, %br, %br;'
probeh minh-m-bf16x2-b64-a                  err 'min.bf16x2 %br, %bd, %br;'
probeh minh-m-bf16x2-b64-b                  err 'min.bf16x2 %br, %br, %bd;'
probeh minh-m-bf16x2-vf16-dst               err 'min.bf16x2 %vfh.y, %br, %br;'
probeh minh-m-bf16x2-vf16-a                 err 'min.bf16x2 %br, %vfh.y, %br;'
probeh minh-m-bf16x2-vf16-b                 err 'min.bf16x2 %br, %br, %vfh.y;'
probeh minh-m-bf16x2-vb16-dst               err 'min.bf16x2 %vh.y, %br, %br;'
probeh minh-m-bf16x2-vb16-a                 err 'min.bf16x2 %br, %vh.y, %br;'
probeh minh-m-bf16x2-vb16-b                 err 'min.bf16x2 %br, %br, %vh.y;'
probeh minh-m-bf16x2-vb32-dst               ok  'min.bf16x2 %vb.y, %br, %br;'
probeh minh-m-bf16x2-vb32-a                 ok  'min.bf16x2 %br, %vb.y, %br;'
probeh minh-m-bf16x2-vb32-b                 ok  'min.bf16x2 %br, %br, %vb.y;'
probeh minh-m-bf16x2-vf16x2-dst             err 'min.bf16x2 %vhx.y, %br, %br;'
probeh minh-m-bf16x2-vf16x2-a               err 'min.bf16x2 %br, %vhx.y, %br;'
probeh minh-m-bf16x2-vf16x2-b               err 'min.bf16x2 %br, %br, %vhx.y;'
probeh minh-m-bf16x2-vb64-dst               err 'min.bf16x2 %vd.y, %br, %br;'
probeh minh-m-bf16x2-vb64-a                 err 'min.bf16x2 %br, %vd.y, %br;'
probeh minh-m-bf16x2-vb64-b                 err 'min.bf16x2 %br, %br, %vd.y;'
probeh minh-m-bf16x2-vu32-dst               err 'min.bf16x2 %w.y, %br, %br;'
probeh minh-m-bf16x2-vu32-a                 err 'min.bf16x2 %br, %w.y, %br;'
probeh minh-m-bf16x2-vu32-b                 err 'min.bf16x2 %br, %br, %w.y;'

## max, floating point (9.7.3.12); examples in Tests/Instructions/MaxFloat.lean

# the forms of the section, and its examples `max.ftz.f32 f0,f1,f2;`, `max.f64 a,b,c;`,
# `max.NaN.f32 f0,f1,f2;` and `max.xorsign.abs.f32 Rd, Ra, Rb;`
probe maxf-f32                             ok  'max.f32 %f, %f, %f;'
probe maxf-ftz                             ok  'max.ftz.f32 %f, %f, %f;'
probe maxf-nan                             ok  'max.NaN.f32 %f, %f, %f;'
probe maxf-ftz-nan                         ok  'max.ftz.NaN.f32 %f, %f, %f;'
probe maxf-xorsign-abs                     ok  'max.xorsign.abs.f32 %f, %f, %f;'
probe maxf-ftz-xorsign-abs                 ok  'max.ftz.xorsign.abs.f32 %f, %f, %f;'
probe maxf-nan-xorsign-abs                 ok  'max.NaN.xorsign.abs.f32 %f, %f, %f;'
probe maxf-all                             ok  'max.ftz.NaN.xorsign.abs.f32 %f, %f, %f;'
probe maxf-three                           ok  'max.f32 %f, %f, %f, %f;'
probe maxf-three-abs                       ok  'max.abs.f32 %f, %f, %f, %f;'
probe maxf-three-nan                       ok  'max.NaN.f32 %f, %f, %f, %f;'
probe maxf-three-all                       ok  'max.ftz.NaN.abs.f32 %f, %f, %f, %f;'
probe maxf-f64                             ok  'max.f64 %fd, %fd, %fd;'
# modifiers that do not go together, or not with the type
probe maxf-abs-two                         err 'max.abs.f32 %f, %f, %f;'
probe maxf-ftz-abs-two                     err 'max.ftz.abs.f32 %f, %f, %f;'
probe maxf-xorsign-alone                   err 'max.xorsign.f32 %f, %f, %f;'
probe maxf-three-xorsign                   err 'max.xorsign.abs.f32 %f, %f, %f, %f;'
probe maxf-f64-ftz                         err 'max.ftz.f64 %fd, %fd, %fd;'
probe maxf-f64-nan                         err 'max.NaN.f64 %fd, %fd, %fd;'
probe maxf-f64-abs                         err 'max.xorsign.abs.f64 %fd, %fd, %fd;'
probe maxf-f64-three                       err 'max.f64 %fd, %fd, %fd, %fd;'
probe maxf-ftz-twice                       err 'max.ftz.ftz.f32 %f, %f, %f;'
probe maxf-abs-twice                       err 'max.xorsign.abs.abs.f32 %f, %f, %f;'
probe maxf-xorsign-twice                   err 'max.xorsign.xorsign.abs.f32 %f, %f, %f;'
probe maxf-nan-lower-case                  err 'max.nan.f32 %f, %f, %f;'
probe maxf-rounding                        err 'max.rn.f32 %f, %f, %f;'
probe maxf-sat                             err 'max.sat.f32 %f, %f, %f;'
probe maxf-cc                              err 'max.cc.f32 %f, %f, %f;'
probe maxf-two-types                       err 'max.f32.f64 %f, %f, %f;'
probe maxf-half-and-single                 err 'max.f16.f32 %f, %f, %f;'
# operands
probe maxf-bits-register                   ok  'max.f32 %br, %br, %br;'
probe maxf-f64-bits-register               ok  'max.f64 %fd, %bd, %fd;'
probe maxf-constant                        ok  'max.f32 %f, %f, 0f3f800000;'
probe maxf-decimal-constant                ok  'max.f32 %f, %f, 1.5;'
probe maxf-double-constant                 ok  'max.f32 %f, %f, 0d3ff8000000000000;'
probe maxf-constants                       ok  'max.f32 %f, 1.5, 2.5, 0f3f800000;'
probe maxf-three-constant                  ok  'max.f32 %f, %f, %f, 1.5;'
probe maxf-f64-decimal-constant            ok  'max.f64 %fd, %fd, 1.5;'
probe maxf-f64-double-constant             ok  'max.f64 %fd, %fd, 0d3ff0000000000000;'
probe maxf-integer-constant                err 'max.f32 %f, %f, 1;'
probe maxf-f64-integer-constant            err 'max.f64 %fd, %fd, 1;'
probe maxf-component-source                ok  'max.f32 %f, %vb.x, %vb.y;'
probe maxf-components                      ok  'max.f32 %vf.y, %vf.x, %vf.z, %vf.w;'
probe maxf-component-destination           ok  'max.NaN.f32 %vb.y, %f, %f;'
probe maxf-integer-register                err 'max.f32 %r, %r, %r;'
probe maxf-double-register                 err 'max.f32 %f, %fd, %f;'
probe maxf-half-register                   err 'max.f32 %f, %fh, %f;'
probe maxf-three-double-register           err 'max.f32 %f, %f, %f, %fd;'
probe maxf-f64-u64-register                err 'max.f64 %fd, %fd, %d;'
probe maxf-predicate                       err 'max.f32 %f, %f, %p;'
probe maxf-not-predicate                   err 'max.f32 %f, %f, !%p;'
probe maxf-special-register                err 'max.f32 %f, %f, %laneid;'
probe maxf-variable                        err 'max.f32 %f, %f, g;'
probe maxf-variable-offset                 err 'max.f32 %f, %f, g+4;'
probe maxf-bucket                          err 'max.f32 _, %f, %f;'
probe maxf-two-operands                    err 'max.f32 %f, %f;'
probe maxf-five-operands                   err 'max.f32 %f, %f, %f, %f, %f;'
# guards
probe maxf-guard                           ok  '@%p max.f32 %f, %f, %f;'
probe maxf-three-guard                     ok  '@!%p max.abs.f32 %f, %f, %f, %f;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/max-float.py`).
probe maxf-guard-component                 ok  '@%p max.f32 %vf.y, %f, %f;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
probe maxf-guard-first-component           ok  '@!%p max.NaN.f32 %vb.x, %f, %f;'
# DEVICE: D1
probe maxf-f64-guard-component             ok  '@%p max.f64 %vd.y, %fd, %fd;'
# DEVICE: D1
probe maxf-three-guard-component           ok  '@%p max.ftz.abs.f32 %vf.w, %f, %f, %f;'
# the operands are checked before the guard
probe maxf-guard-not-ptx                   err '@%p max.f32 %vf.y, %f, %r;'
# STRICTER: the modifiers in another order than the syntax's, `.ftz`, `.NaN`, `.xorsign`, `.abs`, the type
probe maxf-nan-before-ftz                  ok  'max.NaN.ftz.f32 %f, %f, %f;'
# STRICTER
probe maxf-abs-before-xorsign              ok  'max.abs.xorsign.f32 %f, %f, %f;'
# STRICTER
probe maxf-xorsign-abs-before-nan          ok  'max.xorsign.abs.NaN.f32 %f, %f, %f;'
# STRICTER: ptxas takes `.NaN` between `.xorsign` and `.abs`
probe maxf-nan-between                     ok  'max.xorsign.NaN.abs.f32 %f, %f, %f;'
# STRICTER
probe maxf-ftz-after-type                  ok  'max.f32.ftz %f, %f, %f;'
# STRICTER
probe maxf-nan-after-type                  ok  'max.f32.NaN %f, %f, %f;'
# STRICTER
probe maxf-three-abs-after-type            ok  'max.f32.abs %f, %f, %f, %f;'
# STRICTER
probe maxf-three-abs-before-ftz            ok  'max.abs.ftz.f32 %f, %f, %f, %f;'
# STRICTER: `.NaN` twice; the syntax has it once
probe maxf-nan-twice                       ok  'max.NaN.NaN.f32 %f, %f, %f;'
# STRICTER: `.pred` is no modifier of the section
probe maxf-pred-modifier                   ok  'max.pred.f32 %f, %f, %f;'
# STRICTER: a single-precision constant in `max.f64`; the device reads its 32 bits extended with zeros (`scripts/probes/max-float.py`)
probe maxf-single-constant-f64             ok  'max.f64 %fd, %fd, 0f3f800000;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe maxf-function                        ok  'max.f32 %f, %f, inc;'
# STRICTER: the same with the kernel and `.f64`
probe maxf-kernel                          ok  'max.f64 %fd, k, %fd;'

## min: half precision (9.7.4.8); examples in Tests/Instructions/MaxHalf.lean

# the 24 forms of the section; its examples are `max.ftz.f16 h0,h1,h2;`, `max.f16x2 b0,b1,b2;`, `max.NaN.f16x2 b0,b1,b2;`, `max.xorsign.abs.f16 Rd, Ra, Rb;`, `max.bf16 h0, h1, h2;`, `max.NaN.bf16x2 b0, b1, b2;`, `max.xorsign.abs.bf16x2 Rd, Ra, Rb;`
probeh maxh-f16                             ok  'max.f16 %fh, %fh, %fh;'
probeh maxh-xorsign-abs-f16                 ok  'max.xorsign.abs.f16 %fh, %fh, %fh;'
probeh maxh-nan-f16                         ok  'max.NaN.f16 %fh, %fh, %fh;'
probeh maxh-nan-xorsign-abs-f16             ok  'max.NaN.xorsign.abs.f16 %fh, %fh, %fh;'
probeh maxh-ftz-f16                         ok  'max.ftz.f16 %fh, %fh, %fh;'
probeh maxh-ftz-xorsign-abs-f16             ok  'max.ftz.xorsign.abs.f16 %fh, %fh, %fh;'
probeh maxh-ftz-nan-f16                     ok  'max.ftz.NaN.f16 %fh, %fh, %fh;'
probeh maxh-ftz-nan-xorsign-abs-f16         ok  'max.ftz.NaN.xorsign.abs.f16 %fh, %fh, %fh;'
probeh maxh-f16x2                           ok  'max.f16x2 %br, %br, %br;'
probeh maxh-xorsign-abs-f16x2               ok  'max.xorsign.abs.f16x2 %br, %br, %br;'
probeh maxh-nan-f16x2                       ok  'max.NaN.f16x2 %br, %br, %br;'
probeh maxh-nan-xorsign-abs-f16x2           ok  'max.NaN.xorsign.abs.f16x2 %br, %br, %br;'
probeh maxh-ftz-f16x2                       ok  'max.ftz.f16x2 %br, %br, %br;'
probeh maxh-ftz-xorsign-abs-f16x2           ok  'max.ftz.xorsign.abs.f16x2 %br, %br, %br;'
probeh maxh-ftz-nan-f16x2                   ok  'max.ftz.NaN.f16x2 %br, %br, %br;'
probeh maxh-ftz-nan-xorsign-abs-f16x2       ok  'max.ftz.NaN.xorsign.abs.f16x2 %br, %br, %br;'
probeh maxh-bf16                            ok  'max.bf16 %bh, %bh, %bh;'
probeh maxh-xorsign-abs-bf16                ok  'max.xorsign.abs.bf16 %bh, %bh, %bh;'
probeh maxh-nan-bf16                        ok  'max.NaN.bf16 %bh, %bh, %bh;'
probeh maxh-nan-xorsign-abs-bf16            ok  'max.NaN.xorsign.abs.bf16 %bh, %bh, %bh;'
probeh maxh-bf16x2                          ok  'max.bf16x2 %br, %br, %br;'
probeh maxh-xorsign-abs-bf16x2              ok  'max.xorsign.abs.bf16x2 %br, %br, %br;'
probeh maxh-nan-bf16x2                      ok  'max.NaN.bf16x2 %br, %br, %br;'
probeh maxh-nan-xorsign-abs-bf16x2          ok  'max.NaN.xorsign.abs.bf16x2 %br, %br, %br;'
# "For .f16x2 instruction type, operands d and a have .f16x2 or .b32 type"; read for b as well, which `ptxas` does
probeh maxh-f16x2-register                  ok  'max.NaN.f16x2 %hx, %hx, %hx;'
# `ptxas`: "Arguments mismatch for instruction 'max'"; the syntax has no `.ftz` with `.bf16`
probeh maxh-ftz-bf16                        err 'max.ftz.bf16 %bh, %bh, %bh;'
probeh maxh-ftz-bf16x2                      err 'max.ftz.bf16x2 %br, %br, %br;'
# `ptxas`: "Modifier '.xorsign' requires modifier '.abs'"
probeh maxh-xorsign-alone                   err 'max.xorsign.f16 %fh, %fh, %fh;'
# `ptxas`: "Modifier '.abs' requires modifier '.xorsign'"
probeh maxh-abs-alone                       err 'max.abs.bf16 %bh, %bh, %bh;'
# `ptxas`: "Duplicate .ftz modifier"
probeh maxh-ftz-twice                       err 'max.ftz.ftz.f16 %fh, %fh, %fh;'
# `ptxas`: "Multiple .xorsign modifiers specified"
probeh maxh-xorsign-twice                   err 'max.xorsign.xorsign.abs.f16x2 %br, %br, %br;'
probeh maxh-abs-twice                       err 'max.xorsign.abs.abs.bf16 %bh, %bh, %bh;'
# STRICTER: the syntax has {.NaN}, once
probeh maxh-nan-twice                       ok  'max.NaN.NaN.f16 %fh, %fh, %fh;'
# STRICTER: the order of the syntax, {.ftz}{.NaN}{.xorsign.abs}.type
probeh maxh-nan-before-ftz                  ok  'max.NaN.ftz.f16 %fh, %fh, %fh;'
# STRICTER
probeh maxh-abs-before-xorsign              ok  'max.abs.xorsign.f16 %fh, %fh, %fh;'
# STRICTER
probeh maxh-xorsign-abs-before-nan          ok  'max.xorsign.abs.NaN.bf16x2 %br, %br, %br;'
# STRICTER
probeh maxh-nan-between                     ok  'max.xorsign.NaN.abs.f16 %fh, %fh, %fh;'
# STRICTER
probeh maxh-ftz-after-type                  ok  'max.f16.ftz %fh, %fh, %fh;'
# STRICTER
probeh maxh-nan-after-type                  ok  'max.f16x2.NaN %br, %br, %br;'
# STRICTER
probeh maxh-xorsign-abs-after-type          ok  'max.bf16.xorsign.abs %bh, %bh, %bh;'
# `ptxas`: "Illegal rounding modifier for instruction 'max'"
probeh maxh-rounded                         err 'max.rn.f16 %fh, %fh, %fh;'
# `ptxas`: "Illegal modifier '.sat' for instruction 'max'"
probeh maxh-sat                             err 'max.sat.f16 %fh, %fh, %fh;'
probeh maxh-cc                              err 'max.cc.f16 %fh, %fh, %fh;'
# `ptxas`: "Unexpected instruction types specified for 'max'"
probeh maxh-relu                            err 'max.relu.f16 %fh, %fh, %fh;'
probeh maxh-relu-bf16x2                     err 'max.relu.bf16x2 %br, %br, %br;'
# STRICTER: the syntax has no modifier but .ftz, .NaN, .xorsign and .abs
probeh maxh-pred-modifier                   ok  'max.pred.f16 %fh, %fh, %fh;'
# STRICTER
probeh maxh-pred-after                      ok  'max.f16.pred %fh, %fh, %fh;'
# `ptxas`: "Unexpected instruction types specified for 'max'"
probeh maxh-type-twice                      err 'max.f16.f16 %fh, %fh, %fh;'
probeh maxh-two-types                       err 'max.f16.bf16 %fh, %fh, %fh;'
# STRICTER: the name of the kernel as a source; the operands of 9.7.4.8 are registers (6.4.4)
probeh maxh-kernel                          ok  'max.f16 %fh, %fh, k;'
# STRICTER: the name of a device function as a source
probeh maxh-function                        ok  'max.bf16 %bh, inc, %bh;'
# `ptxas` takes no constant for any of the four types: "Arguments mismatch for instruction 'max'"
probeh maxh-f16-hex-constant                err 'max.f16 %fh, %fh, 0x3c00;'
probeh maxh-f16-single-constant             err 'max.f16 %fh, %fh, 0f3f800000;'
probeh maxh-f16-decimal-constant            err 'max.f16 %fh, %fh, 1.0;'
probeh maxh-f16x2-hex-constant              err 'max.f16x2 %br, %br, 0x3c003c00;'
probeh maxh-f16x2-single-constant           err 'max.f16x2 %br, %br, 0f3f800000;'
probeh maxh-f16x2-decimal-constant          err 'max.f16x2 %br, %br, 1.0;'
probeh maxh-bf16-hex-constant               err 'max.bf16 %bh, %bh, 0x3f80;'
probeh maxh-bf16-single-constant            err 'max.bf16 %bh, %bh, 0f3f800000;'
probeh maxh-bf16-decimal-constant           err 'max.bf16 %bh, %bh, 1.0;'
probeh maxh-bf16x2-hex-constant             err 'max.bf16x2 %br, %br, 0x3f803f80;'
probeh maxh-bf16x2-single-constant          err 'max.bf16x2 %br, %br, 0f3f800000;'
probeh maxh-bf16x2-decimal-constant         err 'max.bf16x2 %br, %br, 1.0;'
probeh maxh-constant-first-source           err 'max.f16 %fh, 0x3c00, %fh;'
# `ptxas`: "Result discard mode is not allowed for instruction 'max'"
probeh maxh-bucket                          err 'max.f16 _, %fh, %fh;'
# special registers are read by `mov` or `cvt` (chapter 10)
probeh maxh-special-register                err 'max.f16x2 %br, %br, %laneid;'
probeh maxh-two-operands                    err 'max.f16 %fh, %fh;'
# three sources are of single-precision `max` (9.7.3.12) only
probeh maxh-four-operands                   err 'max.f16 %fh, %fh, %fh, %fh;'
probeh maxh-pred-not                        err 'max.f16 %fh, %fh, !%p;'
probeh maxh-same-register                   ok  'max.ftz.NaN.f16 %fh, %fh, %fh;'
probeh maxh-component-a                     ok  'max.xorsign.abs.f16 %fh, %vh.y, %fh;'
probeh maxh-component-b                     ok  'max.NaN.f16x2 %br, %br, %vb.y;'
probeh maxh-component-destination           ok  'max.ftz.f16x2 %vb.y, %br, %br;'
probeh maxh-bf16-components                 ok  'max.bf16 %vh.x, %vh.y, %vh.x;'
probeh maxh-guard                           ok  '@%p max.ftz.NaN.f16 %fh, %fh, %fh;'
probeh maxh-guard-negated                   ok  '@!%p max.xorsign.abs.bf16x2 %br, %br, %br;'
probeh maxh-guard-component-source          ok  '@%p max.bf16x2 %br, %br, %vb.y;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/max-half.py`)
probeh maxh-guard-component                 ok  '@%p max.f16 %vh.y, %fh, %fh;'
# DEVICE: D1. The first component keeps its value on the device, and is refused with the others
probeh maxh-guard-first-component           ok  '@!%p max.NaN.f16x2 %vb.x, %br, %br;'
# DEVICE: D1
probeh maxh-guard-bf16-component            ok  '@%p max.xorsign.abs.bf16 %vh.y, %bh, %bh;'
# the modifiers and the operands are checked before the guard
probeh maxh-guard-not-ptx                   err '@%p max.ftz.bf16 %vh.y, %bh, %bh;'
# the matrix: a register declared `.f16`, `.b16`, `.u16`, `.b32`, `.f16x2`, `.b64`, and a component of a `.v2` register of `.f16`, `.b16`, `.b32`, `.f16x2`, `.b64`, `.u32`, against the four types, as the destination, as `a` and as `b`; the section lists `.f16`/`.b16` for `.f16`, `.f16x2`/`.b32` for `.f16x2`, `.b16` for `.bf16`, `.b32` for `.bf16x2`
probeh maxh-m-f16-f16-dst                   ok  'max.f16 %fh, %fh, %fh;'
probeh maxh-m-f16-f16-a                     ok  'max.f16 %fh, %fh, %fh;'
probeh maxh-m-f16-f16-b                     ok  'max.f16 %fh, %fh, %fh;'
probeh maxh-m-f16-b16-dst                   ok  'max.f16 %bh, %fh, %fh;'
probeh maxh-m-f16-b16-a                     ok  'max.f16 %fh, %bh, %fh;'
probeh maxh-m-f16-b16-b                     ok  'max.f16 %fh, %fh, %bh;'
probeh maxh-m-f16-u16-dst                   err 'max.f16 %h, %fh, %fh;'
probeh maxh-m-f16-u16-a                     err 'max.f16 %fh, %h, %fh;'
probeh maxh-m-f16-u16-b                     err 'max.f16 %fh, %fh, %h;'
probeh maxh-m-f16-b32-dst                   err 'max.f16 %br, %fh, %fh;'
probeh maxh-m-f16-b32-a                     err 'max.f16 %fh, %br, %fh;'
probeh maxh-m-f16-b32-b                     err 'max.f16 %fh, %fh, %br;'
probeh maxh-m-f16-f16x2-dst                 err 'max.f16 %hx, %fh, %fh;'
probeh maxh-m-f16-f16x2-a                   err 'max.f16 %fh, %hx, %fh;'
probeh maxh-m-f16-f16x2-b                   err 'max.f16 %fh, %fh, %hx;'
probeh maxh-m-f16-b64-dst                   err 'max.f16 %bd, %fh, %fh;'
probeh maxh-m-f16-b64-a                     err 'max.f16 %fh, %bd, %fh;'
probeh maxh-m-f16-b64-b                     err 'max.f16 %fh, %fh, %bd;'
probeh maxh-m-f16-vf16-dst                  ok  'max.f16 %vfh.y, %fh, %fh;'
probeh maxh-m-f16-vf16-a                    ok  'max.f16 %fh, %vfh.y, %fh;'
probeh maxh-m-f16-vf16-b                    ok  'max.f16 %fh, %fh, %vfh.y;'
probeh maxh-m-f16-vb16-dst                  ok  'max.f16 %vh.y, %fh, %fh;'
probeh maxh-m-f16-vb16-a                    ok  'max.f16 %fh, %vh.y, %fh;'
probeh maxh-m-f16-vb16-b                    ok  'max.f16 %fh, %fh, %vh.y;'
probeh maxh-m-f16-vb32-dst                  err 'max.f16 %vb.y, %fh, %fh;'
probeh maxh-m-f16-vb32-a                    err 'max.f16 %fh, %vb.y, %fh;'
probeh maxh-m-f16-vb32-b                    err 'max.f16 %fh, %fh, %vb.y;'
probeh maxh-m-f16-vf16x2-dst                err 'max.f16 %vhx.y, %fh, %fh;'
probeh maxh-m-f16-vf16x2-a                  err 'max.f16 %fh, %vhx.y, %fh;'
probeh maxh-m-f16-vf16x2-b                  err 'max.f16 %fh, %fh, %vhx.y;'
probeh maxh-m-f16-vb64-dst                  err 'max.f16 %vd.y, %fh, %fh;'
probeh maxh-m-f16-vb64-a                    err 'max.f16 %fh, %vd.y, %fh;'
probeh maxh-m-f16-vb64-b                    err 'max.f16 %fh, %fh, %vd.y;'
probeh maxh-m-f16-vu32-dst                  err 'max.f16 %w.y, %fh, %fh;'
probeh maxh-m-f16-vu32-a                    err 'max.f16 %fh, %w.y, %fh;'
probeh maxh-m-f16-vu32-b                    err 'max.f16 %fh, %fh, %w.y;'
probeh maxh-m-f16x2-f16-dst                 err 'max.f16x2 %fh, %br, %br;'
probeh maxh-m-f16x2-f16-a                   err 'max.f16x2 %br, %fh, %br;'
probeh maxh-m-f16x2-f16-b                   err 'max.f16x2 %br, %br, %fh;'
probeh maxh-m-f16x2-b16-dst                 err 'max.f16x2 %bh, %br, %br;'
probeh maxh-m-f16x2-b16-a                   err 'max.f16x2 %br, %bh, %br;'
probeh maxh-m-f16x2-b16-b                   err 'max.f16x2 %br, %br, %bh;'
probeh maxh-m-f16x2-u16-dst                 err 'max.f16x2 %h, %br, %br;'
probeh maxh-m-f16x2-u16-a                   err 'max.f16x2 %br, %h, %br;'
probeh maxh-m-f16x2-u16-b                   err 'max.f16x2 %br, %br, %h;'
probeh maxh-m-f16x2-b32-dst                 ok  'max.f16x2 %br, %br, %br;'
probeh maxh-m-f16x2-b32-a                   ok  'max.f16x2 %br, %br, %br;'
probeh maxh-m-f16x2-b32-b                   ok  'max.f16x2 %br, %br, %br;'
probeh maxh-m-f16x2-f16x2-dst               ok  'max.f16x2 %hx, %br, %br;'
probeh maxh-m-f16x2-f16x2-a                 ok  'max.f16x2 %br, %hx, %br;'
probeh maxh-m-f16x2-f16x2-b                 ok  'max.f16x2 %br, %br, %hx;'
probeh maxh-m-f16x2-b64-dst                 err 'max.f16x2 %bd, %br, %br;'
probeh maxh-m-f16x2-b64-a                   err 'max.f16x2 %br, %bd, %br;'
probeh maxh-m-f16x2-b64-b                   err 'max.f16x2 %br, %br, %bd;'
probeh maxh-m-f16x2-vf16-dst                err 'max.f16x2 %vfh.y, %br, %br;'
probeh maxh-m-f16x2-vf16-a                  err 'max.f16x2 %br, %vfh.y, %br;'
probeh maxh-m-f16x2-vf16-b                  err 'max.f16x2 %br, %br, %vfh.y;'
probeh maxh-m-f16x2-vb16-dst                err 'max.f16x2 %vh.y, %br, %br;'
probeh maxh-m-f16x2-vb16-a                  err 'max.f16x2 %br, %vh.y, %br;'
probeh maxh-m-f16x2-vb16-b                  err 'max.f16x2 %br, %br, %vh.y;'
probeh maxh-m-f16x2-vb32-dst                ok  'max.f16x2 %vb.y, %br, %br;'
probeh maxh-m-f16x2-vb32-a                  ok  'max.f16x2 %br, %vb.y, %br;'
probeh maxh-m-f16x2-vb32-b                  ok  'max.f16x2 %br, %br, %vb.y;'
probeh maxh-m-f16x2-vf16x2-dst              ok  'max.f16x2 %vhx.y, %br, %br;'
probeh maxh-m-f16x2-vf16x2-a                ok  'max.f16x2 %br, %vhx.y, %br;'
probeh maxh-m-f16x2-vf16x2-b                ok  'max.f16x2 %br, %br, %vhx.y;'
probeh maxh-m-f16x2-vb64-dst                err 'max.f16x2 %vd.y, %br, %br;'
probeh maxh-m-f16x2-vb64-a                  err 'max.f16x2 %br, %vd.y, %br;'
probeh maxh-m-f16x2-vb64-b                  err 'max.f16x2 %br, %br, %vd.y;'
probeh maxh-m-f16x2-vu32-dst                err 'max.f16x2 %w.y, %br, %br;'
probeh maxh-m-f16x2-vu32-a                  err 'max.f16x2 %br, %w.y, %br;'
probeh maxh-m-f16x2-vu32-b                  err 'max.f16x2 %br, %br, %w.y;'
probeh maxh-m-bf16-f16-dst                  err 'max.bf16 %fh, %bh, %bh;'
probeh maxh-m-bf16-f16-a                    err 'max.bf16 %bh, %fh, %bh;'
probeh maxh-m-bf16-f16-b                    err 'max.bf16 %bh, %bh, %fh;'
probeh maxh-m-bf16-b16-dst                  ok  'max.bf16 %bh, %bh, %bh;'
probeh maxh-m-bf16-b16-a                    ok  'max.bf16 %bh, %bh, %bh;'
probeh maxh-m-bf16-b16-b                    ok  'max.bf16 %bh, %bh, %bh;'
probeh maxh-m-bf16-u16-dst                  err 'max.bf16 %h, %bh, %bh;'
probeh maxh-m-bf16-u16-a                    err 'max.bf16 %bh, %h, %bh;'
probeh maxh-m-bf16-u16-b                    err 'max.bf16 %bh, %bh, %h;'
probeh maxh-m-bf16-b32-dst                  err 'max.bf16 %br, %bh, %bh;'
probeh maxh-m-bf16-b32-a                    err 'max.bf16 %bh, %br, %bh;'
probeh maxh-m-bf16-b32-b                    err 'max.bf16 %bh, %bh, %br;'
probeh maxh-m-bf16-f16x2-dst                err 'max.bf16 %hx, %bh, %bh;'
probeh maxh-m-bf16-f16x2-a                  err 'max.bf16 %bh, %hx, %bh;'
probeh maxh-m-bf16-f16x2-b                  err 'max.bf16 %bh, %bh, %hx;'
probeh maxh-m-bf16-b64-dst                  err 'max.bf16 %bd, %bh, %bh;'
probeh maxh-m-bf16-b64-a                    err 'max.bf16 %bh, %bd, %bh;'
probeh maxh-m-bf16-b64-b                    err 'max.bf16 %bh, %bh, %bd;'
probeh maxh-m-bf16-vf16-dst                 err 'max.bf16 %vfh.y, %bh, %bh;'
probeh maxh-m-bf16-vf16-a                   err 'max.bf16 %bh, %vfh.y, %bh;'
probeh maxh-m-bf16-vf16-b                   err 'max.bf16 %bh, %bh, %vfh.y;'
probeh maxh-m-bf16-vb16-dst                 ok  'max.bf16 %vh.y, %bh, %bh;'
probeh maxh-m-bf16-vb16-a                   ok  'max.bf16 %bh, %vh.y, %bh;'
probeh maxh-m-bf16-vb16-b                   ok  'max.bf16 %bh, %bh, %vh.y;'
probeh maxh-m-bf16-vb32-dst                 err 'max.bf16 %vb.y, %bh, %bh;'
probeh maxh-m-bf16-vb32-a                   err 'max.bf16 %bh, %vb.y, %bh;'
probeh maxh-m-bf16-vb32-b                   err 'max.bf16 %bh, %bh, %vb.y;'
probeh maxh-m-bf16-vf16x2-dst               err 'max.bf16 %vhx.y, %bh, %bh;'
probeh maxh-m-bf16-vf16x2-a                 err 'max.bf16 %bh, %vhx.y, %bh;'
probeh maxh-m-bf16-vf16x2-b                 err 'max.bf16 %bh, %bh, %vhx.y;'
probeh maxh-m-bf16-vb64-dst                 err 'max.bf16 %vd.y, %bh, %bh;'
probeh maxh-m-bf16-vb64-a                   err 'max.bf16 %bh, %vd.y, %bh;'
probeh maxh-m-bf16-vb64-b                   err 'max.bf16 %bh, %bh, %vd.y;'
probeh maxh-m-bf16-vu32-dst                 err 'max.bf16 %w.y, %bh, %bh;'
probeh maxh-m-bf16-vu32-a                   err 'max.bf16 %bh, %w.y, %bh;'
probeh maxh-m-bf16-vu32-b                   err 'max.bf16 %bh, %bh, %w.y;'
probeh maxh-m-bf16x2-f16-dst                err 'max.bf16x2 %fh, %br, %br;'
probeh maxh-m-bf16x2-f16-a                  err 'max.bf16x2 %br, %fh, %br;'
probeh maxh-m-bf16x2-f16-b                  err 'max.bf16x2 %br, %br, %fh;'
probeh maxh-m-bf16x2-b16-dst                err 'max.bf16x2 %bh, %br, %br;'
probeh maxh-m-bf16x2-b16-a                  err 'max.bf16x2 %br, %bh, %br;'
probeh maxh-m-bf16x2-b16-b                  err 'max.bf16x2 %br, %br, %bh;'
probeh maxh-m-bf16x2-u16-dst                err 'max.bf16x2 %h, %br, %br;'
probeh maxh-m-bf16x2-u16-a                  err 'max.bf16x2 %br, %h, %br;'
probeh maxh-m-bf16x2-u16-b                  err 'max.bf16x2 %br, %br, %h;'
probeh maxh-m-bf16x2-b32-dst                ok  'max.bf16x2 %br, %br, %br;'
probeh maxh-m-bf16x2-b32-a                  ok  'max.bf16x2 %br, %br, %br;'
probeh maxh-m-bf16x2-b32-b                  ok  'max.bf16x2 %br, %br, %br;'
probeh maxh-m-bf16x2-f16x2-dst              err 'max.bf16x2 %hx, %br, %br;'
probeh maxh-m-bf16x2-f16x2-a                err 'max.bf16x2 %br, %hx, %br;'
probeh maxh-m-bf16x2-f16x2-b                err 'max.bf16x2 %br, %br, %hx;'
probeh maxh-m-bf16x2-b64-dst                err 'max.bf16x2 %bd, %br, %br;'
probeh maxh-m-bf16x2-b64-a                  err 'max.bf16x2 %br, %bd, %br;'
probeh maxh-m-bf16x2-b64-b                  err 'max.bf16x2 %br, %br, %bd;'
probeh maxh-m-bf16x2-vf16-dst               err 'max.bf16x2 %vfh.y, %br, %br;'
probeh maxh-m-bf16x2-vf16-a                 err 'max.bf16x2 %br, %vfh.y, %br;'
probeh maxh-m-bf16x2-vf16-b                 err 'max.bf16x2 %br, %br, %vfh.y;'
probeh maxh-m-bf16x2-vb16-dst               err 'max.bf16x2 %vh.y, %br, %br;'
probeh maxh-m-bf16x2-vb16-a                 err 'max.bf16x2 %br, %vh.y, %br;'
probeh maxh-m-bf16x2-vb16-b                 err 'max.bf16x2 %br, %br, %vh.y;'
probeh maxh-m-bf16x2-vb32-dst               ok  'max.bf16x2 %vb.y, %br, %br;'
probeh maxh-m-bf16x2-vb32-a                 ok  'max.bf16x2 %br, %vb.y, %br;'
probeh maxh-m-bf16x2-vb32-b                 ok  'max.bf16x2 %br, %br, %vb.y;'
probeh maxh-m-bf16x2-vf16x2-dst             err 'max.bf16x2 %vhx.y, %br, %br;'
probeh maxh-m-bf16x2-vf16x2-a               err 'max.bf16x2 %br, %vhx.y, %br;'
probeh maxh-m-bf16x2-vf16x2-b               err 'max.bf16x2 %br, %br, %vhx.y;'
probeh maxh-m-bf16x2-vb64-dst               err 'max.bf16x2 %vd.y, %br, %br;'
probeh maxh-m-bf16x2-vb64-a                 err 'max.bf16x2 %br, %vd.y, %br;'
probeh maxh-m-bf16x2-vb64-b                 err 'max.bf16x2 %br, %br, %vd.y;'
probeh maxh-m-bf16x2-vu32-dst               err 'max.bf16x2 %w.y, %br, %br;'
probeh maxh-m-bf16x2-vu32-a                 err 'max.bf16x2 %br, %w.y, %br;'
probeh maxh-m-bf16x2-vu32-b                 err 'max.bf16x2 %br, %br, %w.y;'

## popc (9.7.1.15); examples in Tests/Instructions/Popc.lean

# the example of the section, `popc.b32 d, a;`
probe popc-b32                             ok  'popc.b32 %r, %r2;'
# the example of the section, `popc.b64 cnt, X;  // cnt is .u32`
probe popc-b64                             ok  'popc.b64 %r, %d;'
# `.type = { .b32, .b64 }`, once
probe popc-no-type                         err 'popc %r, %r;'
probe popc-u32                             err 'popc.u32 %r, %r;'
probe popc-s32                             err 'popc.s32 %r, %r;'
probe popc-u64                             err 'popc.u64 %r, %d;'
probe popc-s64                             err 'popc.s64 %r, %d;'
probe popc-b16                             err 'popc.b16 %r, %bh;'
probe popc-b16-16                          err 'popc.b16 %h, %bh;'
probe popc-u16                             err 'popc.u16 %h, %h;'
probe popc-b8                              err 'popc.b8 %r, %b;'
probe popc-b128                            err 'popc.b128 %r, %q;'
probe popc-pred                            err 'popc.pred %p, %p;'
probe popc-f32                             err 'popc.f32 %r, %f;'
probe popc-type-twice                      err 'popc.b32.b32 %r, %r;'
probe popc-two-types                       err 'popc.b32.b64 %r, %d;'
probe popc-sat                             err 'popc.sat.b32 %r, %r;'
probe popc-cc                              err 'popc.cc.b32 %r, %r;'
# the destination has type `.u32` whatever the type: a register of an integer or
# bit-size type of 32 bits (5.2.1)
probe popc-signed-destination              ok  'popc.b32 %s, %br;'
probe popc-bits-destination                ok  'popc.b32 %br, %s;'
probe popc-b64-signed-destination          ok  'popc.b64 %s, %bd;'
probe popc-b64-bits-destination            ok  'popc.b64 %br, %bd;'
probe popc-b64-wide-destination            err 'popc.b64 %d, %d;'
probe popc-b64-wide-bits-destination       err 'popc.b64 %bd, %d;'
probe popc-wide-destination                err 'popc.b32 %d, %r;'
probe popc-narrow-destination              err 'popc.b32 %h, %r;'
probe popc-b64-narrow-destination          err 'popc.b64 %sh, %d;'
probe popc-float-destination               err 'popc.b32 %f, %r;'
probe popc-b64-float-destination           err 'popc.b64 %f, %d;'
probe popc-b64-double-destination          err 'popc.b64 %fd, %d;'
probe popc-half-destination                err 'popc.b32 %fh, %r;'
probe popc-half-pair-destination           err 'popc.b32 %hx, %r;'
probe popc-predicate-destination           err 'popc.b32 %p, %r;'
# `a` has the type of the instruction: a register of any type of its size (5.2.1)
probe popc-float-source                    ok  'popc.b32 %r, %f;'
probe popc-double-source                   ok  'popc.b64 %r, %fd;'
probe popc-half-pair-source                ok  'popc.b32 %r, %hx;'
probe popc-signed-source                   ok  'popc.b32 %r, %s;'
probe popc-b64-unsigned-source             ok  'popc.b64 %r, %d;'
probe popc-narrow-source                   err 'popc.b32 %r, %h;'
probe popc-half-source                     err 'popc.b32 %r, %fh;'
probe popc-wide-source                     err 'popc.b32 %r, %d;'
probe popc-b64-narrow-source               err 'popc.b64 %r, %r;'
probe popc-b64-single-source               err 'popc.b64 %r, %f;'
probe popc-b128-source                     err 'popc.b64 %r, %q;'
probe popc-predicate-source                err 'popc.b32 %r, %p;'
probe popc-not-predicate                   err 'popc.b32 %r, !%p;'
# constants: an integer one, its low bits; a floating-point one of the size, its bits
probe popc-constant                        ok  'popc.b32 %r, 7;'
probe popc-negative-constant               ok  'popc.b32 %r, -1;'
probe popc-constant-too-big                ok  'popc.b32 %r, 4294967299;'
probe popc-b64-constant                    ok  'popc.b64 %r, 1;'
probe popc-b64-negative-constant           ok  'popc.b64 %r, -1;'
probe popc-b64-largest-constant            ok  'popc.b64 %r, 0xffffffffffffffff;'
probe popc-warp-size                       ok  'popc.b32 %r, WARP_SZ;'
probe popc-single-constant                 ok  'popc.b32 %r, 0f3F800000;'
probe popc-double-constant                 ok  'popc.b64 %r, 0d3FF0000000000000;'
probe popc-decimal-constant                ok  'popc.b64 %r, 1.5;'
probe popc-decimal-constant-32             err 'popc.b32 %r, 1.5;'
probe popc-double-constant-32              err 'popc.b32 %r, 0d3FF0000000000000;'
probe popc-single-constant-64              err 'popc.b64 %r, 0f3F800000;'
# components of a vector register
probe popc-component                       ok  'popc.b32 %v.x, %v.y;'
probe popc-b64-component                   ok  'popc.b64 %v.x, %vd.y;'
probe popc-float-component-source          ok  'popc.b32 %r, %vf.x;'
probe popc-float-component-destination     err 'popc.b32 %vf.x, %r;'
probe popc-b64-wide-component-destination  err 'popc.b64 %vd.x, %d;'
probe popc-half-component-destination      err 'popc.b32 %vh.x, %r;'
probe popc-half-component-source           err 'popc.b32 %r, %vh.x;'
probe popc-vector-register                 err 'popc.b32 %r, %vb;'
probe popc-vector-destination              err 'popc.b32 %w, %r;'
probe popc-bucket                          err 'popc.b32 _, %r;'
probe popc-b64-bucket                      err 'popc.b64 _, %d;'
probe popc-special-register                err 'popc.b32 %r, %laneid;'
probe popc-special-register-tid            err 'popc.b32 %r, %tid.x;'
probe popc-one-operand                     err 'popc.b32 %r;'
probe popc-three-operands                  err 'popc.b32 %r, %r, %r;'
probe popc-address-operand                 err 'popc.b32 %r, [%d];'
probe popc-vector-operand                  err 'popc.b32 %r, {%r};'
probe popc-variable                        err 'popc.b64 %r, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe popc-variable-offset                 ok  'popc.b64 %r, g+4;'
# STRICTER
probe popc-variable-offset-32              ok  'popc.b32 %r, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe popc-function                        ok  'popc.b64 %r, inc;'
# STRICTER
probe popc-function-32                     ok  'popc.b32 %r, inc;'
# STRICTER
probe popc-kernel                          ok  'popc.b64 %r, k;'
# guards
probe popc-guard                           ok  '@%p popc.b32 %r, %r;'
probe popc-guard-negated                   ok  '@!%p popc.b64 %r, %d;'
probe popc-guard-component-source          ok  '@%p popc.b32 %r, %v.y;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/popc.py`).
probe popc-guard-component                 ok  '@%p popc.b32 %v.y, %r;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe popc-guard-first-component           ok  '@%p popc.b32 %v.x, %r;'
# DEVICE: D1
probe popc-guard-b64-component             ok  '@!%p popc.b64 %v.w, %d;'
# the operands are checked before the guard
probe popc-guard-not-ptx                   err '@%p popc.b32 %v.y, %d;'

## clz (9.7.1.16); examples in Tests/Instructions/Clz.lean

# the example of the section, `clz.b32 d, a;`
probe clz-b32                                ok  'clz.b32 %r, %r2;'
# the example of the section, `clz.b64 cnt, X;  // cnt is .u32`
probe clz-b64                                ok  'clz.b64 %r, %d;'
probe clz-u32                                err 'clz.u32 %r, %r;'
probe clz-s32                                err 'clz.s32 %r, %s;'
probe clz-u64                                err 'clz.u64 %r, %d;'
probe clz-s64                                err 'clz.s64 %r, %d;'
probe clz-b16                                err 'clz.b16 %r, %bh;'
probe clz-b16-16                             err 'clz.b16 %bh, %bh;'
probe clz-b8                                 err 'clz.b8 %r, %b;'
probe clz-b128                               err 'clz.b128 %r, %q;'
probe clz-pred                               err 'clz.pred %r, %p;'
probe clz-f32                                err 'clz.f32 %r, %f;'
probe clz-f64                                err 'clz.f64 %r, %fd;'
probe clz-no-type                            err 'clz %r, %r;'
probe clz-type-twice                         err 'clz.b32.b32 %r, %r;'
probe clz-two-types                          err 'clz.b32.b64 %r, %d;'
probe clz-type-and-pred                      err 'clz.b32.pred %r, %r;'
probe clz-pred-and-type                      err 'clz.pred.b32 %r, %r;'
probe clz-sat                                err 'clz.sat.b32 %r, %r;'
probe clz-ftz                                err 'clz.ftz.b32 %r, %r;'
probe clz-rounded                            err 'clz.rn.b32 %r, %r;'
probe clz-cc                                 err 'clz.cc.b32 %r, %r;'
probe clz-wide                               err 'clz.wide.b32 %r, %r;'
probe clz-hi                                 err 'clz.hi.b32 %r, %r;'
probe clz-sat-after                          err 'clz.b32.sat %r, %r;'
probe clz-same-register                      ok  'clz.b32 %r, %r;'
probe clz-signed-destination                 ok  'clz.b32 %s, %r;'
probe clz-bits-destination                   ok  'clz.b32 %br, %br;'
probe clz-b64-signed-destination             ok  'clz.b64 %s, %d;'
probe clz-b64-bits-destination               ok  'clz.b64 %br, %bd;'
# the destination is `.u32` with `.b64` too
probe clz-b64-wide-destination               err 'clz.b64 %d, %d;'
probe clz-b64-bits64-destination             err 'clz.b64 %bd, %d;'
probe clz-wide-destination                   err 'clz.b32 %d, %r;'
probe clz-16-destination                     err 'clz.b32 %h, %r;'
probe clz-b64-16-destination                 err 'clz.b64 %sh, %d;'
probe clz-float-destination                  err 'clz.b32 %f, %r;'
probe clz-b64-float-destination              err 'clz.b64 %f, %d;'
probe clz-b64-double-destination             err 'clz.b64 %fd, %d;'
probe clz-predicate-destination              err 'clz.b32 %p, %r;'
probe clz-half-pair-destination              err 'clz.b32 %hx, %r;'
probe clz-signed-source                      ok  'clz.b32 %r, %s;'
probe clz-bits-source                        ok  'clz.b64 %r, %bd;'
# a register of a floating-point type of the size: its bits are counted (`scripts/probes/clz.py`)
probe clz-float-source                       ok  'clz.b32 %r, %f;'
probe clz-double-source                      ok  'clz.b64 %s, %fd;'
probe clz-16-source                          err 'clz.b32 %r, %h;'
probe clz-64-source                          err 'clz.b32 %r, %d;'
probe clz-b64-32-source                      err 'clz.b64 %r, %r;'
probe clz-b64-double-pair                    err 'clz.b64 %r, %f;'
probe clz-half-source                        err 'clz.b32 %r, %fh;'
probe clz-b128-source                        err 'clz.b64 %r, %q;'
probe clz-predicate-source                   err 'clz.b32 %r, %p;'
probe clz-not-predicate                      err 'clz.b32 %r, !%p;'
# a register of type `.f16x2`, which is compatible with `.b32` (`DataType.compatible`): its bits are counted (`scripts/probes/clz.py`)
probe clz-half-pair-source                   ok  'clz.b32 %r, %hx;'
probe clz-constant                           ok  'clz.b32 %r, 5;'
# the low 32 bits: `0xffffffff`, no leading zero
probe clz-negative-constant                  ok  'clz.b32 %r, -1;'
# a constant is cut to the type: 0, and 32 leading zeros
probe clz-constant-too-big                   ok  'clz.b32 %r, 0x100000000;'
probe clz-b64-constant                       ok  'clz.b64 %r, 0xffffffffffffffff;'
probe clz-b64-negative-constant              ok  'clz.b64 %r, -1;'
probe clz-constant-expression                ok  'clz.b32 %r, (1+2);'
probe clz-warp-size                          ok  'clz.b32 %r, WARP_SZ;'
# the bits of a floating-point constant of the size, for a bit-size type (`Const.toBits?`)
probe clz-single-constant                    ok  'clz.b32 %r, 0f3F800000;'
probe clz-double-constant                    ok  'clz.b64 %r, 0d3FF0000000000000;'
probe clz-double-constant-32                 err 'clz.b32 %r, 0d3FF0000000000000;'
probe clz-single-constant-64                 err 'clz.b64 %r, 0f3F800000;'
probe clz-decimal-constant                   err 'clz.b32 %r, 1.5;'
# a decimal constant is a double (4.5.2): with `.b64` its bits are counted, 2 for 1.5 (`scripts/probes/clz.py`)
probe clz-b64-decimal-constant               ok  'clz.b64 %r, 1.5;'
probe clz-b64-negative-decimal-constant      ok  'clz.b64 %r, -2.5;'
probe clz-b64-decimal-exponent               ok  'clz.b64 %r, 1e3;'
probe clz-component-source                   ok  'clz.b32 %r, %v.x;'
probe clz-b64-component-source               ok  'clz.b64 %r, %vd.y;'
probe clz-component-destination              ok  'clz.b32 %v.y, %v.x;'
probe clz-b64-component-destination          ok  'clz.b64 %v.y, %vd.x;'
probe clz-bits-component-destination         ok  'clz.b32 %vb.y, %r;'
probe clz-b64-wide-component-destination     err 'clz.b64 %vd.x, %d;'
# `ptxas`: "Result discard mode is not allowed for instruction 'clz'"
probe clz-bucket                             err 'clz.b32 _, %r;'
probe clz-special-register                   err 'clz.b32 %r, %laneid;'
probe clz-vector-register                    err 'clz.b32 %w, %r;'
probe clz-vector-register-source             err 'clz.b32 %r, %w;'
probe clz-address-operand                    err 'clz.b32 %r, [%d];'
probe clz-vector-operand                     err 'clz.b32 %r, {%r};'
probe clz-variable                           err 'clz.b64 %r, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe clz-variable-offset                    ok  'clz.b64 %r, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe clz-function                           ok  'clz.b64 %r, inc;'
# STRICTER
probe clz-function-32                        ok  'clz.b32 %r, inc;'
# STRICTER
probe clz-kernel                             ok  'clz.b64 %r, k;'
probe clz-one-operand                        err 'clz.b32 %r;'
probe clz-three-operands                     err 'clz.b32 %r, %r, %r;'
probe clz-guard                              ok  '@%p clz.b32 %r, %r2;'
probe clz-guard-negated                      ok  '@!%p clz.b64 %s, %d;'
probe clz-guard-same-register                ok  '@%p clz.b32 %r, %r;'
probe clz-guard-component-source             ok  '@%p clz.b32 %r, %v.x;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/clz.py`).
probe clz-guard-component                    ok  '@%p clz.b32 %v.y, %r;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe clz-guard-first-component              ok  '@%p clz.b32 %v.x, %r;'
# DEVICE: D1
probe clz-guard-b64-component                ok  '@!%p clz.b64 %v.y, %d;'
# the operands are checked before the guard
probe clz-guard-not-ptx                      err '@%p clz.b32 %v.y, %h;'

## bfind (9.7.1.17); examples in Tests/Instructions/Bfind.lean

# The forms: `bfind.type` and `bfind.shiftamt.type`, `.type = { .u32, .u64, .s32, .s64 }`
# the example of the section, `bfind.u32  d, a;`
probe bfind-u32                              ok  'bfind.u32 %r, %r2;'
probe bfind-s32                              ok  'bfind.s32 %r, %s;'
probe bfind-u64                              ok  'bfind.u64 %r, %d;'
probe bfind-s64                              ok  'bfind.s64 %r, %d;'
probe bfind-shiftamt-u32                     ok  'bfind.shiftamt.u32 %r, %r2;'
probe bfind-shiftamt-s32                     ok  'bfind.shiftamt.s32 %s, %s;'
probe bfind-shiftamt-u64                     ok  'bfind.shiftamt.u64 %r, %d;'
# the example of the section, `bfind.shiftamt.s64  cnt, X;  // cnt is .u32`
probe bfind-shiftamt-s64                     ok  'bfind.shiftamt.s64 %r, %d;'
# STRICTER: the syntax has `.shiftamt` before the type
probe bfind-u32-shiftamt                     ok  'bfind.u32.shiftamt %r, %r;'
# STRICTER
probe bfind-s64-shiftamt                     ok  'bfind.s64.shiftamt %r, %d;'
# STRICTER: the syntax has `.shiftamt` once
probe bfind-shiftamt-twice                   ok  'bfind.shiftamt.shiftamt.u32 %r, %r;'
# STRICTER
probe bfind-shiftamt-around                  ok  'bfind.shiftamt.u32.shiftamt %r, %r;'
probe bfind-b32                              err 'bfind.b32 %r, %r;'
probe bfind-b64                              err 'bfind.b64 %r, %d;'
probe bfind-shiftamt-b32                     err 'bfind.shiftamt.b32 %r, %r;'
probe bfind-shiftamt-b64                     err 'bfind.shiftamt.b64 %r, %d;'
probe bfind-u16                              err 'bfind.u16 %r, %h;'
probe bfind-u16-16                           err 'bfind.u16 %h, %h;'
probe bfind-s16                              err 'bfind.s16 %r, %sh;'
probe bfind-b16                              err 'bfind.b16 %r, %bh;'
probe bfind-shiftamt-u16                     err 'bfind.shiftamt.u16 %r, %h;'
probe bfind-shiftamt-s16                     err 'bfind.shiftamt.s16 %r, %sh;'
probe bfind-shiftamt-b16                     err 'bfind.shiftamt.b16 %r, %bh;'
probe bfind-shiftamt-u8                      err 'bfind.shiftamt.u8 %r, %b;'
probe bfind-shiftamt-s8                      err 'bfind.shiftamt.s8 %r, %b;'
probe bfind-shiftamt-b128                    err 'bfind.shiftamt.b128 %r, %q;'
probe bfind-shiftamt-f32                     err 'bfind.shiftamt.f32 %r, %f;'
probe bfind-shiftamt-f64                     err 'bfind.shiftamt.f64 %r, %fd;'
probe bfind-shiftamt-pred                    err 'bfind.shiftamt.pred %r, %p;'
probe bfind-u8                               err 'bfind.u8 %r, %b;'
probe bfind-s8                               err 'bfind.s8 %r, %b;'
probe bfind-b128                             err 'bfind.b128 %r, %q;'
probe bfind-f32                              err 'bfind.f32 %r, %f;'
probe bfind-f64                              err 'bfind.f64 %r, %fd;'
probe bfind-pred                             err 'bfind.pred %r, %p;'
probe bfind-no-type                          err 'bfind %r, %r;'
probe bfind-shiftamt-no-type                 err 'bfind.shiftamt %r, %r;'
probe bfind-type-twice                       err 'bfind.u32.u32 %r, %r;'
probe bfind-two-types                        err 'bfind.u32.s32 %r, %r;'
probe bfind-shiftamt-two-types               err 'bfind.shiftamt.u32.s32 %r, %r;'
probe bfind-pred-and-type                    err 'bfind.pred.u32 %r, %r;'
probe bfind-type-and-pred                    err 'bfind.u32.pred %r, %r;'
probe bfind-sat                              err 'bfind.sat.u32 %r, %r;'
probe bfind-sat-after                        err 'bfind.u32.sat %r, %r;'
probe bfind-shiftamt-sat                     err 'bfind.shiftamt.sat.u32 %r, %r;'
probe bfind-shift                            err 'bfind.shift.u32 %r, %r;'
probe bfind-cc                               err 'bfind.cc.u32 %r, %r;'
probe bfind-ftz                              err 'bfind.ftz.u32 %r, %r;'
probe bfind-rounded                          err 'bfind.rn.u32 %r, %r;'
probe bfind-hi                               err 'bfind.hi.u32 %r, %r;'
probe bfind-wide                             err 'bfind.wide.u32 %r, %r;'
probe bfind-sync                             err 'bfind.sync.u32 %r, %r;'
probe bfind-vector-modifier                  err 'bfind.v2.u32 %w, %w;'
# `d`: "destination d has type .u32", a register of `.u32`, `.s32` or `.b32`, whatever the type
probe bfind-signed-destination               ok  'bfind.u32 %s, %r;'
probe bfind-bits-destination                 ok  'bfind.s32 %br, %s;'
probe bfind-u64-signed-destination           ok  'bfind.u64 %s, %d;'
probe bfind-u64-bits-destination             ok  'bfind.shiftamt.s64 %br, %bd;'
probe bfind-wide-destination                 err 'bfind.u32 %d, %r;'
probe bfind-u64-wide-destination             err 'bfind.u64 %d, %d;'
probe bfind-u64-bits64-destination           err 'bfind.s64 %bd, %d;'
probe bfind-16-destination                   err 'bfind.u32 %h, %r;'
probe bfind-float-destination                err 'bfind.u32 %f, %r;'
probe bfind-double-destination               err 'bfind.u64 %fd, %d;'
probe bfind-predicate-destination            err 'bfind.u32 %p, %r;'
probe bfind-half-pair-destination            err 'bfind.u32 %hx, %r;'
# `a`: "Operand a has the instruction type", a register of an integer or bit-size type of the size (5.2.1)
probe bfind-signed-source                    ok  'bfind.u32 %r, %s;'
probe bfind-unsigned-source                  ok  'bfind.s32 %r, %r;'
probe bfind-bits-source                      ok  'bfind.s32 %r, %br;'
probe bfind-u64-bits-source                  ok  'bfind.u64 %r, %bd;'
probe bfind-wide-source                      err 'bfind.u32 %r, %d;'
probe bfind-wide-bits-source                 err 'bfind.s32 %r, %bd;'
probe bfind-u64-32-source                    err 'bfind.u64 %r, %r;'
probe bfind-16-source                        err 'bfind.u32 %r, %h;'
probe bfind-s16-source                       err 'bfind.s32 %r, %sh;'
probe bfind-8-source                         err 'bfind.u32 %r, %b;'
probe bfind-float-source                     err 'bfind.u32 %r, %f;'
probe bfind-s32-float-source                 err 'bfind.s32 %r, %f;'
probe bfind-double-source                    err 'bfind.s64 %r, %fd;'
probe bfind-half-source                      err 'bfind.u32 %r, %fh;'
probe bfind-b128-source                      err 'bfind.u64 %r, %q;'
probe bfind-predicate-source                 err 'bfind.u32 %r, %p;'
probe bfind-not-predicate                    err 'bfind.u32 %r, !%p;'
# STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
probe bfind-half-pair-source                 ok  'bfind.u32 %r, %hx;'
# STRICTER
probe bfind-s32-half-pair-source             ok  'bfind.s32 %r, %hx;'
# STRICTER
probe bfind-shiftamt-half-pair-source        ok  'bfind.shiftamt.u32 %r, %hx;'
# an `.f16x2` register has 32 bits: not a source of the 64-bit types
probe bfind-u64-half-pair-source             err 'bfind.u64 %r, %hx;'
# Constants: an integer constant, its low bits (4.5.1)
probe bfind-constant                         ok  'bfind.u32 %r, 5;'
# the low 32 bits, `0xffffffff`: no non-sign bit, `0xffffffff` (`scripts/probes/bfind.py`)
probe bfind-negative-constant                ok  'bfind.s32 %r, -1;'
probe bfind-u32-negative-constant            ok  'bfind.u32 %r, -1;'
probe bfind-constant-too-big                 ok  'bfind.u32 %r, 0x100000000;'
# the most negative number: complemented `0x7fffffff`, bit 30
probe bfind-most-negative-constant           ok  'bfind.s32 %r, -2147483648;'
probe bfind-u64-constant                     ok  'bfind.u64 %r, 0xffffffffffffffff;'
probe bfind-s64-most-negative-constant       ok  'bfind.shiftamt.s64 %r, -9223372036854775808;'
probe bfind-constant-expression              ok  'bfind.u32 %r, (1+2);'
probe bfind-warp-size                        ok  'bfind.u32 %r, WARP_SZ;'
probe bfind-single-constant                  err 'bfind.u32 %r, 0f3F800000;'
probe bfind-double-constant                  err 'bfind.u64 %r, 0d3FF0000000000000;'
probe bfind-decimal-constant                 err 'bfind.u32 %r, 1.5;'
probe bfind-u64-decimal-constant             err 'bfind.u64 %r, 1.5;'
probe bfind-s32-single-constant              err 'bfind.s32 %r, 0f3F800000;'
probe bfind-s64-double-constant              err 'bfind.s64 %r, 0d3FF0000000000000;'
probe bfind-double-constant-32               err 'bfind.u32 %r, 0d3FF0000000000000;'
probe bfind-single-constant-64               err 'bfind.u64 %r, 0f3F800000;'
probe bfind-shiftamt-single-constant         err 'bfind.shiftamt.u32 %r, 0f3F800000;'
probe bfind-s32-decimal-constant             err 'bfind.s32 %r, 1.5;'
probe bfind-s64-decimal-constant             err 'bfind.s64 %r, 1.5;'
probe bfind-shiftamt-decimal-constant        err 'bfind.shiftamt.s64 %r, 1.5;'
# Components of a vector register: `a` in each is read as the section says (`scripts/probes/bfind.py`)
probe bfind-component-source                 ok  'bfind.u32 %r, %v.w;'
probe bfind-component-source-y               ok  'bfind.s32 %r, %vb.y;'
probe bfind-u64-component-source             ok  'bfind.s64 %r, %vd.y;'
probe bfind-component-destination            ok  'bfind.u32 %v.z, %r;'
probe bfind-u64-component-destination        ok  'bfind.shiftamt.u64 %v.y, %vd.x;'
probe bfind-bits-component-destination       ok  'bfind.s32 %vb.y, %s;'
probe bfind-wide-component-destination       err 'bfind.u64 %vd.x, %d;'
probe bfind-half-component-source            err 'bfind.u32 %r, %vh.x;'
# Other operands
probe bfind-same-register                    ok  'bfind.u32 %r, %r;'
# `ptxas`: "Result discard mode is not allowed for instruction 'bfind'"
probe bfind-bucket                           err 'bfind.u32 _, %r;'
probe bfind-constant-destination             err 'bfind.u32 5, %r;'
probe bfind-special-register                 err 'bfind.u32 %r, %laneid;'
probe bfind-vector-register                  err 'bfind.u32 %w, %r;'
probe bfind-vector-register-source           err 'bfind.u32 %r, %w;'
probe bfind-address-operand                  err 'bfind.u32 %r, [%d];'
probe bfind-vector-operand                   err 'bfind.u32 %r, {%r};'
probe bfind-variable                         err 'bfind.u64 %r, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe bfind-variable-offset                  ok  'bfind.u64 %r, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe bfind-function                         ok  'bfind.u64 %r, inc;'
# STRICTER
probe bfind-function-32                      ok  'bfind.u32 %r, inc;'
# STRICTER
probe bfind-kernel                           ok  'bfind.u64 %r, k;'
probe bfind-one-operand                      err 'bfind.u32 %r;'
probe bfind-three-operands                   err 'bfind.u32 %r, %r, %r;'
# Guards, and writes to a component of a vector register
probe bfind-guard                            ok  '@%p bfind.u32 %r, %r2;'
probe bfind-guard-negated                    ok  '@!%p bfind.shiftamt.s64 %s, %d;'
probe bfind-guard-same-register              ok  '@%p bfind.s32 %r, %r;'
probe bfind-guard-component-source           ok  '@%p bfind.s32 %r, %v.y;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/bfind.py`).
probe bfind-guard-component                  ok  '@%p bfind.u32 %v.y, %r;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe bfind-guard-first-component            ok  '@%p bfind.shiftamt.s32 %v.x, %s;'
# DEVICE: D1
probe bfind-guard-u64-component              ok  '@!%p bfind.u64 %v.y, %d;'
# the operands are checked before the guard
probe bfind-guard-not-ptx                    err '@%p bfind.u32 %v.y, %h;'

## brev (9.7.1.19); examples in Tests/Instructions/Brev.lean

# the example of the section, `brev.b32  d, a;`
probe brev-b32                             ok  'brev.b32 %r, %r2;'
probe brev-b64                             ok  'brev.b64 %d, %d;'
# `.type = { .b32, .b64 }`, once; no other type, also where ptxas has a reversal of its size
probe brev-no-type                         err 'brev %r, %r;'
probe brev-u32                             err 'brev.u32 %r, %r;'
probe brev-s32                             err 'brev.s32 %r, %r;'
probe brev-u64                             err 'brev.u64 %d, %d;'
probe brev-s64                             err 'brev.s64 %d, %d;'
probe brev-b16                             err 'brev.b16 %bh, %bh;'
probe brev-u16                             err 'brev.u16 %h, %h;'
probe brev-b8                              err 'brev.b8 %b, %b;'
probe brev-b128                            err 'brev.b128 %q, %q;'
probe brev-pred                            err 'brev.pred %p, %p;'
probe brev-f32                             err 'brev.f32 %f, %f;'
probe brev-type-twice                      err 'brev.b32.b32 %r, %r;'
probe brev-two-types                       err 'brev.b32.b64 %r, %r;'
probe brev-sat                             err 'brev.sat.b32 %r, %r;'
probe brev-cc                              err 'brev.cc.b32 %r, %r;'
# `d` and `a` have the type of the instruction: a register of any type of its size (5.2.1),
# and none wider or narrower
probe brev-signed-destination              ok  'brev.b32 %s, %br;'
probe brev-float-destination               ok  'brev.b32 %f, %r;'
probe brev-float-source                    ok  'brev.b32 %r, %f;'
probe brev-half-pair                       ok  'brev.b32 %hx, %hx;'
probe brev-b64-double                      ok  'brev.b64 %fd, %fd;'
probe brev-b64-bits                        ok  'brev.b64 %bd, %d;'
probe brev-wide-destination                err 'brev.b32 %d, %r;'
probe brev-wide-bits-destination           err 'brev.b32 %bd, %r;'
probe brev-wide-source                     err 'brev.b32 %r, %d;'
probe brev-b64-narrow-destination          err 'brev.b64 %r, %d;'
probe brev-b64-narrow-source               err 'brev.b64 %d, %r;'
probe brev-narrow-destination              err 'brev.b32 %h, %r;'
probe brev-narrow-source                   err 'brev.b32 %r, %h;'
probe brev-half-destination                err 'brev.b32 %fh, %r;'
probe brev-half-source                     err 'brev.b32 %r, %fh;'
probe brev-b64-single-destination          err 'brev.b64 %f, %fd;'
probe brev-b64-single-source               err 'brev.b64 %fd, %f;'
probe brev-b128-source                     err 'brev.b32 %r, %q;'
probe brev-b64-b128-destination            err 'brev.b64 %q, %d;'
probe brev-predicate-destination           err 'brev.b32 %p, %r;'
probe brev-predicate-source                err 'brev.b32 %r, %p;'
probe brev-not-predicate                   err 'brev.b32 %r, !%p;'
# constants: an integer one, its low bits; a floating-point one of the size, its bits
probe brev-constant                        ok  'brev.b32 %r, 7;'
probe brev-negative-constant               ok  'brev.b32 %r, -1;'
probe brev-constant-too-big                ok  'brev.b32 %r, 4294967299;'
probe brev-constant-64-bits                ok  'brev.b32 %r, 0xffffffffffffffff;'
probe brev-b64-constant                    ok  'brev.b64 %d, 1;'
probe brev-b64-negative-constant           ok  'brev.b64 %d, -1;'
probe brev-b64-largest-constant            ok  'brev.b64 %d, 0xffffffffffffffff;'
probe brev-warp-size                       ok  'brev.b32 %r, WARP_SZ;'
probe brev-b64-warp-size                   ok  'brev.b64 %d, WARP_SZ;'
probe brev-single-constant                 ok  'brev.b32 %r, 0f3F800000;'
probe brev-double-constant                 ok  'brev.b64 %d, 0d3FF0000000000000;'
probe brev-decimal-constant                ok  'brev.b64 %d, 1.5;'
probe brev-decimal-constant-32             err 'brev.b32 %r, 1.5;'
probe brev-double-constant-32              err 'brev.b32 %r, 0d3FF0000000000000;'
probe brev-single-constant-64              err 'brev.b64 %d, 0f3F800000;'
probe brev-constant-destination            err 'brev.b32 7, %r;'
# components of a vector register, as `d` and as `a`
probe brev-component                       ok  'brev.b32 %v.x, %v.y;'
probe brev-last-component                  ok  'brev.b32 %v.w, %r;'
probe brev-b64-component                   ok  'brev.b64 %vd.y, %vd.x;'
probe brev-float-component-source          ok  'brev.b32 %r, %vf.z;'
probe brev-float-component-destination     ok  'brev.b32 %vf.x, %r;'
probe brev-half-component-destination      err 'brev.b32 %vh.x, %r;'
probe brev-half-component-source           err 'brev.b32 %r, %vh.x;'
probe brev-wide-component-destination      err 'brev.b32 %vd.x, %r;'
probe brev-b64-narrow-component-destination err 'brev.b64 %v.x, %d;'
probe brev-vector-register                 err 'brev.b32 %r, %vb;'
probe brev-vector-destination              err 'brev.b32 %w, %r;'
probe brev-bucket                          err 'brev.b32 _, %r;'
probe brev-b64-bucket                      err 'brev.b64 _, %d;'
probe brev-special-register                err 'brev.b32 %r, %laneid;'
probe brev-special-register-tid            err 'brev.b32 %r, %tid.x;'
probe brev-special-register-64             err 'brev.b64 %d, %clock64;'
probe brev-one-operand                     err 'brev.b32 %r;'
probe brev-three-operands                  err 'brev.b32 %r, %r, %r;'
probe brev-constant-third                  err 'brev.b32 %r, %r2, 1;'
probe brev-address-operand                 err 'brev.b32 %r, [%d];'
probe brev-vector-operand                  err 'brev.b32 %r, {%r};'
probe brev-variable                        err 'brev.b64 %d, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe brev-variable-offset                 ok  'brev.b64 %d, g+4;'
# STRICTER
probe brev-variable-offset-32              ok  'brev.b32 %r, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe brev-function                        ok  'brev.b64 %d, inc;'
# STRICTER
probe brev-function-32                     ok  'brev.b32 %r, inc;'
# STRICTER
probe brev-kernel                          ok  'brev.b64 %d, k;'
# STRICTER
probe brev-kernel-32                       ok  'brev.b32 %r, k;'
# guards
probe brev-guard                           ok  '@%p brev.b32 %r, %r;'
probe brev-guard-negated                   ok  '@!%p brev.b64 %d, %d;'
probe brev-guard-component-source          ok  '@%p brev.b32 %r, %v.y;'
# DEVICE: D1. Where the guard is false a later component gets the value of the first (`scripts/probes/brev.py`).
probe brev-guard-component                 ok  '@%p brev.b32 %v.y, %r;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe brev-guard-first-component           ok  '@%p brev.b32 %v.x, %r;'
# DEVICE: D1
probe brev-guard-b64-component             ok  '@!%p brev.b64 %vd.y, %d;'
# the operands are checked before the guard
probe brev-guard-not-ptx                   err '@%p brev.b32 %v.y, %d;'

## fns (9.7.1.18); examples in Tests/Instructions/Fns.lean

# The type: `fns.b32`, one modifier
probe fns-b32                              ok  'fns.b32 %br, %br, %r, %s;'
# the four examples of the section, `d = 3`, `3`, `3`, `1` (`scripts/probes/fns.py` runs them on the device as written)
probe fns-example-1                        ok  'fns.b32 %br, 0xaaaaaaaa, 3, 1;'
probe fns-example-2                        ok  'fns.b32 %br, 0xaaaaaaaa, 3, -1;'
probe fns-example-3                        ok  'fns.b32 %br, 0xaaaaaaaa, 2, 1;'
probe fns-example-4                        ok  'fns.b32 %br, 0xaaaaaaaa, 2, -1;'
# not the type of the syntax: "Unexpected instruction types specified for 'fns'"
probe fns-u32                              err 'fns.u32 %r, %r, %r, %s;'
probe fns-s32                              err 'fns.s32 %s, %r, %r, %s;'
probe fns-b64                              err 'fns.b64 %bd, %bd, %r, %s;'
probe fns-b16                              err 'fns.b16 %bh, %bh, %r, %s;'
probe fns-f32                              err 'fns.f32 %f, %f, %r, %s;'
probe fns-no-type                          err 'fns %br, %br, %r, %s;'
probe fns-type-twice                       err 'fns.b32.b32 %br, %br, %r, %s;'
probe fns-two-types                        err 'fns.b32.u32 %br, %br, %r, %s;'
probe fns-sat                              err 'fns.sat.b32 %br, %br, %r, %s;'
probe fns-vector-modifier                  err 'fns.v2.b32 %vb, %vb, %r, %s;'
# `d`: "Destination d has type .b32"
probe fns-destination-component            ok  'fns.b32 %vb.y, %br, %r, %s;'
# `.b32` takes a register of any type of 32 bits (5.2.1, `Sem.canWrite .b32`)
probe fns-destination-u32                  ok  'fns.b32 %r, %br, %r, %s;'
probe fns-destination-s32                  ok  'fns.b32 %s, %br, %r, %s;'
probe fns-destination-f32                  ok  'fns.b32 %f, %br, %r, %s;'
probe fns-destination-half-pair            ok  'fns.b32 %hx, %br, %r, %s;'
probe fns-destination-u32-component        ok  'fns.b32 %v.y, %br, %r, %s;'
probe fns-destination-64                   err 'fns.b32 %bd, %br, %r, %s;'
probe fns-destination-16                   err 'fns.b32 %bh, %br, %r, %s;'
# "Result discard mode is not allowed for instruction 'fns'"
probe fns-bucket                           err 'fns.b32 _, %br, %r, %s;'
probe fns-constant-destination             err 'fns.b32 0, %br, %r, %s;'
probe fns-vector-register                  err 'fns.b32 %vb, %br, %r, %s;'
# `mask`: "Operand mask has a 32-bit type": a register of any type of 32 bits, or a constant of `.b32`
probe fns-mask-u32                         ok  'fns.b32 %br, %r, %r, %s;'
probe fns-mask-s32                         ok  'fns.b32 %br, %s, %r, %s;'
probe fns-mask-f32                         ok  'fns.b32 %br, %f, %r, %s;'
probe fns-mask-half-pair                   ok  'fns.b32 %br, %hx, %r, %s;'
probe fns-mask-component                   ok  'fns.b32 %br, %v.w, %r, %s;'
probe fns-mask-float-component             ok  'fns.b32 %br, %vf.y, %r, %s;'
probe fns-mask-64                          err 'fns.b32 %br, %d, %r, %s;'
probe fns-mask-b64                         err 'fns.b32 %br, %bd, %r, %s;'
probe fns-mask-16                          err 'fns.b32 %br, %h, %r, %s;'
probe fns-mask-pred                        err 'fns.b32 %br, %p, %r, %s;'
probe fns-mask-not-pred                    err 'fns.b32 %br, !%p, %r, %s;'
# "Special register argument not allowed for instruction 'fns'"
probe fns-mask-special-register            err 'fns.b32 %br, %laneid, %r, %s;'
probe fns-mask-constant                    ok  'fns.b32 %br, 0xaaaaaaaa, %r, %s;'
probe fns-mask-negative                    ok  'fns.b32 %br, -1, %r, %s;'
# an integer constant is read as its low 32 bits (4.5.1)
probe fns-mask-wide                        ok  'fns.b32 %br, 0x1aaaaaaaa, %r, %s;'
# the bits of an exact single-precision literal are a constant of `.b32` (`Const.toBits?`)
probe fns-mask-single                      ok  'fns.b32 %br, 0f3F800000, %r, %s;'
probe fns-mask-warp-size                   ok  'fns.b32 %br, WARP_SZ, %r, %s;'
probe fns-mask-double                      err 'fns.b32 %br, 0d3FF0000000000000, %r, %s;'
probe fns-mask-decimal                     err 'fns.b32 %br, 1.5, %r, %s;'
probe fns-mask-variable                    err 'fns.b32 %br, g, %r, %s;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe fns-mask-variable-offset             ok  'fns.b32 %br, g+4, %r, %s;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe fns-mask-function                    ok  'fns.b32 %br, inc, %r, %s;'
# STRICTER: the same, the entry function
probe fns-mask-kernel                      ok  'fns.b32 %br, k, %r, %s;'
probe fns-mask-address                     err 'fns.b32 %br, [%r], %r, %s;'
probe fns-mask-vector-operand              err 'fns.b32 %br, {%r, %r2}, %r, %s;'
# `base`: ".b32, .u32 or .s32 type"; a value above 31 has no defined behaviour, at run time
probe fns-base-b32                         ok  'fns.b32 %br, %br, %br, %s;'
probe fns-base-s32                         ok  'fns.b32 %br, %br, %s, %s;'
probe fns-base-component                   ok  'fns.b32 %br, %br, %v.z, %s;'
probe fns-base-b32-component               ok  'fns.b32 %br, %br, %vb.y, %s;'
# `base` is read as `.b32`: a register of any type of 32 bits
probe fns-base-f32                         ok  'fns.b32 %br, %br, %f, %s;'
probe fns-base-half-pair                   ok  'fns.b32 %br, %br, %hx, %s;'
probe fns-base-float-component             ok  'fns.b32 %br, %br, %vf.x, %s;'
probe fns-base-64                          err 'fns.b32 %br, %br, %d, %s;'
probe fns-base-16                          err 'fns.b32 %br, %br, %h, %s;'
probe fns-base-pred                        err 'fns.b32 %br, %br, %p, %s;'
probe fns-base-special-register            err 'fns.b32 %br, %br, %laneid, %s;'
probe fns-base-constant                    ok  'fns.b32 %br, %br, 3, %s;'
probe fns-base-31                          ok  'fns.b32 %br, %br, 31, %s;'
# a constant above 31 decodes; the program has no defined behaviour when it runs (`Fns.baseReason`)
probe fns-base-32                          ok  'fns.b32 %br, %br, 32, %s;'
probe fns-base-negative                    ok  'fns.b32 %br, %br, -1, %s;'
# its low 32 bits, 3
probe fns-base-wide                        ok  'fns.b32 %br, %br, 0x100000003, %s;'
# the bits of a single-precision literal, read as `.b32`: here above 31, undefined at run time
probe fns-base-single                      ok  'fns.b32 %br, %br, 0f3F800000, %s;'
# the literal of the review: its bits, 1, are the base
probe fns-base-single-small                ok  'fns.b32 %br, 2, 0f00000001, 0;'
probe fns-base-double                      err 'fns.b32 %br, %br, 0d3FF0000000000000, %s;'
probe fns-base-warp-size                   ok  'fns.b32 %br, %br, WARP_SZ, %s;'
probe fns-base-decimal                     err 'fns.b32 %br, %br, 1.5, %s;'
# STRICTER: the same as `mask`
probe fns-base-variable-offset             ok  'fns.b32 %br, %br, g+4, %s;'
# STRICTER: the same as `mask`
probe fns-base-function                    ok  'fns.b32 %br, %br, inc, %s;'
# `offset`: ".s32 type"; a constant is read as its low 32 bits
EXTRA='.reg .v4 .s32 %vs;' probe fns-offset-component                 ok  'fns.b32 %br, %br, %r, %vs.w;'
# `.s32` takes a register of `.u32` and `.b32` too (5.2.1, `Sem.canRead .s32`)
probe fns-offset-u32                       ok  'fns.b32 %br, %br, %r, %r;'
probe fns-offset-b32                       ok  'fns.b32 %br, %br, %r, %br;'
# STRICTER: an `.f32` register as `offset`, whose type does not agree with `.s32`
probe fns-offset-f32                       ok  'fns.b32 %br, %br, %r, %f;'
# STRICTER: the same with `.f16x2`
probe fns-offset-half-pair                 ok  'fns.b32 %br, %br, %r, %hx;'
probe fns-offset-u32-component             ok  'fns.b32 %br, %br, %r, %v.x;'
probe fns-offset-64                        err 'fns.b32 %br, %br, %r, %d;'
probe fns-offset-16                        err 'fns.b32 %br, %br, %r, %sh;'
probe fns-offset-pred                      err 'fns.b32 %br, %br, %r, %p;'
probe fns-offset-special-register          err 'fns.b32 %br, %br, %r, %laneid;'
probe fns-offset-constant                  ok  'fns.b32 %br, %br, %r, -1;'
# DEVICE: D35. The device gives 0 where the block gives 0xffffffff; the decoder refuses a constant whose value as an `.s32` is -2147483648, a register stops at run time (`scripts/probes/fns.py`)
probe fns-offset-smallest                  ok  'fns.b32 %br, %br, %r, -2147483648;'
# DEVICE: D35. Outside `.s32`: its low 32 bits, -2147483648, as on the device
probe fns-offset-outside                   ok  'fns.b32 %br, %br, %r, 2147483648;'
# DEVICE: D35. The same, written in hexadecimal
probe fns-offset-smallest-hex                ok  'fns.b32 %br, %br, %r, 0x80000000;'
# DEVICE: D35. Refused before the guard is looked at
probe fns-guard-smallest                     ok  '@%p fns.b32 %br, 0xaaaaaaaa, 5, -2147483648;'
# its low 32 bits, -1
probe fns-offset-all-ones                  ok  'fns.b32 %br, %br, %r, 0xffffffff;'
probe fns-offset-wide                      ok  'fns.b32 %br, %br, %r, 0x100000001;'
probe fns-offset-below                     ok  'fns.b32 %br, %br, %r, -2147483649;'
probe fns-offset-unsigned                  ok  'fns.b32 %br, %br, %r, 5U;'
probe fns-offset-warp-size                 ok  'fns.b32 %br, %br, %r, WARP_SZ;'
# STRICTER: a single-precision literal is no constant of `.s32` (`Const.toBits?`)
probe fns-offset-single                    ok  'fns.b32 %br, %br, %r, 0f3F800000;'
probe fns-offset-decimal                   err 'fns.b32 %br, %br, %r, 1.5;'
probe fns-offset-double                    err 'fns.b32 %br, %br, %r, 0d3FF0000000000000;'
# STRICTER: the same as `mask`
probe fns-offset-variable-offset           ok  'fns.b32 %br, %br, %r, g+4;'
# STRICTER: the same as `mask`
probe fns-offset-kernel                    ok  'fns.b32 %br, %br, %r, k;'
# Other operands
EXTRA='.reg .v4 .s32 %vs;' probe fns-components                       ok  'fns.b32 %vb.x, %vb.y, %v.z, %vs.w;'
probe fns-same-registers                   ok  'fns.b32 %br, %br, %br, %s;'
probe fns-three-operands                   err 'fns.b32 %br, %br, %r;'
probe fns-five-operands                    err 'fns.b32 %br, %br, %r, %s, %s;'
# Guards, and writes to a component of a vector register
probe fns-guard                            ok  '@%p fns.b32 %br, %br, %r, %s;'
probe fns-guard-negated                    ok  '@!%p fns.b32 %br, 0xaaaaaaaa, 3, -1;'
probe fns-guard-component-source           ok  '@%p fns.b32 %br, %vb.x, %v.y, %s;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/fns.py`).
probe fns-guard-component                  ok  '@%p fns.b32 %vb.y, %br, %r, %s;'
# DEVICE: D1. The first component is refused with the others (`Sem.guardSafe`).
probe fns-guard-first-component            ok  '@!%p fns.b32 %vb.x, %br, %r, %s;'
# the operands are checked before the guard
probe fns-guard-not-ptx                    err '@%p fns.b32 %vb.y, %d, %r, %s;'
# DEVICE: D1, with a `.u32` register as `offset`
probe fns-guard-component-offset-u32       ok  '@%p fns.b32 %vb.y, %br, %r, %r;'
# Versions and targets: "Introduced in PTX ISA version 6.0", "fns requires sm_30 or higher" (a feature row)
probev fns-ptx50                             err 5.0 sm_30 '.reg .b32 %r; .reg .s32 %s; fns.b32 %r, %r, %r, %s;'
probev fns-ptx50-sm20                        err 5.0 sm_20 '.reg .b32 %r; .reg .s32 %s; fns.b32 %r, %r, %r, %s;'
probev fns-ptx60-sm30                        ok  6.0 sm_30 '.reg .b32 %r; .reg .s32 %s; fns.b32 %r, %r, %r, %s;'
probev fns-ptx60-sm20                        err 6.0 sm_20 '.reg .b32 %r; .reg .s32 %s; fns.b32 %r, %r, %r, %s;'
probev fns-ptx70-sm20                        err 7.0 sm_20 '.reg .b32 %r; .reg .s32 %s; fns.b32 %r, %r, %r, %s;'
probev fns-ptx70-sm30                        ok  7.0 sm_30 '.reg .b32 %r; .reg .s32 %s; fns.b32 %r, %r, %r, %s;'

## bfe (9.7.1.20); examples in Tests/Instructions/Bfe.lean

# The types: `.type = { .u32, .u64, .s32, .s64 }`, one modifier
probe bfe-u32                                ok  'bfe.u32 %r, %r, %r2, %r;'
probe bfe-s32                                ok  'bfe.s32 %s, %s, %r, %r2;'
probe bfe-u64                                ok  'bfe.u64 %d, %d, 3, 4;'
probe bfe-s64                                ok  'bfe.s64 %d, %bd, 60, 8;'
# with `.u64` and `.s64` a register `b` or `c` above 255 has no meaning in the model, at run time: the device reads all of its bits (D18, `scripts/probes/bfe.py`)
probe bfe-u64-registers                      ok  'bfe.u64 %d, %d, %r, %r2;'
probe bfe-s64-registers                      ok  'bfe.s64 %bd, %bd, %r, %r;'
probe bfe-u64-register-start                 ok  'bfe.u64 %d, %d, %r, 8;'
probe bfe-s64-register-length                ok  'bfe.s64 %d, %d, 8, %s;'
probe bfe-u64-bits-registers                 ok  'bfe.u64 %d, %d, %br, %br;'
# with the 64-bit types `b` in any component is read as the section says (D20 is of the 32-bit types)
probe bfe-s64-component-start                ok  'bfe.s64 %d, %d, %v.z, 4;'
# the witness of the review: the length 0, and a start in a register
probe bfe-u64-zero-length                    ok  'bfe.u64 %d, %d, %r, 0;'
# the example of the section, `bfe.b32 d,a,start,len;`: `.b32` is no type of the syntax
probe bfe-example                            err 'bfe.b32 %br, %br, %r, %r2;'
probe bfe-b64                                err 'bfe.b64 %bd, %bd, 1, 2;'
probe bfe-b16                                err 'bfe.b16 %bh, %bh, %r, %r;'
probe bfe-u16                                err 'bfe.u16 %h, %h, %r, %r;'
probe bfe-s16                                err 'bfe.s16 %sh, %sh, %r, %r;'
probe bfe-u8                                 err 'bfe.u8 %b, %b, %r, %r;'
probe bfe-u128                               err 'bfe.u128 %q, %q, %r, %r;'
probe bfe-f32                                err 'bfe.f32 %f, %f, %r, %r;'
probe bfe-pred                               err 'bfe.pred %p, %p, %r, %r;'
probe bfe-no-type                            err 'bfe %r, %r, %r, %r;'
probe bfe-type-twice                         err 'bfe.u32.u32 %r, %r, %r, %r;'
probe bfe-two-types                          err 'bfe.u32.s32 %r, %r, %r, %r;'
probe bfe-sat                                err 'bfe.sat.u32 %r, %r, %r, %r;'
probe bfe-cc                                 err 'bfe.cc.u32 %r, %r, %r, %r;'
probe bfe-wrap                               err 'bfe.wrap.u32 %r, %r, %r, %r;'
probe bfe-vector-modifier                    err 'bfe.v2.u32 %w, %w, %r, %r;'
# `a` and `d`: a register of an integer or bit-size type of the size (5.2.1)
probe bfe-bits-registers                     ok  'bfe.u32 %br, %br, %r, %r;'
probe bfe-signed-unsigned                    ok  'bfe.u32 %s, %s, %r, %r;'
probe bfe-unsigned-signed                    ok  'bfe.s32 %r, %br, %r, %r;'
probe bfe-64-bits                            ok  'bfe.s64 %bd, %d, 1, 2;'
probe bfe-float-destination                  err 'bfe.u32 %f, %r, %r, %r;'
probe bfe-float-source                       err 'bfe.u32 %r, %f, %r, %r;'
probe bfe-double-source                      err 'bfe.u64 %d, %fd, 1, 2;'
probe bfe-double-destination                 err 'bfe.s64 %fd, %d, 1, 2;'
probe bfe-wider-source                       err 'bfe.u32 %r, %d, %r, %r;'
probe bfe-wider-destination                  err 'bfe.u32 %d, %r, %r, %r;'
probe bfe-narrower-destination               err 'bfe.u64 %r, %d, 1, 2;'
probe bfe-narrower-source                    err 'bfe.u32 %r, %h, %r, %r;'
probe bfe-predicate-source                   err 'bfe.u32 %r, %p, %r, %r;'
# STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
probe bfe-half-pair-destination              ok  'bfe.u32 %hx, %r, %r, %r;'
# STRICTER
probe bfe-half-pair-source                   ok  'bfe.s32 %r, %hx, %r, %r;'
# `b` and `c`: "type .u32", a 32-bit integer register
probe bfe-start-s32                          ok  'bfe.u32 %r, %r, %s, %r;'
probe bfe-start-b32                          ok  'bfe.u32 %r, %r, %br, %r;'
probe bfe-length-s32                         ok  'bfe.s32 %s, %s, %r, %s;'
probe bfe-length-b32                         ok  'bfe.u32 %r, %r, %r, %br;'
probe bfe-start-u16                          err 'bfe.u32 %r, %r, %h, %r;'
probe bfe-length-u16                         err 'bfe.u32 %r, %r, %r, %h;'
probe bfe-start-b16                          err 'bfe.u32 %r, %r, %bh, %r;'
probe bfe-start-u8                           err 'bfe.u32 %r, %r, %b, %r;'
probe bfe-start-u64                          err 'bfe.u32 %r, %r, %d, %r;'
probe bfe-u64-start-u64                      err 'bfe.u64 %d, %d, %d, %r;'
probe bfe-u64-length-b64                     err 'bfe.u64 %d, %d, 1, %bd;'
probe bfe-start-f32                          err 'bfe.u32 %r, %r, %f, %r;'
probe bfe-length-f32                         err 'bfe.u32 %r, %r, %r, %f;'
probe bfe-start-half-pair                    err 'bfe.u32 %r, %r, %hx, %r;'
probe bfe-length-half-pair                   err 'bfe.u32 %r, %r, %r, %hx;'
probe bfe-start-pred                         err 'bfe.u32 %r, %r, %p, %r;'
probe bfe-start-not-pred                     err 'bfe.u32 %r, %r, !%p, %r;'
probe bfe-start-special-register             err 'bfe.u32 %r, %r, %laneid, %r;'
probe bfe-special-register                   err 'bfe.u32 %r, %laneid, %r, %r;'
probe bfe-start-vector                       err 'bfe.u32 %r, %r, %w, %r;'
# Constants: `a` any integer constant, its low bits; `b` and `c` "restricted to the 8-bit value range 0..255"
probe bfe-constants                          ok  'bfe.u32 %r, 1, 2, 3;'
probe bfe-constant-source                    ok  'bfe.u32 %r, 5, %r, %r;'
probe bfe-negative-source                    ok  'bfe.s32 %s, -1, %r, %r;'
probe bfe-constant-too-big                   ok  'bfe.u32 %r, 0x100000001, %r, %r;'
probe bfe-warp-size                          ok  'bfe.u32 %r, WARP_SZ, %r, %r;'
probe bfe-field-warp-size                    ok  'bfe.u32 %r, %r, WARP_SZ, WARP_SZ;'
probe bfe-field-255                          ok  'bfe.u32 %r, %r, 255, 255;'
probe bfe-field-zero                         ok  'bfe.u64 %d, %d, 0, 0;'
probe bfe-start-256                          err 'bfe.u32 %r, %r, 256, %r;'
probe bfe-length-256                         err 'bfe.u32 %r, %r, %r, 256;'
probe bfe-length-300                         err 'bfe.s32 %s, %s, %r, 300;'
probe bfe-start-negative                     err 'bfe.u32 %r, %r, -1, %r;'
probe bfe-length-negative                    err 'bfe.u32 %r, %r, %r, -1;'
probe bfe-start-wide                         err 'bfe.u32 %r, %r, 0x100000001, %r;'
probe bfe-start-sign                         err 'bfe.u32 %r, %r, 0x80000000, %r;'
probe bfe-start-65536                        err 'bfe.u32 %r, %r, 65536, 8;'
probe bfe-length-65535                       err 'bfe.u32 %r, %r, %r, 65535;'
probe bfe-start-all-ones                     err 'bfe.u32 %r, %r, 0xffffffffffffffff, %r;'
probe bfe-u64-start-wide                     err 'bfe.u64 %d, %d, 0x100000003, 4;'
probe bfe-start-expression                   ok  'bfe.u32 %r, %r, (256-1), %r;'
probe bfe-start-negative-zero                ok  'bfe.u32 %r, %r, -0, %r;'
probe bfe-start-unsigned                     ok  'bfe.u32 %r, %r, 5U, %r;'
probe bfe-start-masked                       ok  'bfe.u32 %r, %r, (0-1)&255, %r;'
probe bfe-start-unsigned-cast                ok  'bfe.u32 %r, %r, (.u64)5, %r;'
probe bfe-start-shift                        err 'bfe.u32 %r, %r, (1<<8), %r;'
probe bfe-start-complement                   err 'bfe.u32 %r, %r, ~0xffffff00, %r;'
probe bfe-start-signed-cast                  err 'bfe.u32 %r, %r, (.s64)-1, %r;'
probe bfe-start-decimal                      err 'bfe.u32 %r, %r, 1.0, %r;'
probe bfe-length-single                      err 'bfe.u32 %r, %r, %r, 0f3F800000;'
probe bfe-single-source                      err 'bfe.u32 %r, 0f3F800000, %r, %r;'
probe bfe-double-constant                    err 'bfe.u64 %d, 0d3FF0000000000000, 1, 2;'
probe bfe-decimal-source                     err 'bfe.u64 %d, 1.5, 1, 2;'
# Other operands
# DEVICE: D20. `b` in a component other than the first is read as 0, and `c` with it (`scripts/probes/bfe.py`).
probe bfe-components                         ok  'bfe.u32 %v.x, %v.y, %v.z, %v.w;'
probe bfe-components-start-first             ok  'bfe.u32 %v.y, %v.z, %v.x, %v.w;'
probe bfe-64-component                       ok  'bfe.s64 %vd.x, %vd.y, 3, 7;'
# DEVICE: D20
probe bfe-component-start                    ok  'bfe.s32 %s, %s, %vb.y, %r;'
# DEVICE: D20
probe bfe-component-start-w                  ok  'bfe.u32 %r, %r, %v.w, 8;'
probe bfe-component-start-first              ok  'bfe.s32 %s, %s, %vb.x, %r;'
probe bfe-component-length                   ok  'bfe.u32 %r, %r, %r, %v.w;'
probe bfe-same-registers                     ok  'bfe.u32 %r, %r, %r, %r;'
probe bfe-bucket                             err 'bfe.u32 _, %r, %r, %r;'
probe bfe-constant-destination               err 'bfe.u32 0, %r, %r, %r;'
probe bfe-vector-register                    err 'bfe.u32 %w, %w, %r, %r;'
probe bfe-three-operands                     err 'bfe.u32 %r, %r, %r;'
probe bfe-five-operands                      err 'bfe.u32 %r, %r, %r, %r, %r;'
probe bfe-address-operand                    err 'bfe.u32 %r, [%r], %r, %r;'
probe bfe-start-address                      err 'bfe.u32 %r, %r, [%r], %r;'
probe bfe-vector-operand                     err 'bfe.u32 %r, {%r, %r2}, %r, %r;'
probe bfe-variable                           err 'bfe.u64 %d, g, 1, 2;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe bfe-variable-offset                    ok  'bfe.u64 %d, g+4, 1, 2;'
# STRICTER: the same as `b`
probe bfe-start-variable-offset              ok  'bfe.u32 %r, %r, g+4, %r;'
# STRICTER: the same as `c`
probe bfe-length-variable-offset             ok  'bfe.u32 %r, %r, %r, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe bfe-function                           ok  'bfe.u64 %d, inc, 1, 2;'
# STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
probe bfe-kernel                             ok  'bfe.u32 %r, k, %r, %r;'
probe bfe-start-function                     err 'bfe.u32 %r, %r, inc, %r;'
probe bfe-length-kernel                      err 'bfe.u32 %r, %r, %r, k;'
# Guards, and writes to a component of a vector register
probe bfe-guard                              ok  '@%p bfe.u32 %r, %r, %r, %r;'
probe bfe-guard-negated                      ok  '@!%p bfe.s64 %d, %d, 1, 2;'
probe bfe-guard-component-source             ok  '@%p bfe.s32 %s, %v.x, %r, %r;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/bfe.py`).
probe bfe-guard-component                    ok  '@%p bfe.u32 %v.y, %r, %r, %r;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe bfe-guard-first-component              ok  '@%p bfe.s32 %v.x, %s, %r, %r;'
# DEVICE: D1
probe bfe-guard-64-component                 ok  '@!%p bfe.u64 %vd.y, %d, 1, 2;'
# the operands are checked before the guard and before D20
probe bfe-guard-not-ptx                      err '@%p bfe.u32 %v.y, %f, %r, %r;'
probe bfe-guard-constant-not-ptx             err '@%p bfe.u32 %v.y, %r, 256, %r;'
probe bfe-u64-register-not-ptx               err 'bfe.u64 %d, %d, %r, 256;'

## bfi (9.7.1.21); examples in Tests/Instructions/Bfi.lean

# The types: `.type = { .b32, .b64 }`, one modifier
probe bfi-b32                                ok  'bfi.b32 %br, %br, %br, %r, %r2;'
probe bfi-b64                                ok  'bfi.b64 %bd, %bd, %bd, 3, 4;'
# the example of the section, `bfi.b32 d,a,b,start,len;`
probe bfi-example                            ok  'bfi.b32 %r, %r, %r2, %r, %r2;'
# with `.b64` a register `c` or `d` above 255 has no meaning in the model, at run time: the device reads all of its bits (D25, `scripts/probes/bfi.py`)
probe bfi-b64-registers                      ok  'bfi.b64 %bd, %bd, %d, %r, %r2;'
probe bfi-b64-register-start                 ok  'bfi.b64 %d, %d, %d, %r, 8;'
probe bfi-b64-register-length                ok  'bfi.b64 %d, %d, %d, 8, %s;'
probe bfi-b64-zero-length                    ok  'bfi.b64 %d, %d, %d, %r, 0;'
# with `.b64` `c` in any component is read as the section says (D26 is of `.b32`)
probe bfi-b64-component-start                ok  'bfi.b64 %d, %d, %d, %v.z, 4;'
# not a `.type` of the syntax: "Unexpected instruction types specified for 'bfi'"
probe bfi-u32                                err 'bfi.u32 %r, %r, %r, %r, %r;'
probe bfi-s32                                err 'bfi.s32 %s, %s, %s, %r, %r;'
probe bfi-u64                                err 'bfi.u64 %d, %d, %d, %r, %r;'
probe bfi-s64                                err 'bfi.s64 %d, %d, %d, %r, %r;'
probe bfi-b16                                err 'bfi.b16 %bh, %bh, %bh, %r, %r;'
probe bfi-u16                                err 'bfi.u16 %h, %h, %h, %r, %r;'
probe bfi-b8                                 err 'bfi.b8 %b, %b, %b, %r, %r;'
probe bfi-b128                               err 'bfi.b128 %q, %q, %q, %r, %r;'
probe bfi-f32                                err 'bfi.f32 %f, %f, %f, %r, %r;'
probe bfi-f64                                err 'bfi.f64 %fd, %fd, %fd, %r, %r;'
probe bfi-pred                               err 'bfi.pred %p, %p, %p, %r, %r;'
probe bfi-no-type                            err 'bfi %r, %r, %r, %r, %r;'
probe bfi-type-twice                         err 'bfi.b32.b32 %r, %r, %r, %r, %r;'
probe bfi-two-types                          err 'bfi.b32.b64 %r, %r, %r, %r, %r;'
probe bfi-sat                                err 'bfi.sat.b32 %r, %r, %r, %r, %r;'
probe bfi-cc                                 err 'bfi.cc.b32 %r, %r, %r, %r, %r;'
probe bfi-vector-modifier                    err 'bfi.v2.b32 %w, %w, %w, %r, %r;'
# `f`, `a` and `b`: a register of the size (5.2.1)
probe bfi-unsigned-registers                 ok  'bfi.b32 %r, %r, %r, %r, %r;'
probe bfi-signed-registers                   ok  'bfi.b32 %s, %s, %s, %r, %r;'
probe bfi-64-registers                       ok  'bfi.b64 %d, %bd, %d, 1, 2;'
# `.b32` and `.b64` are bit-size types: a register of any fundamental type of the size (5.2.1)
probe bfi-float-destination                  ok  'bfi.b32 %f, %r, %r, %r, %r;'
probe bfi-float-source                       ok  'bfi.b32 %r, %f, %r, %r, %r;'
probe bfi-float-base                         ok  'bfi.b32 %r, %r, %f, %r, %r;'
probe bfi-double-source                      ok  'bfi.b64 %d, %fd, %d, 1, 2;'
probe bfi-double-base                        ok  'bfi.b64 %d, %d, %fd, 1, 2;'
probe bfi-double-destination                 ok  'bfi.b64 %fd, %d, %d, 1, 2;'
probe bfi-half-pair-destination              ok  'bfi.b32 %hx, %r, %r, %r, %r;'
probe bfi-half-pair-source                   ok  'bfi.b32 %r, %hx, %r, %r, %r;'
probe bfi-half-pair-base                     ok  'bfi.b32 %r, %r, %hx, %r, %r;'
probe bfi-half-destination                   err 'bfi.b32 %fh, %r, %r, %r, %r;'
probe bfi-wider-source                       err 'bfi.b32 %r, %d, %r, %r, %r;'
probe bfi-wider-base                         err 'bfi.b32 %r, %r, %d, %r, %r;'
probe bfi-wider-destination                  err 'bfi.b32 %d, %r, %r, %r, %r;'
probe bfi-narrower-destination               err 'bfi.b64 %r, %d, %d, 1, 2;'
probe bfi-narrower-source                    err 'bfi.b32 %r, %h, %r, %r, %r;'
probe bfi-narrower-base                      err 'bfi.b32 %r, %r, %bh, %r, %r;'
probe bfi-narrower-64-source                 err 'bfi.b64 %d, %r, %d, 1, 2;'
probe bfi-predicate-source                   err 'bfi.b32 %r, %p, %r, %r, %r;'
probe bfi-predicate-base                     err 'bfi.b32 %r, %r, %p, %r, %r;'
probe bfi-b128-source                        err 'bfi.b64 %d, %q, %d, 1, 2;'
# `c` and `d`: "type .u32"
# `c` and `d`: "type .u32", a 32-bit integer register
probe bfi-start-s32                          ok  'bfi.b32 %r, %r, %r, %s, %r;'
probe bfi-start-b32                          ok  'bfi.b32 %r, %r, %r, %br, %r;'
probe bfi-length-s32                         ok  'bfi.b32 %r, %r, %r, %r, %s;'
probe bfi-length-b32                         ok  'bfi.b64 %d, %d, %d, %r, %br;'
probe bfi-start-u16                          err 'bfi.b32 %r, %r, %r, %h, %r;'
probe bfi-length-u16                         err 'bfi.b32 %r, %r, %r, %r, %h;'
probe bfi-start-b16                          err 'bfi.b32 %r, %r, %r, %bh, %r;'
probe bfi-start-u8                           err 'bfi.b32 %r, %r, %r, %b, %r;'
probe bfi-start-u64                          err 'bfi.b32 %r, %r, %r, %d, %r;'
probe bfi-b64-start-u64                      err 'bfi.b64 %d, %d, %d, %d, %r;'
probe bfi-b64-length-b64                     err 'bfi.b64 %d, %d, %d, 1, %bd;'
probe bfi-start-f32                          err 'bfi.b32 %r, %r, %r, %f, %r;'
probe bfi-length-f32                         err 'bfi.b32 %r, %r, %r, %r, %f;'
probe bfi-start-half-pair                    err 'bfi.b32 %r, %r, %r, %hx, %r;'
probe bfi-length-half-pair                   err 'bfi.b32 %r, %r, %r, %r, %hx;'
probe bfi-start-pred                         err 'bfi.b32 %r, %r, %r, %p, %r;'
probe bfi-length-pred                        err 'bfi.b32 %r, %r, %r, %r, %p;'
probe bfi-start-not-pred                     err 'bfi.b32 %r, %r, %r, !%p, %r;'
probe bfi-source-not-pred                    err 'bfi.b32 %r, !%p, %r, %r, %r;'
probe bfi-start-special-register             err 'bfi.b32 %r, %r, %r, %laneid, %r;'
probe bfi-special-register                   err 'bfi.b32 %r, %laneid, %r, %r, %r;'
probe bfi-base-special-register              err 'bfi.b32 %r, %r, %laneid, %r, %r;'
probe bfi-start-vector                       err 'bfi.b32 %r, %r, %r, %w, %r;'
probe bfi-length-vector                      err 'bfi.b32 %r, %r, %r, %r, %w;'
# Constants: `a` and `b` any constant of the size, its low bits; `c` and `d` "restricted to the 8-bit value range 0..255"
probe bfi-constants                          ok  'bfi.b32 %r, 1, 2, 3, 4;'
probe bfi-constant-source                    ok  'bfi.b32 %r, 5, %r, %r, %r;'
probe bfi-constant-base                      ok  'bfi.b32 %r, %r, 5, %r, %r;'
probe bfi-64-constants                       ok  'bfi.b64 %d, 0xdeadbeefcafef00d, -1, 60, 8;'
probe bfi-negative-source                    ok  'bfi.b32 %r, -1, %r, %r, %r;'
probe bfi-constant-too-big                   ok  'bfi.b32 %r, 0x100000001, %r, %r, %r;'
probe bfi-base-too-big                       ok  'bfi.b32 %r, %r, 0x100000001, %r, %r;'
probe bfi-warp-size                          ok  'bfi.b32 %r, WARP_SZ, WARP_SZ, %r, %r;'
probe bfi-field-warp-size                    ok  'bfi.b32 %r, %r, %r, WARP_SZ, WARP_SZ;'
probe bfi-field-255                          ok  'bfi.b32 %r, %r, %r, 255, 255;'
probe bfi-field-zero                         ok  'bfi.b64 %d, %d, %d, 0, 0;'
probe bfi-start-256                          err 'bfi.b32 %r, %r, %r, 256, %r;'
probe bfi-length-256                         err 'bfi.b32 %r, %r, %r, %r, 256;'
probe bfi-b64-start-256                      err 'bfi.b64 %d, %d, %d, 256, 8;'
probe bfi-length-300                         err 'bfi.b64 %d, %d, %d, %r, 300;'
probe bfi-start-negative                     err 'bfi.b32 %r, %r, %r, -1, %r;'
probe bfi-length-negative                    err 'bfi.b32 %r, %r, %r, %r, -1;'
probe bfi-start-wide                         err 'bfi.b32 %r, %r, %r, 0x100000001, %r;'
probe bfi-start-sign                         err 'bfi.b32 %r, %r, %r, 0x80000000, %r;'
probe bfi-start-all-ones                     err 'bfi.b32 %r, %r, %r, 0xffffffff, %r;'
probe bfi-length-287                         err 'bfi.b32 %r, %r, %r, %r, 0x11f;'
probe bfi-start-expression                   ok  'bfi.b32 %r, %r, %r, (256-1), %r;'
probe bfi-start-negative-zero                ok  'bfi.b32 %r, %r, %r, -0, %r;'
probe bfi-start-unsigned                     ok  'bfi.b32 %r, %r, %r, 5U, %r;'
probe bfi-start-unsigned-cast                ok  'bfi.b32 %r, %r, %r, (.u64)5, %r;'
probe bfi-start-shift                        err 'bfi.b32 %r, %r, %r, (1<<8), %r;'
probe bfi-start-decimal                      err 'bfi.b32 %r, %r, %r, 1.0, %r;'
probe bfi-length-single                      err 'bfi.b32 %r, %r, %r, %r, 0f3F800000;'
probe bfi-single-source                      ok  'bfi.b32 %r, 0f3F800000, %r, %r, %r;'
probe bfi-single-base                        ok  'bfi.b32 %r, %r, 0f3F800000, %r, %r;'
probe bfi-double-constant                    ok  'bfi.b64 %d, 0d3FF0000000000000, %d, 1, 2;'
probe bfi-decimal-source                     ok  'bfi.b64 %d, 1.5, %d, 1, 2;'
# Other operands
# DEVICE: D26. With `.b32` the device gives `b` where `c` is in a component other than the first (`scripts/probes/bfi.py`).
probe bfi-components                         ok  'bfi.b32 %v.x, %v.y, %v.z, %v.w, %v.x;'
probe bfi-components-start-first             ok  'bfi.b32 %v.y, %v.z, %v.w, %v.x, %v.y;'
probe bfi-64-component                       ok  'bfi.b64 %vd.x, %vd.y, %vd.x, 3, 7;'
# DEVICE: D26
probe bfi-component-start                    ok  'bfi.b32 %r, %r, %r, %vb.y, %r;'
# DEVICE: D26
probe bfi-component-start-w                  ok  'bfi.b32 %r, %r, %r, %v.w, 8;'
probe bfi-component-start-first              ok  'bfi.b32 %r, %r, %r, %vb.x, %r;'
probe bfi-component-length                   ok  'bfi.b32 %r, %r, %r, %r, %v.w;'
# `c` and `d` in a component of a vector register of another size: not a `.u32` operand
probe bfi-start-64-component                 err 'bfi.b32 %r, %r, %r, %vd.y, %r;'
probe bfi-length-64-component                err 'bfi.b32 %r, %r, %r, %r, %vd.x;'
probe bfi-start-16-component                 err 'bfi.b32 %r, %r, %r, %vh.y, %r;'
probe bfi-b64-start-64-component             err 'bfi.b64 %d, %d, %d, %vd.x, %r;'
probe bfi-same-registers                     ok  'bfi.b32 %r, %r, %r, %r, %r;'
probe bfi-bucket                             err 'bfi.b32 _, %r, %r, %r, %r;'
probe bfi-constant-destination               err 'bfi.b32 0, %r, %r, %r, %r;'
probe bfi-vector-register                    err 'bfi.b32 %w, %w, %w, %r, %r;'
probe bfi-four-operands                      err 'bfi.b32 %r, %r, %r, %r;'
probe bfi-six-operands                       err 'bfi.b32 %r, %r, %r, %r, %r, %r;'
probe bfi-address-operand                    err 'bfi.b32 %r, [%r], %r, %r, %r;'
probe bfi-start-address                      err 'bfi.b32 %r, %r, %r, [%r], %r;'
probe bfi-vector-operand                     err 'bfi.b32 %r, {%r, %r2}, %r, %r, %r;'
probe bfi-variable                           err 'bfi.b64 %d, g, %d, 1, 2;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe bfi-variable-offset                    ok  'bfi.b64 %d, g+4, %d, 1, 2;'
# STRICTER: the same as `b`
probe bfi-base-variable-offset               ok  'bfi.b64 %d, %d, g+4, 1, 2;'
# STRICTER: the same as `c`
probe bfi-start-variable-offset              ok  'bfi.b32 %r, %r, %r, g+4, %r;'
# STRICTER: the same as `d`
probe bfi-length-variable-offset             ok  'bfi.b32 %r, %r, %r, %r, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe bfi-function                           ok  'bfi.b64 %d, inc, %d, 1, 2;'
# STRICTER: the same as `b`
probe bfi-base-function                      ok  'bfi.b64 %d, %d, inc, 1, 2;'
# STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
probe bfi-kernel                             ok  'bfi.b32 %r, k, %r, %r, %r;'
probe bfi-start-function                     err 'bfi.b32 %r, %r, %r, inc, %r;'
probe bfi-length-kernel                      err 'bfi.b32 %r, %r, %r, %r, k;'
# Guards, and writes to a component of a vector register
probe bfi-guard                              ok  '@%p bfi.b32 %r, %r, %r, %r, %r;'
probe bfi-guard-negated                      ok  '@!%p bfi.b64 %d, %d, %d, 1, 2;'
probe bfi-guard-component-source             ok  '@%p bfi.b32 %r, %v.x, %v.y, %r, %r;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/bfi.py`).
probe bfi-guard-component                    ok  '@%p bfi.b32 %v.y, %r, %r, %r, %r;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe bfi-guard-first-component              ok  '@%p bfi.b32 %v.x, %r, %r, %r, %r;'
# DEVICE: D1
probe bfi-guard-64-component                 ok  '@!%p bfi.b64 %vd.y, %d, %d, 1, 2;'
# the operands are checked before the guard and before D26
probe bfi-guard-not-ptx                      err '@%p bfi.b32 %v.y, %d, %r, %r, %r;'
probe bfi-guard-constant-not-ptx             err '@%p bfi.b32 %v.y, %r, %r, 256, %r;'
# DEVICE: D1 and D26
probe bfi-guard-component-start              ok  '@%p bfi.b32 %v.x, %r, %r, %v.y, %r;'
# More constants and registers: floating-point constants of another size, floating-point registers, expressions as `c`
probe bfi-decimal-b32                        err 'bfi.b32 %r, 1.5, %r, %r, %r;'
probe bfi-double-constant-b32                err 'bfi.b32 %r, %r, 0d3FF0000000000000, %r, %r;'
probe bfi-single-constant-b64                err 'bfi.b64 %d, 0f3F800000, %d, 1, 2;'
probe bfi-double-registers                   ok  'bfi.b64 %fd, %fd, %fd, 1, 2;'
probe bfi-float-registers                    ok  'bfi.b32 %f, %f, %f, %r, %r;'
probe bfi-start-masked                       ok  'bfi.b32 %r, %r, %r, (0-1)&255, %r;'
probe bfi-start-complement                   err 'bfi.b32 %r, %r, %r, ~0xffffff00, %r;'
probe bfi-start-signed-cast                  err 'bfi.b32 %r, %r, %r, (.s64)-1, %r;'
probe bfi-length-double                      err 'bfi.b64 %d, %d, %d, 1, 0d3FF0000000000000;'
probe bfi-start-float-component              err 'bfi.b32 %r, %r, %r, %vf.x, %r;'
probe bfi-a-vector-component-float           ok  'bfi.b32 %r, %vf.y, %r, %r, %r;'
probe bfi-half-component-source              err 'bfi.b32 %r, %vh.x, %r, %r, %r;'

## bmsk (9.7.1.23); examples in Tests/Instructions/Bmsk.lean

# The mode and the type: `.mode = { .clamp, .wrap }`, then `.b32`
probe bmsk-clamp                               ok  'bmsk.clamp.b32 %r, %r, %r2;'
probe bmsk-wrap                                ok  'bmsk.wrap.b32 %br, %br, %br;'
# the examples of the section, `bmsk.clamp.b32 rd, ra, rb;` and `bmsk.wrap.b32 rd, 1, 2;`
probe bmsk-example-clamp                       ok  'bmsk.clamp.b32 %br, %r, %s;'
probe bmsk-example-wrap                        ok  'bmsk.wrap.b32 %r, 1, 2;'
# a mode is required: "Clamp modifier required for instruction 'bmsk'"
probe bmsk-no-mode                             err 'bmsk.b32 %r, %r, %r;'
# one mode: "Multiple clamp modifiers specified"
probe bmsk-two-modes                           err 'bmsk.clamp.wrap.b32 %r, %r, %r;'
probe bmsk-modes-reversed                      err 'bmsk.wrap.clamp.b32 %r, %r, %r;'
probe bmsk-mode-twice                          err 'bmsk.clamp.clamp.b32 %r, %r, %r;'
probe bmsk-mode-after-type-twice               err 'bmsk.wrap.b32.wrap %r, %r, %r;'
# STRICTER: the syntax has the mode before the type
probe bmsk-type-first                          ok  'bmsk.b32.clamp %r, %r, %r;'
# STRICTER: the same
probe bmsk-type-first-wrap                     ok  'bmsk.b32.wrap %r, %r, %r;'
# the type is required: "Unexpected instruction types specified for 'bmsk'"
probe bmsk-no-type                             err 'bmsk.clamp %r, %r, %r;'
probe bmsk-nothing                             err 'bmsk %r, %r, %r;'
# not the type of the syntax
probe bmsk-u32                                 err 'bmsk.clamp.u32 %r, %r, %r;'
probe bmsk-s32                                 err 'bmsk.wrap.s32 %s, %s, %s;'
probe bmsk-b64                                 err 'bmsk.clamp.b64 %bd, %r, %r;'
probe bmsk-b16                                 err 'bmsk.clamp.b16 %bh, %r, %r;'
probe bmsk-f32                                 err 'bmsk.clamp.f32 %f, %r, %r;'
probe bmsk-pred                                err 'bmsk.clamp.pred %p, %r, %r;'
probe bmsk-type-twice                          err 'bmsk.wrap.b32.b32 %r, %r, %r;'
probe bmsk-sat                                 err 'bmsk.sat.b32 %r, %r, %r;'
probe bmsk-clamp-sat                           err 'bmsk.clamp.sat.b32 %r, %r, %r;'
probe bmsk-direction                           err 'bmsk.l.clamp.b32 %r, %r, %r;'
# `d`, `a` and `b`: a register of `.b32`, `.u32` or `.s32`; `ptxas` refuses a floating-point register, which a `.b32` operand would take by 5.2.1: "Arguments mismatch for instruction 'bmsk'"
probe bmsk-unsigned-registers                  ok  'bmsk.clamp.b32 %r, %r, %r2;'
probe bmsk-signed-registers                    ok  'bmsk.wrap.b32 %s, %s, %s;'
probe bmsk-bit-registers                       ok  'bmsk.clamp.b32 %br, %br, %br;'
probe bmsk-mixed-registers                     ok  'bmsk.wrap.b32 %s, %br, %r;'
probe bmsk-float-destination                   err 'bmsk.clamp.b32 %f, %r, %r;'
probe bmsk-float-position                      err 'bmsk.clamp.b32 %r, %f, %r;'
probe bmsk-float-width                         err 'bmsk.wrap.b32 %r, %r, %f;'
probe bmsk-half-pair-destination               err 'bmsk.clamp.b32 %hx, %r, %r;'
probe bmsk-half-pair-position                  err 'bmsk.clamp.b32 %r, %hx, %r;'
probe bmsk-half-pair-width                     err 'bmsk.clamp.b32 %r, %r, %hx;'
probe bmsk-wide-destination                    err 'bmsk.clamp.b32 %d, %r, %r;'
probe bmsk-wide-position                       err 'bmsk.clamp.b32 %r, %d, %r;'
probe bmsk-wide-width                          err 'bmsk.wrap.b32 %r, %r, %bd;'
probe bmsk-narrow-destination                  err 'bmsk.clamp.b32 %sh, %r, %r;'
probe bmsk-narrow-position                     err 'bmsk.clamp.b32 %r, %h, %r;'
probe bmsk-narrow-width                        err 'bmsk.wrap.b32 %r, %r, %bh;'
probe bmsk-byte-position                       err 'bmsk.clamp.b32 %r, %b, %r;'
probe bmsk-predicate-destination               err 'bmsk.clamp.b32 %p, %r, %r;'
probe bmsk-predicate-position                  err 'bmsk.clamp.b32 %r, %p, %r;'
probe bmsk-predicate-width                     err 'bmsk.clamp.b32 %r, %r, %p;'
probe bmsk-b128-position                       err 'bmsk.clamp.b32 %r, %q, %r;'
# Constants as `a` and `b`: an integer constant, of which the low 32 bits are read (4.5.1); `a >= 32` and `b >= 32` compare them as an unsigned number (`scripts/probes/bmsk.py`)
probe bmsk-constant-position                   ok  'bmsk.clamp.b32 %r, 5, %r;'
probe bmsk-constant-width                      ok  'bmsk.clamp.b32 %r, %r, 33;'
probe bmsk-negative-position                   ok  'bmsk.clamp.b32 %r, -1, %r;'
probe bmsk-negative-width                      ok  'bmsk.wrap.b32 %r, %r, -33;'
probe bmsk-wide-constants                      ok  'bmsk.clamp.b32 %r, 4294967301, 0x100000020;'
probe bmsk-largest-constant                    ok  'bmsk.clamp.b32 %r, 18446744073709551615, 1;'
probe bmsk-smallest-constant                   ok  'bmsk.wrap.b32 %r, -9223372036854775808, 1;'
probe bmsk-warp-size                           ok  'bmsk.clamp.b32 %r, WARP_SZ, WARP_SZ;'
probe bmsk-unsigned-shift                      ok  'bmsk.clamp.b32 %r, 5U, (1<<3);'
probe bmsk-negative-zero-complement            ok  'bmsk.wrap.b32 %r, -0, ~0;'
# a floating-point constant: "Arguments mismatch for instruction 'bmsk'"
probe bmsk-single-position                     err 'bmsk.clamp.b32 %r, 0f3F800000, %r;'
probe bmsk-single-width                        err 'bmsk.clamp.b32 %r, %r, 0f00000005;'
probe bmsk-double-position                     err 'bmsk.clamp.b32 %r, 0d3FF0000000000000, 1;'
probe bmsk-decimal-position                    err 'bmsk.wrap.b32 %r, 1.5, 3;'
probe bmsk-constant-destination                err 'bmsk.clamp.b32 0, %r, %r;'
# Other operands
# components of vector registers, any of them, as `d`, `a` and `b`
probe bmsk-components                          ok  'bmsk.clamp.b32 %v.y, %v.z, %v.w;'
probe bmsk-component-sources                   ok  'bmsk.wrap.b32 %r, %vb.y, %w.x;'
probe bmsk-component-destination               ok  'bmsk.wrap.b32 %w.y, 1, 2;'
probe bmsk-float-component                     err 'bmsk.clamp.b32 %r, %vf.x, 3;'
probe bmsk-64-component                        err 'bmsk.clamp.b32 %r, %vd.x, 3;'
probe bmsk-16-component                        err 'bmsk.clamp.b32 %r, %vh.y, 3;'
probe bmsk-same-registers                      ok  'bmsk.clamp.b32 %r, %r, %r;'
# "Result discard mode is not allowed for instruction 'bmsk'"
probe bmsk-bucket                              err 'bmsk.clamp.b32 _, %r, %r;'
probe bmsk-vector-register                     err 'bmsk.clamp.b32 %w, %w, %w;'
probe bmsk-two-operands                        err 'bmsk.clamp.b32 %r, %r;'
probe bmsk-four-operands                       err 'bmsk.clamp.b32 %r, %r, %r, %r2;'
probe bmsk-address-operand                     err 'bmsk.clamp.b32 %r, [%r], %r;'
probe bmsk-vector-operand                      err 'bmsk.clamp.b32 %r, {%r, %r2}, %r;'
probe bmsk-variable                            err 'bmsk.clamp.b32 %r, g, 3;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe bmsk-variable-offset                     ok  'bmsk.clamp.b32 %r, g+4, 3;'
# STRICTER: the same as `b`
probe bmsk-width-variable-offset               ok  'bmsk.wrap.b32 %r, 3, g+4;'
probe bmsk-function                            err 'bmsk.clamp.b32 %r, inc, 3;'
probe bmsk-kernel                              err 'bmsk.clamp.b32 %r, %r, k;'
# "Special register argument not allowed for instruction 'bmsk'"
probe bmsk-special-register                    err 'bmsk.clamp.b32 %r, %laneid, %r;'
probe bmsk-not-pred                            err 'bmsk.clamp.b32 %r, !%p, 3;'
# Guards, and writes to a component of a vector register
probe bmsk-guard                               ok  '@%p bmsk.clamp.b32 %r, %r, %r2;'
probe bmsk-guard-negated                       ok  '@!%p bmsk.wrap.b32 %r, 1, 2;'
probe bmsk-guard-component-source              ok  '@%p bmsk.clamp.b32 %r, %v.x, %v.y;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/bmsk.py`).
probe bmsk-guard-component                     ok  '@%p bmsk.clamp.b32 %v.y, %r, %r;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe bmsk-guard-first-component               ok  '@!%p bmsk.wrap.b32 %w.x, %r, %r;'
# the operands are checked before the guard
probe bmsk-guard-not-ptx                       err '@%p bmsk.clamp.b32 %v.y, %f, %r;'
probe bmsk-guard-no-mode                       err '@%p bmsk.b32 %v.y, %r, %r;'

## dp4a (9.7.1.24); examples in Tests/Instructions/Dp4a.lean

probe dp4a-u32-u32                           ok  'dp4a.u32.u32 %r, %r, %r2, %r;'
probe dp4a-u32-s32                           ok  'dp4a.u32.s32 %s, %r, %s, %s;'
probe dp4a-s32-u32                           ok  'dp4a.s32.u32 %s, %s, %r, %s;'
probe dp4a-s32-s32                           ok  'dp4a.s32.s32 %s, %s, %s, %s;'
probe dp4a-one-type                          err 'dp4a.u32 %r, %r, %r2, %r;'
probe dp4a-no-type                           err 'dp4a %r, %r, %r2, %r;'
probe dp4a-three-types                       err 'dp4a.u32.u32.u32 %r, %r, %r2, %r;'
probe dp4a-b32                               err 'dp4a.b32.b32 %br, %br, %br, %br;'
probe dp4a-b32-second                        err 'dp4a.u32.b32 %r, %r, %br, %r;'
probe dp4a-u16                               err 'dp4a.u16.u16 %r, %r, %r2, %r;'
probe dp4a-u8                                err 'dp4a.u8.u8 %r, %r, %r2, %r;'
probe dp4a-s64                               err 'dp4a.s64.s64 %d, %d, %d, %d;'
probe dp4a-f32                               err 'dp4a.f32.f32 %f, %f, %f, %f;'
probe dp4a-sat                               err 'dp4a.u32.u32.sat %r, %r, %r2, %r;'
probe dp4a-sat-first                         err 'dp4a.sat.s32.s32 %s, %s, %s, %s;'
probe dp4a-lo                                err 'dp4a.lo.u32.u32 %r, %r, %r2, %r;'
# Operands: registers of 32 bits of an integer or bit-size type (5.2.1), components of
# vector registers of such a type, and integer constants, in every place, whatever the types
probe dp4a-bits-registers                    ok  'dp4a.u32.u32 %br, %br, %br, %br;'
probe dp4a-signed-registers                  ok  'dp4a.u32.u32 %s, %s, %s, %s;'
probe dp4a-unsigned-registers                ok  'dp4a.s32.s32 %r, %r, %r, %r;'
probe dp4a-mixed-registers                   ok  'dp4a.u32.s32 %r, %br, %s, %r;'
probe dp4a-wide-destination                  err 'dp4a.u32.u32 %d, %r, %r2, %r;'
probe dp4a-wide-a                            err 'dp4a.u32.u32 %r, %d, %r2, %r;'
probe dp4a-wide-c                            err 'dp4a.s32.s32 %s, %s, %s, %bd;'
probe dp4a-narrow-source                     err 'dp4a.u32.u32 %r, %h, %r2, %r;'
probe dp4a-narrow-signed                     err 'dp4a.s32.s32 %s, %s, %sh, %s;'
probe dp4a-float-register                    err 'dp4a.u32.u32 %r, %r, %f, %r;'
probe dp4a-float-destination                 err 'dp4a.u32.u32 %f, %r, %r2, %r;'
probe dp4a-float-c                           err 'dp4a.u32.u32 %r, %r, %r2, %f;'
probe dp4a-predicate-source                  err 'dp4a.u32.u32 %r, %p, %r2, %r;'
probe dp4a-half-pair-register                ok  'dp4a.u32.u32 %r, %hx, %r2, %r;'   # STRICTER
probe dp4a-constants                         ok  'dp4a.u32.u32 %r, 1, 2, 3;'
probe dp4a-negative-constants                ok  'dp4a.s32.s32 %s, -1, -128, -5;'
probe dp4a-negative-c-u32                    ok  'dp4a.u32.u32 %r, %r, %r2, -1;'
probe dp4a-constant-beyond-32                ok  'dp4a.u32.s32 %r, 8589934591, %r2, %r;'
probe dp4a-warp-size                         ok  'dp4a.u32.u32 %r, %r, %r2, WARP_SZ;'
probe dp4a-float-constant                    err 'dp4a.u32.u32 %r, 1.5, %r2, %r;'
probe dp4a-single-constant                   err 'dp4a.u32.u32 %r, %r, %r2, 0f3F800000;'
probe dp4a-component-operands                ok  'dp4a.u32.u32 %v.x, %v.y, %v.z, %v.w;'
probe dp4a-component-v2                      ok  'dp4a.s32.u32 %w.x, %w.y, %r, %vb.x;'
probe dp4a-component-wide                    err 'dp4a.u32.u32 %vd.x, %r, %r2, %r;'
probe dp4a-bucket                            err 'dp4a.u32.u32 _, %r, %r2, %r;'
probe dp4a-special-register                  err 'dp4a.u32.u32 %r, %r, %r2, %laneid;'
probe dp4a-not-predicate                     err 'dp4a.u32.u32 %r, !%p, %r2, %r;'
probe dp4a-three-operands                    err 'dp4a.u32.u32 %r, %r, %r2;'
probe dp4a-five-operands                     err 'dp4a.u32.u32 %r, %r, %r2, %r, %r;'
probe dp4a-vector-register                   err 'dp4a.u32.u32 %r, %w, %r2, %r;'
probe dp4a-address-operand                   err 'dp4a.u32.u32 %r, [%r], %r2, %r;'
probe dp4a-variable                          err 'dp4a.u32.u32 %r, %r, %r2, g;'
probe dp4a-variable-offset                   ok  'dp4a.u32.u32 %r, %r, %r2, g+4;'   # STRICTER
probe dp4a-function                          ok  'dp4a.u32.u32 %r, %r, inc, %r;'   # STRICTER
probe dp4a-kernel                            ok  'dp4a.u32.u32 %r, k, %r2, %r;'   # STRICTER
# Guards, and writes to a component of a vector register
probe dp4a-guard                             ok  '@%p dp4a.u32.u32 %r, %r, 3, %r;'
probe dp4a-guard-negated                     ok  '@!%p dp4a.s32.s32 %s, %s, %s, %s;'
probe dp4a-guard-component-source            ok  '@%p dp4a.u32.s32 %r, %v.y, %r, %vb.x;'
probe dp4a-guard-component                   ok  '@%p dp4a.u32.u32 %w.y, %r, %r2, %r;'   # DEVICE: D1
probe dp4a-guard-first-component             ok  '@!%p dp4a.s32.u32 %w.x, %s, %r, %s;'   # DEVICE: D1
probe dp4a-guard-not-ptx                     err '@%p dp4a.u32.u32 %w.y, %f, %r2, %r;'

## dp2a (9.7.1.25); examples in Tests/Instructions/Dp2a.lean

probe dp2a-lo-u32-u32                          ok  'dp2a.lo.u32.u32 %r, %r, %r2, %r;'
probe dp2a-lo-u32-s32                          ok  'dp2a.lo.u32.s32 %s, %r, %s, %s;'
probe dp2a-lo-s32-u32                          ok  'dp2a.lo.s32.u32 %s, %s, %r, %s;'
probe dp2a-lo-s32-s32                          ok  'dp2a.lo.s32.s32 %s, %s, %s, %s;'
probe dp2a-hi-u32-u32                          ok  'dp2a.hi.u32.u32 %r, %r, %r2, %r;'
probe dp2a-hi-u32-s32                          ok  'dp2a.hi.u32.s32 %s, %r, %s, %s;'
probe dp2a-hi-s32-u32                          ok  'dp2a.hi.s32.u32 %s, %s, %r, %s;'
probe dp2a-hi-s32-s32                          ok  'dp2a.hi.s32.s32 %s, %s, %s, %s;'
probe dp2a-no-mode                             err 'dp2a.u32.u32 %r, %r, %r2, %r;'
probe dp2a-mode-last                           err 'dp2a.u32.u32.lo %r, %r, %r2, %r;'
probe dp2a-mode-between                        err 'dp2a.u32.hi.u32 %r, %r, %r2, %r;'
probe dp2a-two-modes                           err 'dp2a.lo.hi.u32.u32 %r, %r, %r2, %r;'
probe dp2a-mode-twice                          err 'dp2a.lo.lo.u32.u32 %r, %r, %r2, %r;'
probe dp2a-mode-only                           err 'dp2a.lo %r, %r, %r2, %r;'
probe dp2a-one-type                            err 'dp2a.lo.u32 %r, %r, %r2, %r;'
probe dp2a-three-types                         err 'dp2a.hi.u32.u32.u32 %r, %r, %r2, %r;'
probe dp2a-other-mode                          err 'dp2a.mid.u32.u32 %r, %r, %r2, %r;'
probe dp2a-upper-case-mode                     err 'dp2a.LO.u32.u32 %r, %r, %r2, %r;'
probe dp2a-b32                                 err 'dp2a.lo.b32.b32 %br, %br, %br, %br;'
probe dp2a-b32-second                          err 'dp2a.hi.u32.b32 %r, %r, %br, %r;'
probe dp2a-u16                                 err 'dp2a.lo.u16.u32 %r, %r, %r2, %r;'
probe dp2a-u16-u8                              err 'dp2a.lo.u16.u8 %r, %r, %r2, %r;'
probe dp2a-s64                                 err 'dp2a.hi.s64.s64 %d, %d, %d, %d;'
probe dp2a-sat                                 err 'dp2a.lo.u32.u32.sat %r, %r, %r2, %r;'
probe dp2a-sat-first                           err 'dp2a.sat.lo.s32.s32 %s, %s, %s, %s;'
# Operands: registers of 32 bits of an integer or bit-size type (5.2.1), components of
# vector registers of such a type, and integer constants, in every place, whatever the types
probe dp2a-bits-registers                      ok  'dp2a.hi.u32.u32 %br, %br, %br, %br;'
probe dp2a-signed-registers                    ok  'dp2a.lo.u32.u32 %s, %s, %s, %s;'
probe dp2a-unsigned-registers                  ok  'dp2a.hi.s32.s32 %r, %r, %r, %r;'
probe dp2a-mixed-registers                     ok  'dp2a.hi.u32.s32 %r, %br, %s, %r;'
probe dp2a-wide-destination                    err 'dp2a.lo.u32.u32 %d, %r, %r2, %r;'
probe dp2a-wide-a                              err 'dp2a.lo.u32.u32 %r, %d, %r2, %r;'
probe dp2a-wide-c                              err 'dp2a.hi.s32.s32 %s, %s, %s, %bd;'
probe dp2a-narrow-source                       err 'dp2a.lo.u32.u32 %r, %h, %r2, %r;'
probe dp2a-narrow-signed                       err 'dp2a.lo.s32.s32 %s, %s, %sh, %s;'
probe dp2a-float-register                      err 'dp2a.lo.u32.u32 %r, %r, %f, %r;'
probe dp2a-float-destination                   err 'dp2a.lo.u32.u32 %f, %r, %r2, %r;'
probe dp2a-float-c                             err 'dp2a.hi.u32.u32 %r, %r, %r2, %f;'
probe dp2a-predicate-source                    err 'dp2a.lo.u32.u32 %r, %p, %r2, %r;'
probe dp2a-half-pair-register                  ok  'dp2a.lo.u32.u32 %r, %hx, %r2, %r;'   # STRICTER
probe dp2a-constants                           ok  'dp2a.lo.u32.u32 %r, 1, 2, 3;'
probe dp2a-negative-constants                  ok  'dp2a.hi.s32.s32 %s, -1, -128, -5;'
probe dp2a-negative-c-u32                      ok  'dp2a.lo.u32.u32 %r, %r, %r2, -1;'
probe dp2a-constant-beyond-32                  ok  'dp2a.lo.u32.s32 %r, 8589934591, %r2, %r;'
probe dp2a-warp-size                           ok  'dp2a.hi.u32.u32 %r, %r, %r2, WARP_SZ;'
probe dp2a-float-constant                      err 'dp2a.lo.u32.u32 %r, 1.5, %r2, %r;'
probe dp2a-single-constant                     err 'dp2a.lo.u32.u32 %r, %r, %r2, 0f3F800000;'
probe dp2a-component-operands                  ok  'dp2a.hi.u32.u32 %v.x, %v.y, %v.z, %v.w;'
probe dp2a-component-v2                        ok  'dp2a.lo.s32.u32 %w.x, %w.y, %r, %vb.x;'
probe dp2a-component-wide                      err 'dp2a.lo.u32.u32 %vd.x, %r, %r2, %r;'
probe dp2a-bucket                              err 'dp2a.lo.u32.u32 _, %r, %r2, %r;'
probe dp2a-special-register                    err 'dp2a.lo.u32.u32 %r, %r, %r2, %laneid;'
probe dp2a-not-predicate                       err 'dp2a.lo.u32.u32 %r, !%p, %r2, %r;'
probe dp2a-three-operands                      err 'dp2a.lo.u32.u32 %r, %r, %r2;'
probe dp2a-five-operands                       err 'dp2a.lo.u32.u32 %r, %r, %r2, %r, %r;'
probe dp2a-vector-register                     err 'dp2a.lo.u32.u32 %r, %w, %r2, %r;'
probe dp2a-address-operand                     err 'dp2a.lo.u32.u32 %r, [%r], %r2, %r;'
probe dp2a-variable                            err 'dp2a.lo.u32.u32 %r, %r, %r2, g;'
probe dp2a-variable-offset                     ok  'dp2a.lo.u32.u32 %r, %r, %r2, g+4;'   # STRICTER
probe dp2a-function                            ok  'dp2a.lo.u32.u32 %r, %r, inc, %r;'   # STRICTER
probe dp2a-kernel                              ok  'dp2a.hi.u32.u32 %r, k, %r2, %r;'   # STRICTER
# Guards, and writes to a component of a vector register
probe dp2a-guard                               ok  '@%p dp2a.lo.u32.u32 %r, %r, 3, %r;'
probe dp2a-guard-negated                       ok  '@!%p dp2a.hi.s32.s32 %s, %s, %s, %s;'
probe dp2a-guard-component-source              ok  '@%p dp2a.hi.u32.s32 %r, %v.y, %r, %vb.x;'
probe dp2a-guard-component                     ok  '@%p dp2a.hi.u32.u32 %w.y, %r, %r2, %r;'   # DEVICE: D1
probe dp2a-guard-first-component               ok  '@!%p dp2a.lo.s32.u32 %w.x, %s, %r, %s;'   # DEVICE: D1
probe dp2a-guard-not-ptx                       err '@%p dp2a.lo.u32.u32 %w.y, %f, %r2, %r;'

## selp (9.7.7.3); examples in Tests/Instructions/Selp.lean

probe selp-b16                                 ok  'selp.b16 %bh, %bh, %bh, %p;'
probe selp-b32                                 ok  'selp.b32 %br, %br, %br, %p;'
probe selp-b64                                 ok  'selp.b64 %bd, %bd, %bd, %p;'
probe selp-u16                                 ok  'selp.u16 %h, %h, %h, %p;'
probe selp-u32                                 ok  'selp.u32 %r, %r, %r2, %p;'
probe selp-u64                                 ok  'selp.u64 %d, %d, %d, %p;'
probe selp-s16                                 ok  'selp.s16 %sh, %sh, %sh, %p;'
probe selp-s32                                 ok  'selp.s32 %s, %s, %s, %p;'
probe selp-s64                                 ok  'selp.s64 %d, %d, %d, %p;'
probe selp-f32                                 ok  'selp.f32 %f, %f, %f, %p;'
probe selp-f64                                 ok  'selp.f64 %fd, %fd, %fd, %p;'
# the example of the section, `selp.s32 r0,r,g,p;`
probe selp-example                             ok  'selp.s32 %s, %s, %r, %p;'
# the example of the section, `@q selp.f32 f0,t,x,xp;`
probe selp-example-guard                       ok  '@%p2 selp.f32 %f, %f, %f, %p;'
probe selp-u8                                  err 'selp.u8 %b, %b, %b, %p;'
probe selp-b8                                  err 'selp.b8 %b, %b, %b, %p;'
probe selp-pred                                err 'selp.pred %p, %p, %p2, %p;'
probe selp-f16                                 err 'selp.f16 %fh, %fh, %fh, %p;'
probe selp-f16x2                               err 'selp.f16x2 %hx, %hx, %hx, %p;'
probe selp-bf16                                err 'selp.bf16 %bh, %bh, %bh, %p;'
probe selp-b128                                err 'selp.b128 %q, %q, %q, %p;'
probe selp-no-type                             err 'selp %r, %r, %r, %p;'
probe selp-type-twice                          err 'selp.u32.u32 %r, %r, %r, %p;'
probe selp-two-types                           err 'selp.s32.u32 %s, %s, %s, %p;'
probe selp-ftz                                 err 'selp.ftz.f32 %f, %f, %f, %p;'
probe selp-sat                                 err 'selp.sat.s32 %s, %s, %s, %p;'
probe selp-vector-modifier                     err 'selp.v2.u32 %w, %w, %w, %p;'
probe selp-not-a-type                          err 'selp.sync %r, %r, %r, %p;'
probe selp-mixed-registers                     ok  'selp.u32 %s, %r, %br, %p;'
probe selp-bit-float-registers                 ok  'selp.b32 %f, %br, %r, %p;'
probe selp-float-bit-registers                 ok  'selp.f32 %br, %f, %br, %p;'
probe selp-double-bit-registers                ok  'selp.f64 %bd, %fd, %bd, %p;'
probe selp-half-registers                      ok  'selp.b16 %fh, %sh, %h, %p;'
probe selp-half-pair-register                  ok  'selp.b32 %hx, %br, %hx, %p;'
probe selp-float-unsigned                      err 'selp.f32 %f, %r, %f, %p;'
probe selp-unsigned-float                      err 'selp.u32 %r, %f, %r, %p;'
probe selp-unsigned-float-destination          err 'selp.u32 %f, %r, %r, %p;'
probe selp-half-unsigned                       err 'selp.u16 %h, %fh, %h, %p;'
probe selp-double-unsigned                     err 'selp.u64 %d, %fd, %d, %p;'
probe selp-f32-half-pair-source                err 'selp.f32 %f, %hx, %f, %p;'
probe selp-f32-half-pair-destination           err 'selp.f32 %hx, %f, %f, %p;'
# STRICTER: an `.f16x2` register is not compatible with an integer type (5.2.1)
probe selp-unsigned-half-pair                  ok  'selp.u32 %r, %hx, %r, %p;'
# STRICTER: the same as the destination
probe selp-signed-half-pair-destination        ok  'selp.s32 %hx, %s, %s, %p;'
probe selp-component-source                    ok  'selp.u32 %r, %v.x, %w.y, %p;'
probe selp-component-destination               ok  'selp.u32 %v.y, %r, %r, %p;'
probe selp-component-float                     ok  'selp.f32 %vf.x, %vf.y, %f, %p;'
probe selp-component-bits                      ok  'selp.b64 %vd.x, %vd.y, %bd, %p;'
probe selp-wider-source                        err 'selp.u32 %r, %d, %r, %p;'
probe selp-wider-destination                   err 'selp.u32 %d, %r, %r, %p;'
probe selp-narrower-source                     err 'selp.u32 %r, %r, %h, %p;'
probe selp-narrower-type                       err 'selp.u16 %h, %r, %h, %p;'
probe selp-predicate-source                    err 'selp.u32 %r, %p, %r, %p;'
probe selp-predicate-destination               err 'selp.u32 %p, %r, %r, %p;'
probe selp-vector-register                     err 'selp.u32 %w, %w, %w, %p;'
probe selp-vector-source                       err 'selp.b32 %br, %vb, %br, %p;'
probe selp-special-register                    err 'selp.u32 %r, %laneid, %r, %p;'
probe selp-special-register-b                  err 'selp.u32 %r, %r, %tid.x, %p;'
probe selp-bucket                              err 'selp.u32 _, %r, %r, %p;'
probe selp-constant-destination                err 'selp.u32 0, %r, %r, %p;'
probe selp-constants                           ok  'selp.u32 %r, 1, 0, %p;'
probe selp-negative-constant                   ok  'selp.s32 %s, -1, %s, %p;'
probe selp-constant-too-big                    ok  'selp.b16 %bh, 70000, %bh, %p;'
probe selp-constant-wide                       ok  'selp.u32 %r, %r, 0x100000005, %p;'
probe selp-constant-warp-size                  ok  'selp.u32 %r, WARP_SZ, %r, %p;'
probe selp-single-constant                     ok  'selp.f32 %f, 0f3F800000, %f, %p;'
probe selp-single-constant-b32                 ok  'selp.b32 %br, %br, 0f7FC00001, %p;'
probe selp-double-constant                     ok  'selp.f64 %fd, 0d3FF0000000000000, %fd, %p;'
probe selp-double-constant-b64                 ok  'selp.b64 %bd, 0d7FF0000000000001, %bd, %p;'
probe selp-decimal-constants                   ok  'selp.f64 %fd, 1.5, -2.5, %p;'
probe selp-decimal-constant-f32                ok  'selp.f32 %f, 0.1, %f, %p;'
probe selp-double-constant-f32                 ok  'selp.f32 %f, %f, 0d3FB999999999999A, %p;'
probe selp-decimal-constant-b64                ok  'selp.b64 %bd, 1.5, %bd, %p;'
# STRICTER: a single-precision constant where a double is expected; ptxas accepts it, and what it makes of it was not looked at
probe selp-single-constant-f64                 ok  'selp.f64 %fd, 0f3F800000, %fd, %p;'
probe selp-integer-constant-f32                err 'selp.f32 %f, 1, %f, %p;'
probe selp-integer-constant-f64                err 'selp.f64 %fd, %fd, 0, %p;'
probe selp-single-constant-u32                 err 'selp.u32 %r, 0f3F800000, %r, %p;'
probe selp-decimal-constant-b32                err 'selp.b32 %br, 1.5, %br, %p;'
probe selp-double-constant-b32                 err 'selp.b32 %br, 0d3FF0000000000000, %br, %p;'
probe selp-single-constant-b64                 err 'selp.b64 %bd, 0f3F800000, %bd, %p;'
probe selp-single-constant-b16                 err 'selp.b16 %bh, 0f3F800000, %bh, %p;'
probe selp-decimal-constant-s64                err 'selp.s64 %d, 1.5, %d, %p;'
# STRICTER: the syntax of 9.7.7.3 has no {!} before c
probe selp-c-not-pred                          ok  'selp.u32 %r, %r, %r2, !%p;'
probe selp-c-constant                          ok  'selp.u32 %r, %r, %r2, 1;'
probe selp-c-zero                              ok  'selp.u32 %r, %r, %r2, 0;'
probe selp-c-wide                              ok  'selp.u32 %r, %r, %r2, 0x100000000;'
probe selp-c-negative                          ok  'selp.u32 %r, %r, %r2, -1;'
probe selp-c-warp-size                         ok  'selp.f32 %f, %f, %f, WARP_SZ;'
probe selp-c-single                            err 'selp.u32 %r, %r, %r2, 0f3F800000;'
probe selp-c-decimal                           err 'selp.u32 %r, %r, %r2, 1.0;'
probe selp-c-u32                               err 'selp.u32 %r, %r, %r2, %r;'
probe selp-c-u16                               err 'selp.u16 %h, %h, %h, %h;'
probe selp-c-b32                               err 'selp.b32 %br, %br, %br, %br;'
probe selp-c-component                         err 'selp.u32 %r, %r, %r2, %v.x;'
probe selp-c-special-register                  err 'selp.u32 %r, %r, %r2, %is_explicit_cluster;'
probe selp-c-bucket                            err 'selp.u32 %r, %r, %r2, _;'
probe selp-c-variable                          err 'selp.u32 %r, %r, %r2, g;'
probe selp-c-address                           err 'selp.u32 %r, %r, %r2, [%r];'
probe selp-three-operands                      err 'selp.u32 %r, %r, %p;'
probe selp-five-operands                       err 'selp.u32 %r, %r, %r, %p, %p;'
probe selp-pair-destination                    err 'selp.u32 %r|%p, %r, %r, %p;'
probe selp-address-operand                     err 'selp.u32 %r, [%r], %r, %p;'
probe selp-vector-operand                      err 'selp.u32 %r, {%r, %r2}, %r, %p;'
probe selp-variable                            err 'selp.u64 %d, g, %d, %p;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe selp-variable-offset                     ok  'selp.u64 %d, g+4, %d, %p;'
# STRICTER: the same as `b`, with `.u32`
probe selp-variable-offset-b                   ok  'selp.u32 %r, %r, g+4, %p;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe selp-function                            ok  'selp.u64 %d, inc, %d, %p;'
# STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
probe selp-kernel                              ok  'selp.u64 %d, %d, k, %p;'
# STRICTER: the same with `.b32`
probe selp-kernel-b32                          ok  'selp.b32 %br, k, %br, %p;'
probe selp-guard                               ok  '@%p2 selp.u32 %r, %r, %r2, %p;'
probe selp-guard-negated                       ok  '@!%p selp.f64 %fd, %fd, %fd, %p;'
probe selp-guard-same-predicate                ok  '@%p selp.u32 %r, %r, %r2, %p;'
probe selp-guard-component-source              ok  '@%p selp.u32 %r, %v.x, %r, %p2;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/selp.py`).
probe selp-guard-component                     ok  '@%p selp.u32 %v.y, %r, %r, %p2;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe selp-guard-first-component               ok  '@%p selp.u32 %v.x, %r, %r, %p2;'

## ld (9.7.10.8): an address register of less than 64 bits; examples in Tests/Instructions/Ld.lean
#
# "Addresses are zero-extended to the specified width as needed" (6.4.1). ptxas takes a
# register of 32, 16 or 8 bits in every named space but global memory, and rejects one of 32
# bits with global memory and with a generic address under 64-bit addressing ("Program uses
# 32-bit address ... conflicting with .address_size 64"); it takes 16 and 8 bits there.
probe ld-shared-r32                            ok  'ld.shared.u32 %r, [%r2];'
probe ld-shared-b32-r32                        ok  'ld.shared.b32 %r, [%r2];'
probe ld-shared-cta-r32-offset                 ok  'ld.shared::cta.u32 %r, [%r2+8];'
probe ld-shared-cluster-r32                    ok  'ld.shared::cluster.u32 %r, [%r2];'
probe ld-local-s32-negative                    ok  'ld.local.u32 %r, [%s+-4];'
probe ld-const-b32-offset                      ok  'ld.const.u32 %r, [%br+8];'
probe ld-shared-r32-offset-max                 ok  'ld.shared.u32 %r, [%r2+2147483647];'
probe ld-shared-r32-offset-min                 ok  'ld.shared.u32 %r, [%r2+-2147483648];'
# STRICTER: an offset outside the signed 32-bit range (6.4.1)
probe ld-shared-r32-offset-too-large           ok  'ld.shared.u32 %r, [%r2+2147483648];'
# PART: `ld.param` through a register
probe ld-param-r32                             ok  'ld.param.u32 %r, [%r2];'
# PART: `ld.param` through a register
probe ld-param-entry-r32                       ok  'ld.param::entry.u32 %r, [%r2+8];'
probe ld-generic-r32                           err 'ld.u32 %r, [%r2];'
probe ld-generic-s32-offset                    err 'ld.u32 %r, [%s+4];'
probe ld-global-b32-offset                     err 'ld.global.u32 %r, [%br+4];'
probe ld-shared-v4-r32                         ok  'ld.shared.v4.u32 %v, [%r2+16];'
probe ld-local-v2-r32                          ok  'ld.local.v2.u32 %w, [%r2];'
probe ld-global-v2-r32                         err 'ld.global.v2.u32 %w, [%r2];'
# PART: a vector with `.shared::cluster`
probe ld-shared-cluster-v2-r32                 ok  'ld.shared::cluster.v2.u32 %w, [%r2];'
# DEVICE: D31, an address register of 16 or 8 bits
probe ld-shared-u16                            ok  'ld.shared.u32 %r, [%h+8];'
# DEVICE: D31, an address register of 16 or 8 bits
probe ld-shared-s16                            ok  'ld.shared.u32 %r, [%sh];'
# DEVICE: D31, an address register of 16 or 8 bits
probe ld-shared-b16                            ok  'ld.shared.u32 %r, [%bh];'
# DEVICE: D31, an address register of 16 or 8 bits
probe ld-generic-u16                           ok  'ld.u32 %r, [%h];'
# DEVICE: D31, an address register of 16 or 8 bits
probe ld-const-u8                              ok  'ld.const.u32 %r, [%b+8];'
# DEVICE: D31, an address register of 16 or 8 bits
probe ld-generic-u8                            ok  'ld.u32 %r, [%b];'
probe ld-shared-float-register                 err 'ld.shared.u32 %r, [%f];'
probe ld-shared-b128-register                  err 'ld.shared.u32 %r, [%q];'
# STRICTER: an L2 eviction priority with a cache operator; the syntax has them on different lines
probe ld-l2-evict-cache-operator               ok  'ld.global.L2::evict_last.ca.v8.u32 {%r, %r, %r, %r, %r, %r, %r, %r}, [%d];'
probe ld-l1-evict-cache-operator               err 'ld.global.L1::evict_last.ca.u32 %r, [%d];'
# STRICTER: `.v8` goes with a 32-bit type and global memory
probe ld-param-entry-v8-u16                    ok  'ld.param::entry.v8.u16 {%h, %h, %h, %h, %h, %h, %h, %h}, [pbuf];'
probe ld-global-v8-u16                         err 'ld.global.v8.u16 {%h, %h, %h, %h, %h, %h, %h, %h}, [%d];'
# PART: `.param::func`
probef ld-param-func-cg-in-function            ok  'ld.param::func.cg.u32 %x, [a];'
# PART: `.param::func`
probef ld-param-func-register-in-function      ok  '.reg .u64 %rd; ld.param::func.u32 %x, [%rd];'
# PART: a load of 256 bits
probe ld-l2-evict-v8-u32                       ok  'ld.global.L2::evict_last.v8.u32 {%r, %r, %r, %r, %r, %r, %r, %r}, [%d];'
# STRICTER: with an L2 eviction priority the registers have the type of the instruction
probe ld-l2-evict-v8-u32-wide                  ok  'ld.global.L2::evict_last.v8.u32 {%d, %d, %d, %d, %d, %d, %d, %d}, [%d];'
# PART: a load of 256 bits
probe ld-v8-u32-wide                           ok  'ld.global.v8.u32 {%d, %d, %d, %d, %d, %d, %d, %d}, [%d];'
# STRICTER: a cache hint goes with a generic address of global memory, and `s` is `.shared`
probe ld-cache-hint-generic-shared-var         ok  'ld.L2::cache_hint.u32 %r, [s], %d;'
# STRICTER: a prefetch size goes with a generic address of global memory, and `l` is `.local`
probe ld-prefetch-generic-local-var            ok  'ld.L2::64B.u32 %r, [l];'
# PART: cache operators and hints
probe ld-cache-hint-generic-global-var         ok  'ld.L2::cache_hint.u32 %r, [g], %d;'
# STRICTER: `.relaxed` goes with global or shared memory, and `l` is `.local`
probe ld-relaxed-generic-local-var             ok  'ld.relaxed.cta.u32 %r, [l];'
# STRICTER: `.mmio` goes with global memory, and `s` is `.shared`
probe ld-mmio-generic-shared-var               ok  'ld.mmio.relaxed.sys.u32 %r, [s];'
# STRICTER: a cache hint with a `.shared` variable; with `ptxas -O0` it fails with an internal error (C7907)
probe ld-relaxed-cache-hint-b128-shared-var    ok  'ld.relaxed.cta.L1::no_allocate.L2::cache_hint.b128 %q, [s], %d;'
# STRICTER
probe ld-type-first                            ok  'ld.u32.global %r, [%d];'
# STRICTER
probe ld-cop-before-space                      ok  'ld.ca.global.u32 %r, [%d];'
# STRICTER
probe ld-vector-before-cop                     ok  'ld.global.v4.ca.u32 %v, [%d];'
# STRICTER
probe ld-prefetch-after-type                   ok  'ld.global.v4.u32.L2::64B %v, [%d];'
# PART: a synchronization other than `.weak`; the order of an example of the section
probe ld-space-before-relaxed                  ok  'ld.global.relaxed.gpu.u32 %r, [%d];'
# PART
probe ld-relaxed-before-space                  ok  'ld.relaxed.gpu.global.u32 %r, [%d];'
# PART: a synchronization other than `.weak`; the order of an example of the section
probe ld-space-before-volatile                 ok  'ld.local.volatile.u32 %r, [%d];'
# PART: a synchronization other than `.weak`; the order of an example of the section
probe ld-space-before-mmio                     ok  'ld.global.mmio.relaxed.sys.u32 %r, [%d];'
# PART
probe ld-mmio-in-order                         ok  'ld.mmio.relaxed.sys.global.u32 %r, [%d];'
# STRICTER
probe ld-v4-u64-generic-shared-var             ok  'ld.v4.u64 {%d, %d, %d, %d}, [s];'
# PART
probe ld-v4-u64-generic-shared-var-offset      ok  'ld.v4.u64 {%d, %d, %d, %d}, [s+32];'
# STRICTER
probe ld-l1-evict-generic-shared-var           ok  'ld.L1::evict_last.u32 %r, [s];'
# PART
probe ld-cache-hint-generic-shared-var-offset  ok  'ld.L2::cache_hint.u32 %r, [s+4], %d;'
# STRICTER
probe ld-l2-evict-v4-u64-b128-list             ok  'ld.global.L2::evict_last.v4.u64 {%q, %q, %q, %q}, [%d];'
# PART: `.acquire` with `.mmio` is PTX 9.3, which this ptxas does not know; the order of an example of the section
probe ld-acquire-before-mmio                   err 'ld.global.acquire.mmio.sys.u32 %r, [%d];'
# PART: a load of 256 bits; the order of an example of the section
probe ld-l2-before-l1-evict                    ok  'ld.global.L2::evict_last.L1::evict_last.v4.u64 {%d, %d, %d, %d}, [%d];'
# STRICTER: the space between the synchronization and its scope
probe ld-relaxed-space-scope                   ok  'ld.relaxed.global.gpu.u32 %r, [%d];'
# STRICTER: the space before `.weak`
probe ld-space-before-weak                     ok  'ld.global.weak.u32 %r, [%d];'
probe ld-proxy-readonly-shared                 err 'ld.shared.u32.proxy::readonly %r, [%d];'
probe ld-proxy-readonly-vector                 err 'ld.global.v2.u32.proxy::readonly %w, [%d];'
probe ld-proxy-readonly-weak                   err 'ld.weak.global.u32.proxy::readonly %r, [%d];'


## st (9.7.10.11): an address register of less than 64 bits; examples in Tests/Instructions/St.lean
#
# As for `ld`: ptxas takes a register of 32, 16 or 8 bits with `.shared` (and its
# sub-qualifiers) and `.local`, and rejects one of 32 bits with global memory and with a
# generic address under 64-bit addressing ("Program uses 32-bit address ... conflicting with
# .address_size 64"); it takes 16 and 8 bits there.
probe st-shared-r32                            ok  'st.shared.u32 [%r2], %r;'
probe st-shared-b32-r32                        ok  'st.shared.b32 [%br], %r;'
probe st-shared-cta-r32-offset                 ok  'st.shared::cta.u32 [%r2+8], %r;'
probe st-shared-cluster-r32-offset             ok  'st.shared::cluster.u32 [%r2+8], %r;'
probe st-local-s32-negative                    ok  'st.local.u32 [%s+-4], %r;'
probe st-local-r32-constant                    ok  'st.local.u32 [%r2], 5;'
probe st-shared-r32-offset-max                 ok  'st.shared.u32 [%r2+2147483647], %r;'
probe st-shared-r32-offset-min                 ok  'st.shared.u32 [%r2+-2147483648], %r;'
# STRICTER: an offset outside the signed 32-bit range (6.4.1)
probe st-shared-r32-offset-too-large           ok  'st.shared.u32 [%r2+2147483648], %r;'
probe st-const-r32                             err 'st.const.u32 [%r2], %r;'
probe st-generic-r32                           err 'st.u32 [%r2], %r;'
probe st-generic-s32-offset                    err 'st.u32 [%s+4], %r;'
probe st-global-b32-offset                     err 'st.global.u32 [%br+4], %r;'
probe st-shared-v4-r32                         ok  'st.shared.v4.u32 [%r2+16], %v;'
probe st-shared-v4-r32-list                    ok  'st.shared.v4.u32 [%r2+16], {%r, %r, %r2, %r};'
probe st-local-v2-r32                          ok  'st.local.v2.u32 [%r2], %w;'
probe st-global-v2-r32                         err 'st.global.v2.u32 [%r2], %w;'
probe st-generic-v2-r32                        err 'st.v2.u32 [%r2], %w;'
# PART: a vector with `.shared::cluster`
probe st-shared-cluster-v2-r32                 ok  'st.shared::cluster.v2.u32 [%r2], %w;'
# DEVICE: D31, an address register of 16 or 8 bits
probe st-shared-u16                            ok  'st.shared.u32 [%h+8], %r;'
# DEVICE: D31, an address register of 16 or 8 bits
probe st-shared-s16                            ok  'st.shared.u32 [%sh], %r;'
# DEVICE: D31, an address register of 16 or 8 bits
probe st-shared-b16                            ok  'st.shared.u32 [%bh], %r;'
# DEVICE: D31, an address register of 16 or 8 bits
probe st-shared-v2-u16                         ok  'st.shared.v2.u32 [%h+8], %w;'
# DEVICE: D31, an address register of 16 or 8 bits
probe st-generic-u16                           ok  'st.u32 [%h], %r;'
# DEVICE: D31, an address register of 16 or 8 bits
probe st-global-u16                            ok  'st.global.u32 [%h], %r;'
# DEVICE: D31, an address register of 16 or 8 bits
probe st-shared-u8                             ok  'st.shared.u32 [%b+8], %r;'
# DEVICE: D31, an address register of 16 or 8 bits
probe st-generic-u8                            ok  'st.u32 [%b], %r;'
probe st-shared-float-register                 err 'st.shared.u32 [%f], %r;'
probe st-shared-b128-register                  err 'st.shared.u32 [%q], %r;'
probe st-shared-r32-predicate-source           err 'st.shared.u32 [%r2], %p;'
probe st-shared-r32-guard                      ok  '@%p st.shared.u32 [%r2], %r;'

# The first sweep of the pilot's `st` (units/9.7.10.11.marks)
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3); "Operand b must be in the .reg state space"
probe st-function-source                       ok  'st.global.u64 [g], inc;'
# STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
probe st-kernel-source                         ok  'st.global.u64 [g], k;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe st-variable-offset-source                ok  'st.global.u64 [g], g+4;'
# STRICTER: a single-precision constant keeps its 32-bit value (4.5.2) and does not fit .f64
probe st-f64-single-constant                   ok  'st.global.f64 [g], 0f3f800000;'
# STRICTER: an L2 eviction priority with a cache operator; the syntax has them on different lines
probe st-l2-evict-cache-operator               ok  'st.global.L2::evict_last.wb.v8.u32 [%d], {%r, %r, %r, %r, %r, %r, %r, %r};'
probe st-l1-evict-cache-operator               err 'st.global.L1::evict_last.wb.u32 [%d], %r;'
# STRICTER: `.v8` goes with a 32-bit type
probe st-shared-v8-u16                         ok  'st.shared.v8.u16 [s], {%h, %h, %h, %h, %h, %h, %h, %h};'
# STRICTER: `.v8` goes with a 32-bit type
probe st-global-v8-b8                          ok  'st.global.v8.b8 [g], {%b, %b, %b, %b, %b, %b, %b, %b};'
# PART: `st.param` through a register
probef st-param-register-in-function           ok  '.reg .u64 %rd; st.param.u32 [%rd], %x;'
# PART: `.param::func`
probef st-param-func-register-in-function      ok  '.reg .u64 %rd; st.param::func.u32 [%rd], %x;'
# COARSE: `.param::func` in a kernel ("Illegal state space for address operand '::func'")
probe st-param-func-register-in-kernel         err 'st.param::func.u32 [%d], %r;'
# COARSE: `st.param` through a register in a kernel: ptxas fails with a segmentation fault
probe st-param-register-in-kernel              err 'st.param.u32 [%d], %r;'
# ptxas fails with an internal error (C7907); the decoder: the cache hint goes with global memory, `s` is .shared
probe st-cache-hint-generic-shared             err 'st.L2::cache_hint.b32 [s], %r, %d;'

# Review round 1 of unit 9.7.10.11
# PART: a component of a 64-bit vector register as the cache policy (6.4.3)
probe st-cache-policy-component                ok  'st.global.L2::cache_hint.b32 [g], %r, %vd.x;'
probe st-cache-policy-component-32             err 'st.global.L2::cache_hint.b32 [g], %r, %w.x;'
# STRICTER: with an L2 eviction priority, "Operand b is vector of 4 registers with type specified with .type"
probe st-l2-evict-b128-list                    ok  'st.global.L2::evict_last.v4.u64 [g], {%q, %q, %q, %q};'
# STRICTER: with an L2 eviction priority, "Operand b is vector of 4 registers with type specified with .type"
probe st-l2-evict-constant                     ok  'st.global.L2::evict_last.v4.u64 [g], {%d, 1, %d, %d};'
# PART: a store of 256 bits
probe st-l2-evict-sink                         ok  'st.global.L2::evict_last.v4.u64 [g], {%d, _, %d, %bd};'
# PART: a store of 256 bits
probe st-v4-u64-b128-list                      ok  'st.global.v4.u64 [g], {%q, %q, %q, %q};'
# DEVICE: D31, an address register of 16 or 8 bits
probe st-shared-u8-offset                      ok  'st.shared.u32 [%b+1024], %r;'

# Review round 1 of unit 9.7.10.11: the order of the qualifiers (Quals.place) and qualifiers for global memory on a generic address formed from `s`
# STRICTER: not in the order of the syntax lines, which ptxas takes
probe st-type-first                            ok  'st.u32.global [%d], %r;'
# STRICTER: not in the order of the syntax lines, which ptxas takes
probe st-cop-before-space                      ok  'st.wb.global.u32 [%d], %r;'
# STRICTER: not in the order of the syntax lines, which ptxas takes
probe st-vector-before-cop                     ok  'st.global.v4.wb.u32 [%d], %v;'
# STRICTER: not in the order of the syntax lines, which ptxas takes
probe st-type-before-cop                       ok  'st.global.u32.wb [%d], %r;'
# STRICTER: not in the order of the syntax lines, which ptxas takes
probe st-scope-before-relaxed                  ok  'st.gpu.relaxed.global.u32 [%d], %r;'
# STRICTER: not in the order of the syntax lines, which ptxas takes
probe st-space-before-weak                     ok  'st.global.weak.u32 [%d], %r;'
# PART: a synchronization other than .weak; the order of an example of the section
probe st-space-before-relaxed                  ok  'st.global.relaxed.sys.u32 [%d], %r;'
# PART: a synchronization other than .weak; the order of an example of the section
probe st-space-before-release                  ok  'st.shared.release.cta.u32 [%d], %r;'
# PART: a synchronization other than .weak; the order of an example of the section
probe st-space-before-volatile                 ok  'st.local.volatile.u32 [%d], %r;'
# PART: a synchronization other than .weak; the order of an example of the section
probe st-space-before-mmio                     ok  'st.global.mmio.relaxed.sys.u32 [%d], %r;'
# STRICTER: the syntax of st has the L1 eviction priority before the L2 one, and no example the other order
probe st-l2-before-l1                          ok  'st.global.L2::evict_last.L1::evict_first.v8.u32 [%d], {%r, %r, %r, %r, %r, %r, %r, %r};'
# STRICTER: not in the order of the syntax lines, which ptxas takes
probe st-cache-hint-before-cop                 ok  'st.global.L2::cache_hint.wb.u32 [%d], %r, %d;'
# STRICTER: not in the order of the syntax lines, which ptxas takes
probe st-vector-before-cache-hint              ok  'st.global.v2.L2::cache_hint.u32 [%d], %w, %d;'
# STRICTER: the space between the synchronization and its scope
probe st-relaxed-space-scope                   ok  'st.relaxed.global.gpu.u32 [%d], %r;'
# PART: .release with .mmio is PTX 9.3, which this ptxas does not know; the order of an example of the section
probe st-release-before-mmio                   err 'st.global.release.mmio.sys.u32 [%d], %r;'
probe st-weak-in-order                         ok  'st.weak.global.u32 [%d], %r;'
# PART: a synchronization other than .weak
probe st-relaxed-in-order                      ok  'st.relaxed.gpu.global.u32 [%d], %r;'
# PART: a synchronization other than .weak
probe st-mmio-in-order                         ok  'st.mmio.relaxed.sys.global.u32 [%d], %r;'
# STRICTER: the qualifier goes with a generic address that points to global memory, and s is .shared
probe st-mmio-generic-shared                   ok  'st.mmio.relaxed.sys.u32 [s], %r;'
# STRICTER: the qualifier goes with a generic address that points to global memory, and s is .shared
probe st-l1-evict-generic-shared               ok  'st.L1::evict_last.u32 [s], %r;'
# STRICTER: the qualifier goes with a generic address that points to global memory, and s is .shared
probe st-l2-evict-v8-generic-shared            ok  'st.L2::evict_last.v8.u32 [s], {%r, %r, %r, %r, %r, %r, %r, %r};'
# STRICTER: the qualifier goes with a generic address that points to global memory, and s is .shared
probe st-v8-generic-shared                     ok  'st.v8.u32 [s], {%r, %r, %r, %r, %r, %r, %r, %r};'
# STRICTER: the qualifier goes with a generic address that points to global memory, and s is .shared
probe st-v4-u64-generic-shared                 ok  'st.v4.u64 [s], {%d, %d, %d, %d};'
# PART: a synchronization other than .weak; .relaxed goes with .shared
probe st-relaxed-generic-shared                ok  'st.relaxed.gpu.u32 [s], %r;'

# Review round 2 of unit 9.7.10.11
# STRICTER: a constant is not an element of a source list (6.4.3, Notes)
probe st-shared-v4-list-constants              ok  'st.shared.v4.u32 [s], {%r, 1, %r, 2};'
# STRICTER: .release goes with a generic address that points to .global or .shared memory, and l is .local
probe st-release-generic-local                 ok  'st.release.gpu.u32 [l], %r;'
probe st-release-generic-shared                ok  'st.release.gpu.u32 [s], %r;'
# a component of a vector register as the address: ptxas "Parsing error near '.x': syntax error"
probe st-shared-component-address              err 'st.shared.u32 [%w.x], %r;'

## slct (9.7.7.4); examples in Tests/Instructions/Slct.lean

probe slct-b16-s32                             ok  'slct.b16.s32 %bh, %bh, %bh, %s;'
probe slct-b32-s32                             ok  'slct.b32.s32 %br, %br, %br, %s;'
probe slct-b64-s32                             ok  'slct.b64.s32 %bd, %bd, %bd, %s;'
probe slct-u16-s32                             ok  'slct.u16.s32 %h, %h, %h, %s;'
probe slct-u32-s32                             ok  'slct.u32.s32 %r, %r, %r, %s;'
probe slct-u64-s32                             ok  'slct.u64.s32 %d, %d, %d, %s;'
probe slct-s16-s32                             ok  'slct.s16.s32 %sh, %sh, %sh, %s;'
probe slct-s32-s32                             ok  'slct.s32.s32 %s, %s, %s, %s;'
probe slct-s64-s32                             ok  'slct.s64.s32 %d, %d, %d, %s;'
probe slct-f32-s32                             ok  'slct.f32.s32 %f, %f, %f, %s;'
probe slct-f64-s32                             ok  'slct.f64.s32 %fd, %fd, %fd, %s;'
probe slct-b16-f32                             ok  'slct.b16.f32 %bh, %bh, %bh, %f;'
probe slct-b32-f32                             ok  'slct.b32.f32 %br, %br, %br, %f;'
probe slct-b64-f32                             ok  'slct.b64.f32 %bd, %bd, %bd, %f;'
probe slct-u16-f32                             ok  'slct.u16.f32 %h, %h, %h, %f;'
probe slct-u32-f32                             ok  'slct.u32.f32 %r, %r, %r, %f;'
probe slct-u64-f32                             ok  'slct.u64.f32 %d, %d, %d, %f;'
probe slct-s16-f32                             ok  'slct.s16.f32 %sh, %sh, %sh, %f;'
probe slct-s32-f32                             ok  'slct.s32.f32 %s, %s, %s, %f;'
probe slct-s64-f32                             ok  'slct.s64.f32 %d, %d, %d, %f;'
probe slct-f32-f32                             ok  'slct.f32.f32 %f, %f, %f, %f;'
probe slct-f64-f32                             ok  'slct.f64.f32 %fd, %fd, %fd, %f;'
probe slct-ftz-b16-f32                         ok  'slct.ftz.b16.f32 %bh, %bh, %bh, %f;'
probe slct-ftz-b32-f32                         ok  'slct.ftz.b32.f32 %br, %br, %br, %f;'
probe slct-ftz-b64-f32                         ok  'slct.ftz.b64.f32 %bd, %bd, %bd, %f;'
probe slct-ftz-u16-f32                         ok  'slct.ftz.u16.f32 %h, %h, %h, %f;'
probe slct-ftz-u32-f32                         ok  'slct.ftz.u32.f32 %r, %r, %r, %f;'
probe slct-ftz-u64-f32                         ok  'slct.ftz.u64.f32 %d, %d, %d, %f;'
probe slct-ftz-s16-f32                         ok  'slct.ftz.s16.f32 %sh, %sh, %sh, %f;'
probe slct-ftz-s32-f32                         ok  'slct.ftz.s32.f32 %s, %s, %s, %f;'
probe slct-ftz-s64-f32                         ok  'slct.ftz.s64.f32 %d, %d, %d, %f;'
probe slct-ftz-f32-f32                         ok  'slct.ftz.f32.f32 %f, %f, %f, %f;'
probe slct-ftz-f64-f32                         ok  'slct.ftz.f64.f32 %fd, %fd, %fd, %f;'
# the example of the section, `slct.u32.s32 x, y, z, val;`
probe slct-example                             ok  'slct.u32.s32 %r, %r, %r2, %s;'
# the example of the section, `slct.ftz.u64.f32 A, B, C, fval;`
probe slct-example-ftz                         ok  'slct.ftz.u64.f32 %d, %d, %d, %f;'
probe slct-u8                                  err 'slct.u8.s32 %b, %b, %b, %s;'
probe slct-pred                                err 'slct.pred.s32 %p, %p, %p2, %s;'
probe slct-f16                                 err 'slct.f16.s32 %fh, %fh, %fh, %s;'
probe slct-f16x2                               err 'slct.f16x2.s32 %hx, %hx, %hx, %s;'
probe slct-b128                                err 'slct.b128.s32 %q, %q, %q, %s;'
probe slct-second-u32                          err 'slct.u32.u32 %r, %r, %r2, %r;'
probe slct-second-b32                          err 'slct.u32.b32 %r, %r, %r2, %br;'
probe slct-second-s64                          err 'slct.u64.s64 %d, %d, %d, %d;'
probe slct-second-f64                          err 'slct.u32.f64 %r, %r, %r2, %fd;'
probe slct-second-s16                          err 'slct.u32.s16 %r, %r, %r2, %sh;'
probe slct-second-f16                          err 'slct.u32.f16 %r, %r, %r2, %fh;'
probe slct-unsigned-second                     err 'slct.s32.u32 %s, %s, %s, %r;'
probe slct-one-type                            err 'slct.u32 %r, %r, %r2, %s;'
probe slct-no-type                             err 'slct %r, %r, %r2, %s;'
probe slct-three-types                         err 'slct.u32.s32.s32 %r, %r, %r2, %s;'
probe slct-types-swapped                       err 'slct.s32.u32 %r, %r, %r2, %s;'
probe slct-ftz-s32                             err 'slct.ftz.u32.s32 %r, %r, %r2, %s;'
probe slct-ftz-twice                           err 'slct.ftz.ftz.u32.f32 %r, %r, %r2, %f;'
probe slct-ftz-only                            err 'slct.ftz.f32 %f, %f, %f, %f;'
probe slct-sat                                 err 'slct.sat.u32.s32 %r, %r, %r2, %s;'
probe slct-rn                                  err 'slct.rn.u32.f32 %r, %r, %r2, %f;'
# STRICTER: the syntax is `slct{.ftz}.dtype.f32`, .ftz first
probe slct-ftz-middle                          ok  'slct.u32.ftz.f32 %r, %r, %r2, %f;'
# STRICTER: the same, .ftz last
probe slct-ftz-last                            ok  'slct.u32.f32.ftz %r, %r, %r2, %f;'
probe slct-ftz-middle-s32                      err 'slct.u32.ftz.s32 %r, %r, %r2, %s;'
probe slct-mixed-registers                     ok  'slct.u32.s32 %s, %r, %br, %s;'
probe slct-bit-float-registers                 ok  'slct.b32.s32 %f, %br, %r, %s;'
probe slct-float-bit-registers                 ok  'slct.f32.f32 %br, %f, %br, %f;'
probe slct-double-bit-registers                ok  'slct.f64.s32 %bd, %fd, %bd, %s;'
probe slct-half-registers                      ok  'slct.b16.f32 %fh, %sh, %h, %f;'
probe slct-signed-unsigned-16                  ok  'slct.u16.s32 %h, %sh, %h, %s;'
probe slct-half-pair-register                  ok  'slct.b32.s32 %hx, %br, %hx, %s;'
# ptxas narrower than "treated as a bitsize type"
probe slct-float-unsigned                      err 'slct.f32.s32 %f, %r, %f, %s;'
# the same
probe slct-unsigned-float                      err 'slct.u32.s32 %r, %f, %r, %s;'
# the same
probe slct-unsigned-float-destination          err 'slct.u32.s32 %f, %r, %r, %s;'
# the same
probe slct-float-signed-destination            err 'slct.f32.f32 %s, %f, %f, %f;'
# the same
probe slct-half-unsigned                       err 'slct.u16.s32 %h, %fh, %h, %s;'
# the same
probe slct-double-unsigned                     err 'slct.u64.s32 %d, %fd, %d, %s;'
probe slct-f32-half-pair-source                err 'slct.f32.s32 %f, %hx, %f, %s;'
# "treated as a bitsize type of the same width": an `.f16x2` register with `.u32` and `.s32`, which ptxas takes
probe slct-unsigned-half-pair                  ok  'slct.u32.s32 %r, %hx, %r, %s;'
probe slct-signed-half-pair-destination        ok  'slct.s32.f32 %hx, %s, %s, %f;'
probe slct-signed-half-pair-b                  ok  'slct.s32.s32 %s, %s, %hx, %s;'
# ptxas is narrower than "treated as a bitsize type": it refuses these registers of the width
probe slct-double-signed                       err 'slct.s64.s32 %d, %fd, %d, %s;'
probe slct-half-signed                         err 'slct.s16.s32 %sh, %fh, %sh, %s;'
probe slct-float-signed-b                      err 'slct.s32.f32 %s, %s, %f, %f;'
probe slct-signed-float-destination            err 'slct.f32.s32 %s, %f, %f, %s;'
probe slct-half-pair-f32-destination           err 'slct.f32.f32 %hx, %f, %f, %f;'
probe slct-wider-destination                   err 'slct.u32.s32 %d, %r, %r, %s;'
probe slct-narrower-destination                err 'slct.u16.s32 %r, %h, %h, %s;'
probe slct-wider-source                        err 'slct.u32.s32 %r, %d, %r, %s;'
probe slct-narrower-source                     err 'slct.u32.f32 %r, %r, %h, %f;'
probe slct-component-source                    ok  'slct.u32.s32 %r, %v.x, %w.y, %s;'
probe slct-component-destination               ok  'slct.u32.s32 %v.y, %r, %r, %s;'
probe slct-component-float                     ok  'slct.f32.f32 %vf.x, %vf.y, %f, %vf.z;'
probe slct-component-bits                      ok  'slct.b64.s32 %vd.x, %vd.y, %bd, %s;'
probe slct-predicate-source                    err 'slct.u32.s32 %r, %p, %r, %s;'
probe slct-predicate-destination               err 'slct.u32.s32 %p, %r, %r, %s;'
probe slct-vector-register                     err 'slct.u32.s32 %w, %w, %w, %s;'
probe slct-special-register                    err 'slct.u32.s32 %r, %laneid, %r, %s;'
probe slct-bucket                              err 'slct.u32.s32 _, %r, %r, %s;'
probe slct-constant-destination                err 'slct.u32.s32 0, %r, %r, %s;'
probe slct-constants                           ok  'slct.u32.s32 %r, 1, 0, %s;'
probe slct-negative-constant                   ok  'slct.s32.f32 %s, -1, %s, %f;'
probe slct-constant-too-big                    ok  'slct.b16.s32 %bh, 70000, %bh, %s;'
probe slct-constant-wide                       ok  'slct.u32.f32 %r, %r, 0x100000005, %f;'
probe slct-constant-warp-size                  ok  'slct.u32.s32 %r, WARP_SZ, %r, %s;'
probe slct-single-constant                     ok  'slct.f32.s32 %f, 0f3F800000, %f, %s;'
probe slct-single-constant-b32                 ok  'slct.b32.f32 %br, %br, 0f7FC00001, %f;'
probe slct-double-constant                     ok  'slct.f64.s32 %fd, 0d3FF0000000000000, %fd, %s;'
probe slct-decimal-constant-f32                ok  'slct.ftz.f32.f32 %f, 0.1, %f, %f;'
probe slct-decimal-constant-b64                ok  'slct.b64.s32 %bd, 1.5, %bd, %s;'
probe slct-integer-constant-f32                err 'slct.f32.s32 %f, 1, %f, %s;'
probe slct-integer-constant-f64                err 'slct.f64.f32 %fd, %fd, 0, %f;'
probe slct-single-constant-u32                 err 'slct.u32.s32 %r, 0f3F800000, %r, %s;'
probe slct-decimal-constant-b32                err 'slct.b32.s32 %br, 1.5, %br, %s;'
# STRICTER: a single-precision constant where a double is expected; ptxas accepts it, and what it makes of it was not looked at
probe slct-single-constant-f64                 ok  'slct.f64.s32 %fd, 0f3F800000, %fd, %s;'
probe slct-c-u32                               ok  'slct.u32.s32 %r, %r, %r2, %r;'
probe slct-c-b32                               ok  'slct.u32.s32 %r, %r, %r2, %br;'
probe slct-c-b32-f32                           ok  'slct.u32.f32 %r, %r, %r2, %br;'
probe slct-c-component                         ok  'slct.u32.s32 %r, %r, %r2, %vb.y;'
probe slct-c-float-s32                         err 'slct.u32.s32 %r, %r, %r2, %f;'
probe slct-c-signed-f32                        err 'slct.u32.f32 %r, %r, %r2, %s;'
probe slct-c-unsigned-f32                      err 'slct.u32.f32 %r, %r, %r2, %r;'
probe slct-c-u16                               err 'slct.u32.s32 %r, %r, %r2, %h;'
probe slct-c-s16                               err 'slct.s16.s32 %sh, %sh, %sh, %sh;'
probe slct-c-u64                               err 'slct.u32.s32 %r, %r, %r2, %d;'
probe slct-c-f64                               err 'slct.u32.f32 %r, %r, %r2, %fd;'
probe slct-c-pred                              err 'slct.u32.s32 %r, %r, %r2, %p;'
probe slct-c-not-pred                          err 'slct.u32.s32 %r, %r, %r2, !%p;'
probe slct-c-constant                          ok  'slct.u32.s32 %r, %r, %r2, -5;'
probe slct-c-zero                              ok  'slct.u32.s32 %r, %r, %r2, 0;'
probe slct-c-wide                              ok  'slct.u32.s32 %r, %r, %r2, 0x100000000;'
probe slct-c-warp-size                         ok  'slct.f32.s32 %f, %f, %f, WARP_SZ;'
probe slct-c-single                            ok  'slct.u32.f32 %r, %r, %r2, 0f80000001;'
probe slct-c-double                            ok  'slct.ftz.u32.f32 %r, %r, %r2, 0dB6A0000000000000;'
probe slct-c-decimal                           ok  'slct.u32.f32 %r, %r, %r2, 1.5;'
probe slct-c-negative-decimal                  ok  'slct.u32.f32 %r, %r, %r2, -2.5;'
probe slct-c-single-s32                        err 'slct.u32.s32 %r, %r, %r2, 0f3F800000;'
probe slct-c-decimal-s32                       err 'slct.u32.s32 %r, %r, %r2, 1.0;'
probe slct-c-integer-f32                       err 'slct.u32.f32 %r, %r, %r2, 1;'
probe slct-c-special-register                  err 'slct.u32.s32 %r, %r, %r2, %laneid;'
probe slct-c-bucket                            err 'slct.u32.s32 %r, %r, %r2, _;'
probe slct-c-variable                          err 'slct.u32.s32 %r, %r, %r2, g;'
# STRICTER: the address of a variable with an offset as `c`, which ptxas takes with `slct` and not with `selp` (6.4.1, 9.7.10.3)
probe slct-c-variable-offset                   ok  'slct.u64.s32 %d, %d, %d, g+4;'
# STRICTER: the address of a function as `c` (9.7.10.3)
probe slct-c-function                          ok  'slct.u32.f32 %r, %r, %r2, inc;'
# STRICTER: the address of the entry function as `c` (9.7.10.3)
probe slct-c-kernel                            ok  'slct.u32.s32 %r, %r, %r2, k;'
probe slct-c-address                           err 'slct.u32.s32 %r, %r, %r2, [%r];'
probe slct-three-operands                      err 'slct.u32.s32 %r, %r, %s;'
probe slct-five-operands                       err 'slct.u32.s32 %r, %r, %r, %s, %s;'
probe slct-pair-destination                    err 'slct.u32.s32 %r|%p, %r, %r, %s;'
probe slct-address-operand                     err 'slct.u32.s32 %r, [%r], %r, %s;'
probe slct-vector-operand                      err 'slct.u32.s32 %r, {%r, %r2}, %r, %s;'
probe slct-variable                            err 'slct.u64.s32 %d, g, %d, %s;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe slct-variable-offset                     ok  'slct.u64.s32 %d, g+4, %d, %s;'
# STRICTER: the same as `b`, with `.u32`
probe slct-variable-offset-b                   ok  'slct.u32.f32 %r, %r, g+4, %f;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe slct-function                            ok  'slct.u64.s32 %d, inc, %d, %s;'
# STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
probe slct-kernel                              ok  'slct.u64.f32 %d, %d, k, %f;'
# STRICTER: the same with `.b32`
probe slct-kernel-b32                          ok  'slct.b32.s32 %br, k, %br, %s;'
probe slct-guard                               ok  '@%p slct.u32.s32 %r, %r, %r2, %s;'
probe slct-guard-negated                       ok  '@!%p slct.ftz.f64.f32 %fd, %fd, %fd, %f;'
probe slct-guard-f32                           ok  '@%p slct.f32.f32 %f, %f, %f, %f;'
probe slct-guard-16                            ok  '@!%p slct.s16.s32 %sh, %sh, %sh, %s;'
probe slct-guard-ftz-16                        ok  '@%p slct.ftz.b16.f32 %bh, %bh, %bh, %f;'
probe slct-guard-component-source              ok  '@%p slct.u32.s32 %r, %v.x, %r, %vb.y;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/slct.py`).
probe slct-guard-component                     ok  '@%p slct.u32.s32 %v.y, %r, %r, %s;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe slct-guard-first-component               ok  '@%p slct.u32.f32 %v.x, %r, %r, %f;'
# DEVICE: D1
probe slct-guard-64-component                  ok  '@!%p slct.f64.s32 %vd.y, %fd, %fd, %s;'
# the operands are checked before the guard
probe slct-guard-not-ptx                       err '@%p slct.u32.s32 %v.y, %f, %r, %s;'
# and `c` too
probe slct-guard-c-not-ptx                     err '@%p slct.u32.s32 %v.y, %r, %r, %f;'

## prmt (9.7.10.7); examples in Tests/Instructions/Prmt.lean
probe prmt-generic                               ok  'prmt.b32 %br, %br, %br, %br;'
# the examples of the section, `prmt.b32 r1, r2, r3, r4;` and `prmt.b32.f4e r1, r2, r3, r4;`
probe prmt-example                               ok  'prmt.b32 %r, %r, %r2, %r;'
probe prmt-example-f4e                           ok  'prmt.b32.f4e %r, %r, %r2, %r;'
probe prmt-b4e                                   ok  'prmt.b32.b4e %br, %br, %br, %br;'
probe prmt-rc8                                   ok  'prmt.b32.rc8 %br, %br, %br, %br;'
probe prmt-ecl                                   ok  'prmt.b32.ecl %br, %br, %br, %br;'
probe prmt-ecr                                   ok  'prmt.b32.ecr %br, %br, %br, %br;'
probe prmt-rc16                                  ok  'prmt.b32.rc16 %br, %br, %br, %br;'
# STRICTER: the syntax is `prmt.b32{.mode}`, the type first, and no example of the section has the mode first
probe prmt-f4e-first                             ok  'prmt.f4e.b32 %r, %r, %r, %r;'
# STRICTER: the same
probe prmt-rc16-first                            ok  'prmt.rc16.b32 %r, %r, %r, %r;'
# "Multiple permute modifiers specified"
probe prmt-two-modes                             err 'prmt.b32.f4e.b4e %r, %r, %r, %r;'
probe prmt-mode-twice                            err 'prmt.b32.f4e.f4e %r, %r, %r, %r;'
probe prmt-mode-around-type                      err 'prmt.f4e.b32.b4e %r, %r, %r, %r;'
# "Unknown modifier '.rc4'"
probe prmt-unknown-mode                          err 'prmt.b32.rc4 %r, %r, %r, %r;'
probe prmt-mode-capitals                         err 'prmt.b32.F4E %r, %r, %r, %r;'
# not the type of the syntax: "Unexpected instruction types specified for 'prmt'"
probe prmt-u32                                   err 'prmt.u32 %r, %r, %r, %r;'
probe prmt-s32                                   err 'prmt.s32 %s, %s, %s, %s;'
probe prmt-b64                                   err 'prmt.b64 %bd, %bd, %bd, %bd;'
probe prmt-b16                                   err 'prmt.b16 %bh, %bh, %bh, %bh;'
probe prmt-f32                                   err 'prmt.f32 %f, %f, %f, %f;'
probe prmt-no-type                               err 'prmt %r, %r, %r, %r;'
probe prmt-mode-no-type                          err 'prmt.f4e %r, %r, %r, %r;'
probe prmt-type-twice                            err 'prmt.b32.b32 %r, %r, %r, %r;'
probe prmt-u32-mode                              err 'prmt.u32.f4e %r, %r, %r, %r;'
probe prmt-sat                                   err 'prmt.sat.b32 %r, %r, %r, %r;'
probe prmt-ftz                                   err 'prmt.b32.ftz %r, %r, %r, %r;'
probe prmt-vector-modifier                       err 'prmt.v2.b32 %vb, %vb, %vb, %vb;'
# a register of any fundamental type of 32 bits (5.2.1)
probe prmt-unsigned-registers                    ok  'prmt.b32 %r, %r, %r, %r;'
probe prmt-signed-registers                      ok  'prmt.b32 %s, %s, %s, %s;'
probe prmt-float-registers                       ok  'prmt.b32 %f, %f, %f, %f;'
probe prmt-half-pair-registers                   ok  'prmt.b32 %hx, %hx, %hx, %hx;'
probe prmt-mixed-registers                       ok  'prmt.b32.ecr %s, %f, %hx, %r;'
probe prmt-components                            ok  'prmt.b32 %v.y, %v.x, %vb.y, %vf.x;'
probe prmt-selector-component                    ok  'prmt.b32 %r, %r, %r, %v.w;'
probe prmt-float-component-destination           ok  'prmt.b32 %vf.z, %r, %r, %r;'
probe prmt-half-component-destination            err 'prmt.b32 %vh.x, %r, %r, %r;'
probe prmt-half-component-source                 err 'prmt.b32 %r, %r, %vh.x, %r;'
probe prmt-64-component-source                   err 'prmt.b32 %r, %r, %vd.x, %r;'
probe prmt-64-source                             err 'prmt.b32 %r, %d, %r, %r;'
probe prmt-64-destination                        err 'prmt.b32 %d, %r, %r, %r;'
probe prmt-double-source                         err 'prmt.b32 %r, %fd, %r, %r;'
probe prmt-16-selector                           err 'prmt.b32 %r, %r, %r, %h;'
probe prmt-8-selector                            err 'prmt.b32 %r, %r, %r, %b;'
probe prmt-64-selector                           err 'prmt.b32 %r, %r, %r, %d;'
probe prmt-b64-selector                          err 'prmt.b32 %r, %r, %r, %bd;'
probe prmt-128-source                            err 'prmt.b32 %r, %q, %r, %r;'
probe prmt-predicate-source                      err 'prmt.b32 %r, %p, %r, %r;'
probe prmt-not-selector                          err 'prmt.b32 %r, %r, %r, !%p;'
# "Special register argument not allowed for instruction 'prmt'"
probe prmt-special-register                      err 'prmt.b32 %r, %laneid, %r, %r;'
probe prmt-selector-special-register             err 'prmt.b32 %r, %r, %r, %laneid;'
probe prmt-vector-register                       err 'prmt.b32 %v, %r, %r, %r;'
probe prmt-vector-source                         err 'prmt.b32 %r, %v, %r, %r;'
probe prmt-vector-operand                        err 'prmt.b32 {%r}, %r, %r, %r;'
probe prmt-address-operand                       err 'prmt.b32 %r, [%r], %r, %r;'
# "Result discard mode is not allowed for instruction 'prmt'"
probe prmt-bucket                                err 'prmt.b32 _, %r, %r, %r;'
probe prmt-constant-destination                  err 'prmt.b32 1, %r, %r, %r;'
probe prmt-three-operands                        err 'prmt.b32 %r, %r, %r;'
probe prmt-five-operands                         err 'prmt.b32 %r, %r, %r, %r, %r;'
# integer constants, of which the low 32 bits are read (4.5.1)
probe prmt-constants                             ok  'prmt.b32 %r, 1, 2, 3;'
probe prmt-wide-constants                        ok  'prmt.b32 %r, -1, 0x100000000, 0x3210;'
probe prmt-single-constant                       ok  'prmt.b32 %r, 0f3F800000, %r, %r;'
probe prmt-single-selector                       ok  'prmt.b32 %r, %r, %r, 0f3F800000;'
probe prmt-double-constant                       err 'prmt.b32 %r, 0d3FF0000000000000, %r, %r;'
probe prmt-decimal-selector                      err 'prmt.b32 %r, %r, %r, 1.5;'
probe prmt-warp-size                             ok  'prmt.b32 %r, %r, %r, WARP_SZ;'
probe prmt-selector-expression                   ok  'prmt.b32 %r, %r, %r, (1 << 4) + 0x3;'
probe prmt-negative-selector                     ok  'prmt.b32 %r, %r, %r, -0x7fff;'
probe prmt-f4e-constant                          ok  'prmt.b32.f4e %r, %r, %r, 7;'
probe prmt-rc16-constants                        ok  'prmt.b32.rc16 %r, 1, 2, 3;'
probe prmt-ecl-wide-selector                     ok  'prmt.b32.ecl %r, %r, %r, 0x1ffffffff;'
probe prmt-variable                              err 'prmt.b32 %r, g, %r, %r;'
probe prmt-selector-variable                     err 'prmt.b32 %r, %r, %r, g;'
# STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
probe prmt-variable-offset                       ok  'prmt.b32 %r, g+4, %r, %r;'
# STRICTER: the same as `c`
probe prmt-selector-variable-offset              ok  'prmt.b32 %r, %r, %r, g+4;'
# STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
probe prmt-function                              ok  'prmt.b32 %r, inc, %r, %r;'
# STRICTER: the same as `c`
probe prmt-selector-function                     ok  'prmt.b32 %r, %r, %r, inc;'
# STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
probe prmt-kernel                                ok  'prmt.b32 %r, %r, k, %r;'
probe prmt-guard                                 ok  '@%p prmt.b32 %r, %r, %r, %r;'
probe prmt-guard-negated                         ok  '@!%p prmt.b32.ecl %r, %r, %r, 2;'
probe prmt-guard-component-source                ok  '@%p prmt.b32 %r, %v.x, %v.y, %v.z;'
# DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/prmt.py`).
probe prmt-guard-component                       ok  '@%p prmt.b32 %v.y, %r, %r, %r;'
# DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
probe prmt-guard-first-component                 ok  '@%p prmt.b32.f4e %v.x, %r, %r, %r;'
# DEVICE: D1
probe prmt-guard-pair-component                  ok  '@!%p prmt.b32.b4e %vb.y, %r, %r, 1;'
# the operands are checked before the guard
probe prmt-guard-not-ptx                         err '@%p prmt.b32 %v.y, %d, %r, %r;'
probe prmt-guard-two-modes-not-ptx               err '@%p prmt.b32.f4e.ecl %v.y, %r, %r, %r;'

rm -rf "$dir"
exit $fail
