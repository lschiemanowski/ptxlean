#!/usr/bin/env bash
# Asks ptxas whether variable declarations are valid and which bytes an initializer stores,
# and compares the answers with what was observed on 2026-11-20 with CUDA 13.2. No GPU is
# needed. These are the cases behind the rules of `PTXLean.Core.Check` on where a state space
# may be declared, on array shapes and on initializers, and behind `PTX.Layout.image`; each
# has a matching example in `Tests/Core/Variables.lean`, under the same name.
#
# ptxas runs with -c (compile only). The stored bytes are read from the object file: the
# section `.nv.global.init` for a `.global` variable and `.nv.constant3` for a `.const` one.
#
# In fourteen cases, marked STRICTER, ptxas accepts a declaration that the spec rules out or
# gives another meaning. The core rejects it.
#
#   variables.sh        compare with the expected verdicts and bytes
#   variables.sh -v     also print the assembler's first message for rejected cases
set -uo pipefail
PTXAS="${CUDA_HOME:-/usr/local/cuda}/bin/ptxas"
dir="$(mktemp -d)"
verbose="${1:-}"
fail=0

# The contents of one section of an object file, in hexadecimal.
section() {
  python3 - "$1" "$2" <<'PY'
import struct, sys
data = open(sys.argv[1], "rb").read()
shoff, = struct.unpack_from("<Q", data, 0x28)
shentsize, shnum, shstrndx = struct.unpack_from("<HHH", data, 0x3A)
def header(i): return struct.unpack_from("<IIQQQQ", data, shoff + i * shentsize)
stroff = header(shstrndx)[4]
for i in range(shnum):
    name, _, _, _, off, size = header(i)
    end = data.index(b"\0", stroff + name)
    if data[stroff + name:end].decode() == sys.argv[2]:
        print(data[off:off + size].hex()); break
PY
}

# probe NAME ok|err [BYTES]   -- module body on stdin, header added here. BYTES are the
#                                expected contents of the variable, lowest address first;
#                                spaces in it are ignored.
# The header can be changed with VERSION=, SM= and SECTION= in front of the call.
probe() {
  local name="$1" want="$2" bytes="${3:-}" version="${VERSION:-9.2}" sm="${SM:-120}" got msg stored
  { printf '.version %s\n.target sm_%s\n.address_size 64\n' "$version" "$sm"; cat; } > "$dir/$name.ptx"
  if msg="$("$PTXAS" -c -arch="sm_$sm" -o "$dir/$name.o" "$dir/$name.ptx" 2>&1)"; then got=ok; else got=err; fi
  msg="$(grep -oE '(error|fatal) *: .*' <<<"$msg" | head -1)"
  if [[ "$got" != "$want" ]]; then echo "FAIL  $name: expected $want, got $got   $msg"; fail=1; return; fi
  if [[ -n "$bytes" ]]; then
    stored="$(section "$dir/$name.o" "${SECTION:-.nv.global.init}")"
    if [[ "$stored" != "${bytes// /}" ]]; then
      echo "FAIL  $name: expected bytes ${bytes// /}, got $stored"; fail=1; return
    fi
  fi
  if [[ -n "$verbose" && "$got" == err ]]; then echo "ok    $name   ($msg)"; else echo "ok    $name"; fi
}

## Where a state space may be declared (5.1)

probe global-at-module ok <<'P'
.global .u32 x;
P
probe const-at-module ok <<'P'
.const .u32 x;
P
probe shared-at-module ok <<'P'
.shared .u32 x;
P
probe local-at-module err <<'P'
.local .u32 x;
P
probe param-at-module err <<'P'
.param .u32 x;
P
probe tex-at-module err <<'P'
.tex .u32 x;
P
probe statics-in-body ok <<'P'
.entry k() { .global .u32 x; .const .u32 y; .shared .u32 z; ret; }
P
probe local-and-param-in-body ok <<'P'
.entry k() { .local .u32 x; .param .u32 y; ret; }
P
probe tex-in-body err <<'P'
.entry k() { .tex .u32 x; ret; }
P
probe texref-at-module ok <<'P'
.global .texref t;
P
probe texref-const err <<'P'
.const .texref t;
P
probe texref-in-body err <<'P'
.entry k() { .global .texref t; ret; }
P
probe texref-kernel-parameter ok <<'P'
.entry k(.param .texref t) { ret; }
P
probe texref-function-parameter err <<'P'
.func f(.param .texref t) { ret; }
P
probe kernel-parameter-register err <<'P'
.entry k(.reg .u32 x) { ret; }
P
probe kernel-parameter-global err <<'P'
.entry k(.global .u32 x) { ret; }
P
probe function-parameter-register ok <<'P'
.func f(.reg .u32 x) { ret; }
P
probe function-parameter-param ok <<'P'
.func f(.param .u32 x) { ret; }
P
probe function-parameter-local err <<'P'
.func f(.local .u32 x) { ret; }
P
probe function-return-global err <<'P'
.func (.global .u32 x) f() { ret; }
P
probe prototype-parameter-global err <<'P'
.entry k() { P: .callprototype _ (.global .u32 _); ret; }
P
# A syntax error in ptxas; the tree can hold it.
probe kernel-return-value err <<'P'
.entry (.param .u32 r) k() { ret; }
P
probe two-return-values err <<'P'
.extern .func (.reg .u32 a, .reg .u32 b) f();
P

## Array shapes (5.4.3) and parameterized names (5.4.6)

probe array ok <<'P'
.global .u32 a[4];
P
probe array-of-vectors ok <<'P'
.global .v4 .f32 a[3];
P
probe dimension-zero err <<'P'
.global .u32 a[0];
P
# STRICTER: ptxas reads `a[0]` as `a[]`.
probe dimension-zero-extern ok <<'P'
.extern .global .u32 a[0];
P
# STRICTER
probe dimension-zero-with-initializer ok <<'P'
.global .u32 a[0] = {1, 2};
P
probe inner-dimension-zero err <<'P'
.global .u32 a[2][0];
P
probe open-without-initializer err <<'P'
.global .u32 a[];
P
probe open-with-initializer ok "01000000 02000000" <<'P'
.global .u32 a[] = {1, 2};
P
probe open-with-empty-initializer err <<'P'
.global .u32 a[] = {};
P
# A syntax error in ptxas; the tree can hold it.
probe open-second-dimension err <<'P'
.global .u32 a[2][] = {{1, 2}, {3, 4}};
P
probe open-extern ok <<'P'
.extern .global .u32 a[];
P
probe open-shared err <<'P'
.shared .u32 a[];
P
probe open-local err <<'P'
.entry k() { .local .u32 a[]; ret; }
P
probe open-call-parameter err <<'P'
.entry k() { .param .u32 a[]; ret; }
P
probe open-kernel-parameter err <<'P'
.entry k(.param .u32 a[]) { ret; }
P
probe open-function-parameter ok <<'P'
.func f(.param .u32 a[]) { ret; }
P
probe open-function-return err <<'P'
.func (.param .u32 r[]) f() { ret; }
P
probe register-array err <<'P'
.entry k() { .reg .u32 r[4]; ret; }
P
probe register-array-parameter err <<'P'
.func f(.reg .u32 a[2]) { ret; }
P
# STRICTER: ptxas looks at the shape of a register only where it allocates one, so not in a
# declaration without a body or a .callprototype.
probe register-array-parameter-declared ok <<'P'
.extern .func f(.reg .u32 a[2]);
P
# STRICTER: like inner-row-short further down.
probe open-rows-inner-row-short ok "01000000 03000000 00000000 00000000" <<'P'
.global .u32 a[][2] = {{1}, {3}};
P
probe parameterized ok <<'P'
.global .u32 a<4>;
P
probe parameterized-local ok <<'P'
.entry k() { .local .u32 a<3>; ret; }
P
# The next three are syntax errors in ptxas; the tree can hold them.
probe parameterized-array err <<'P'
.global .u32 a<4>[2];
P
probe parameterized-initializer err <<'P'
.global .u32 a<2> = 1;
P
probe parameterized-parameter err <<'P'
.entry k(.param .u32 a<3>) { ret; }
P
probe extern-shape-agrees-with-initializer ok <<'P'
.extern .global .u32 a[2];
.visible .global .u32 a[] = {1, 2};
P
probe extern-shape-differs-from-initializer err <<'P'
.extern .global .u32 a[3];
.visible .global .u32 a[] = {1, 2};
P

## Where an initializer is allowed (5.4.4)

probe initializer-global ok "44332211" <<'P'
.global .u32 x = 0x11223344;
P
SECTION=.nv.constant3 probe initializer-const ok "efbe 6261" <<'P'
.const .u16 c[2] = {0xbeef, 0x6162};
P
probe initializer-shared err <<'P'
.shared .u32 x = 1;
P
probe initializer-local err <<'P'
.entry k() { .local .u32 x = 1; ret; }
P
probe initializer-register err <<'P'
.entry k() { .reg .u32 x = 1; ret; }
P
probe initializer-call-parameter err <<'P'
.entry k() { .param .u32 x = 1; ret; }
P
probe initializer-global-in-body ok "07000000" <<'P'
.entry k() { .global .u32 x = 7; ret; }
P

## An initializer value converts to the type of the variable

probe integer-for-f32 err <<'P'
.global .f32 x = 1;
P
probe decimal-for-u32 err <<'P'
.global .u32 x = 1.5;
P
probe initializer-f16 err <<'P'
.global .f16 x = 1.5;
P
probe initializer-f16x2 err <<'P'
.global .f16x2 x = 1.5;
P
probe decimal-for-f32 ok "0000c03f" <<'P'
.global .f32 x = 1.5;
P
probe decimal-for-f64 ok "000000000000f83f" <<'P'
.global .f64 x = 1.5;
P
probe decimal-for-b64 ok "000000000000f83f" <<'P'
.global .b64 x = 1.5;
P
probe decimal-rounds-for-f32 ok "cdcccc3d" <<'P'
.global .f32 x = 0.1;
P
probe decimal-overflows-f32 ok "0000807f" <<'P'
.global .f32 x = 1000000000000000000000000000000000000000.0;
P
probe integer-wraps-u8 ok "07" <<'P'
.global .u8 x = 256+7;
P
probe integer-255-for-s8 ok "ff" <<'P'
.global .s8 x = 255;
P
probe negative-for-s64 ok "feffffffffffffff" <<'P'
.global .s64 x = -2;
P
probe single-for-b32 ok "0000803f" <<'P'
.global .b32 x = 0f3f800000;
P
probe single-for-u32 err <<'P'
.global .u32 x = 0f3f800000;
P
probe double-bits-for-u64 err <<'P'
.global .u64 x = 0d3ff0000000000000;
P
# STRICTER: ptxas stores the single-precision value.
probe decimal-for-b32 ok "0000c03f" <<'P'
.global .b32 x = 1.5;
P
# STRICTER: ptxas stores the low bits of the single-precision value.
probe decimal-for-b16 ok "0000" <<'P'
.global .b16 x = 1.5;
P
# STRICTER: ptxas zero-extends the 32 bits.
probe single-for-f64 ok "0000803f00000000" <<'P'
.global .f64 x = 0f3f800000;
P
# STRICTER: ptxas stores the default NaN.
probe nan-for-f32 ok "0000c07f" <<'P'
.global .f32 x = 0d7ff8000000000001;
P
# STRICTER: ptxas writes the low 64 bits and leaves the others unset.
probe initializer-b128 ok <<'P'
.global .b128 x = 1;
P
# STRICTER: no initializer is allowed for .f16 (5.4.4).
probe empty-initializer-f16 ok <<'P'
.global .f16 a[2] = {};
P

## The braces of an initializer follow the shape

probe scalar-in-braces err <<'P'
.global .u32 x = {1};
P
probe array-without-braces err <<'P'
.global .u32 a[2] = 1;
P
probe too-many-elements err <<'P'
.global .u32 a[2] = {1, 2, 3};
P
probe fewer-elements ok "01000000 00000000 00000000" <<'P'
.global .u32 a[3] = {1};
P
probe empty-braces ok <<'P'
.global .u32 a[3] = {};
P
probe nested ok "01000000 02000000 03000000 04000000 05000000 06000000" <<'P'
.global .u32 a[2][3] = {{1, 2, 3}, {4, 5, 6}};
P
probe flat-for-two-dimensions err <<'P'
.global .u32 a[2][2] = {1, 2, 3, 4};
P
probe too-deep err <<'P'
.global .u32 a[2][2] = {{{1}}};
P
probe mixed-depth err <<'P'
.global .u32 a[2][2] = {{1, 2}, 3};
P
probe row-too-long err <<'P'
.global .u32 a[2][2] = {{1, 2, 3}};
P
probe too-many-rows err <<'P'
.global .u32 a[2][2] = {{1, 2}, {3, 4}, {5, 6}};
P
probe open-rows ok "01000000 02000000 03000000 04000000 05000000 06000000" <<'P'
.global .u32 a[][2] = {{1, 2}, {3, 4}, {5, 6}};
P
probe last-row-short ok "01000000 02000000 03000000 00000000" <<'P'
.global .u32 a[2][2] = {{1, 2}, {3}};
P
# STRICTER: the spec puts 3 in a[1][0]; ptxas writes the values one after the other.
probe inner-row-short ok "01000000 03000000 00000000 00000000" <<'P'
.global .u32 a[2][2] = {{1}, {3}};
P
probe vector ok "01000000 02000000" <<'P'
.global .v2 .u32 v = {1, 2};
P
probe vector-short err <<'P'
.global .v2 .u32 v = {1};
P
probe vector-long err <<'P'
.global .v2 .u32 v = {1, 2, 3};
P
probe vector-without-braces err <<'P'
.global .v2 .u32 v = 1;
P
probe vector-array ok "01020304 05060708" <<'P'
.global .v4 .u8 v[2] = {{1, 2, 3, 4}, {5, 6, 7, 8}};
P
probe vector-array-flat err <<'P'
.global .v4 .u8 v[2] = {1, 2, 3, 4, 5, 6, 7, 8};
P
probe vector-array-short-vector err <<'P'
.global .v4 .u8 v[2] = {{1, 2}, {5}};
P

## Addresses in an initializer

probe address-u64 ok <<'P'
.global .u32 x; .global .u64 p = x;
P
# STRICTER: the address has 64 bits. Loaded on the GPU, the four bytes after `p` hold its
# upper half (address-width.ptx).
probe address-u32 ok <<'P'
.global .u32 x; .global .u32 p = x;
P
probe address-u16 err <<'P'
.global .u32 x; .global .u16 p = x;
P
probe address-s64 err <<'P'
.global .u32 x; .global .s64 p = x;
P
probe address-b64 err <<'P'
.global .u32 x; .global .b64 p = x;
P
probe address-offset ok <<'P'
.global .u32 x[4]; .global .u64 p = x+4;
P
probe address-generic ok <<'P'
.global .u32 x[4]; .global .u64 p[2] = {generic(x), generic(x)+8};
P
probe address-of-const ok <<'P'
.const .u32 x; .global .u64 p = x; .const .u64 q = generic(x);
P
probe address-of-shared err <<'P'
.shared .u32 x; .global .u64 p = x;
P
probe address-forward err <<'P'
.global .u64 p = x; .global .u32 x;
P
probe address-of-itself err <<'P'
.global .u64 p = p;
P
probe address-of-extern ok <<'P'
.extern .global .u32 x; .global .u64 p = x;
P
probe address-unknown err <<'P'
.global .u64 p = nosuch;
P
probe address-of-function ok <<'P'
.func f() { ret; }
.entry k() { ret; }
.global .u64 p[2] = {f, k};
P
# STRICTER: like address-u32, although no bytes after `p` were seen to change here.
probe address-of-function-u32 ok <<'P'
.func f() { ret; }
.global .u32 p = f;
P
probe address-of-function-offset err <<'P'
.func f() { ret; }
.global .u64 p = f+4;
P
probe address-of-function-generic err <<'P'
.func f() { ret; }
.global .u64 p = generic(f);
P
probe address-of-function-forward err <<'P'
.global .u64 p = f;
.func f() { ret; }
P
probe address-of-label err <<'P'
.entry k() { L: ret; .global .u64 p = L; }
P
probe address-of-local err <<'P'
.entry k() { .local .u32 x; .global .u64 p = x; ret; }
P
probe address-of-parameter err <<'P'
.entry k(.param .u32 a) { .global .u64 p = a; ret; }
P
probe address-of-body-global ok <<'P'
.entry k() { .global .u32 x; .global .u64 p = x; ret; }
P
probe address-of-special-register err <<'P'
.global .u64 p = %tid;
P

## The mask() operator (5.4.4)

probe mask ok <<'P'
.global .u32 x; .global .u8 p[2] = {0xff(x), 0xff00000000000000(x)};
P
probe mask-generic-offset ok <<'P'
.global .u32 x[4]; .global .u8 p = 0xff(generic(x)+4);
P
probe mask-two-bytes err <<'P'
.global .u32 x; .global .u8 p = 0xffff(x);
P
probe mask-half-byte err <<'P'
.global .u32 x; .global .u8 p = 0xf0(x);
P
probe mask-u32 ok <<'P'
.global .u32 x; .global .u32 p = 0xff(x);
P
probe mask-u16 err <<'P'
.global .u32 x; .global .u16 p = 0xff(x);
P
probe mask-constant ok "3400000000000000" <<'P'
.global .u64 p = 0xff0000(0x12345678);
P
probe mask-constant-bytes ok "3412" <<'P'
.global .u8 a[2] = {0xff(0x1234), 0xff00(0x1234)};
P
# One byte of a constant goes where an integer goes; one byte of an address does not.
probe mask-constant-s16 ok "1200" <<'P'
.global .s16 p = 0xff00(0x1234);
P
probe mask-constant-f32 err <<'P'
.global .f32 p = 0xff00(0x1234);
P
probe mask-address-s16 err <<'P'
.global .u32 x; .global .s16 p = 0xff(x);
P
probe mask-decimal err <<'P'
.global .u8 p = 0xff(1.5);
P
VERSION=7.0 SM=80 probe mask-version-7.0 err <<'P'
.global .u32 x; .global .u8 p = 0xff(x);
P
VERSION=7.1 SM=80 probe mask-version-7.1 ok <<'P'
.global .u32 x; .global .u8 p = 0xff(x);
P
VERSION=7.1 SM=80 probe mask-constant-version-7.1 err <<'P'
.global .u8 p = 0xff(1000);
P
# STRICTER: the spec has mask() of a constant from 7.3 (5.4.4); ptxas takes it from 7.2.
VERSION=7.2 SM=80 probe mask-constant-version-7.2 ok <<'P'
.global .u8 p = 0xff(1000);
P
VERSION=7.3 SM=80 probe mask-constant-version-7.3 ok <<'P'
.global .u8 p = 0xff(1000);
P

rm -rf "$dir"
exit $fail
