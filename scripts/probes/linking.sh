#!/usr/bin/env bash
# Asks ptxas whether small modules are valid, and compares the answers with what was observed
# on 2026-11-17, 2026-11-18 and 2026-11-25 with CUDA 13.2. No GPU is needed. These are the cases behind the rules of
# `PTXLean.Core.Linked` and `PTXLean.Core.Check` on names, scopes and declarations; each has a
# matching example in `Tests/Core/Linked.lean`, under the same name.
#
# ptxas runs with -c (compile only), so that a module may call a function it declares
# `.extern`, as in the core, where linking is per module.
#
# In eight cases, marked STRICTER, ptxas accepts a module that the spec rules out or leaves
# without a meaning. The core rejects it.
#
# One probe has no example in Lean, because the syntax tree cannot hold what it tests:
# `target-between-items` is a syntax error.
#
#   linking.sh        compare with the expected verdicts
#   linking.sh -v     also print the assembler's first message for rejected cases
set -uo pipefail
PTXAS="${CUDA_HOME:-/usr/local/cuda}/bin/ptxas"
dir="$(mktemp -d)"
verbose="${1:-}"
fail=0

# probe NAME ok|err [VERSION [SM [ARCH]]]  -- module body on stdin, header added here.
# SM is the target of the header and ARCH the one ptxas compiles for (SM if not given); a
# module that names a higher target further down needs the higher ARCH.
# raw NAME ok|err ARCH                     -- the whole module on stdin
probe() {
  local name="$1" want="$2" version="${3:-9.2}" sm="${4:-120}"
  { printf '.version %s\n.target sm_%s\n.address_size 64\n' "$version" "$sm"; cat; } |
    raw "$name" "$want" "${5:-$sm}"
}
raw() {
  local name="$1" want="$2" arch="$3" got msg
  cat > "$dir/$name.ptx"
  if msg="$("$PTXAS" -c -arch="sm_$arch" -o /dev/null "$dir/$name.ptx" 2>&1)"; then got=ok; else got=err; fi
  msg="$(grep -oE '(error|fatal) *: .*' <<<"$msg" | head -1)"
  if [[ "$got" == "$want" ]]; then
    if [[ -n "$verbose" && "$got" == err ]]; then echo "ok    $name   ($msg)"; else echo "ok    $name"; fi
  else echo "FAIL  $name: expected $want, got $got   $msg"; fail=1; fi
}

## Labels belong to the block they stand in

probe label-into-block err <<'P'
.entry k() { bra L; { L: ret; } ret; }
P
probe label-out-of-block ok <<'P'
.entry k() { { bra L; } L: ret; }
P
probe label-forward-in-block ok <<'P'
.entry k() { { bra L; L: ret; } }
P
probe label-twice-in-separate-blocks ok <<'P'
.entry k() { { L: bra L; } { L: bra L; } ret; }
P
probe label-shadows-outer ok <<'P'
.entry k() { L: ret; { L: bra L; } bra L; }
P
probe label-twice-in-one-block err <<'P'
.entry k() { L: ret; L: ret; }
P
probe label-and-register-share-name err <<'P'
.entry k() { .reg .u32 L; L: ret; }
P
probe label-and-inner-register-share-name ok <<'P'
.entry k() { L: { .reg .u32 L; mov.u32 L, 1; } ret; }
P

# In label-inner-wins the branch goes to the label of the block, not to the earlier label
# outside it. That is a matter of meaning, not of validity: run.sh runs the same kernel
# (label-scope.ptx) and checks that it stores 3.
probe label-inner-wins ok <<'P'
.entry k(.param .u64 pbuf) {
 .reg .u64 b; .reg .u32 v;
 ld.param.u64 b, [pbuf];
 bra start;
L: mov.u32 v, 2;
 bra done;
start:
 { bra L;
   mov.u32 v, 9;
   L: mov.u32 v, 3;
   bra done; }
done:
 st.global.u32 [b], v;
 ret;
}
P

## A name that is declared when it is used wins over a label that comes later

probe call-before-label-of-same-name ok <<'P'
.func f() { ret; }
.entry k() { call f, (); f: ret; }
P
probe call-after-label-of-same-name err <<'P'
.func f() { ret; }
.entry k() { f: call f, (); ret; }
P
probe branch-to-label-named-like-function err <<'P'
.func f() { ret; }
.entry k() { bra f; f: ret; }
P
probe register-then-inner-label-later ok <<'P'
.entry k() { .reg .u32 L; { mov.u32 L, 1; L: ret; } ret; }
P
probe branch-to-outer-register err <<'P'
.entry k() { .reg .u32 L; { bra L; L: ret; } ret; }
P
probe special-register-then-label ok <<'P'
.entry k() { .reg .u32 r; mov.u32 r, %laneid; %laneid: ret; }
P

## A reference to a label is settled by the innermost block that declares the name

probe forward-branch-then-register err <<'P'
.entry k() { { bra M; .reg .u32 M; } M: ret; }
P
probe branch-to-earlier-label-then-register err <<'P'
.entry k() { M: ret; { bra M; .reg .u32 M; } ret; }
P
probe forward-branch-to-table err <<'P'
.entry k() { bra M; M: .branchtargets N; N: ret; }
P
probe table-entry-then-register err <<'P'
.entry k() { { ts: .branchtargets M; .reg .u32 M; } M: ret; }
P

## Branch and call tables

probe table-unused-unknown-label err <<'P'
.entry k() { ts: .branchtargets missing; ret; }
P
probe table-unused ok <<'P'
.entry k() { ts: .branchtargets done; done: ret; }
P
probe table-used ok <<'P'
.entry k() { .reg .u32 i; ts: .branchtargets a, b; brx.idx i, ts; a: ret; b: ret; }
P
probe table-used-before-directive err <<'P'
.entry k() { .reg .u32 i; brx.idx i, ts; ts: .branchtargets a, b; a: ret; b: ret; }
P
probe table-label-in-inner-block err <<'P'
.entry k() { .reg .u32 i; ts: .branchtargets a; brx.idx i, ts; { a: ret; } ret; }
P
probe table-used-from-inner-block ok <<'P'
.entry k() { .reg .u32 i; ts: .branchtargets a; { brx.idx i, ts; } a: ret; }
P
probe calltargets-unused-unknown-function err <<'P'
.entry k() { fs: .calltargets missing; ret; }
P
probe calltargets-unused ok <<'P'
.func f() { ret; }
.entry k() { fs: .calltargets f; ret; }
P
probe calltargets-named-like-its-entry err <<'P'
.func h() { ret; }
.entry k() { h: .calltargets h; ret; }
P
# STRICTER: an entry of a branch table must be a position.
probe branchtargets-names-itself ok <<'P'
.entry k() { M: .branchtargets M; ret; }
P
# A directive without a label is a syntax error; the syntax tree cannot express it.
probe directive-without-label err <<'P'
.entry k() { L: ret; .branchtargets L; }
P
probe calltargets-used-before-directive err <<'P'
.func f() { ret; }
.entry k() { .reg .u64 p; mov.u64 p, f; call p, (), fs; fs: .calltargets f; ret; }
P
probe prototype-used ok <<'P'
.func f() { ret; }
.entry k() { .reg .u64 p; mov.u64 p, f; pr: .callprototype _ (); call p, (), pr; ret; }
P
probe prototype-used-before-directive err <<'P'
.func f() { ret; }
.entry k() { .reg .u64 p; mov.u64 p, f; call p, (), pr; pr: .callprototype _ (); ret; }
P

## Aliases (11.3.3)

probe alias ok <<'P'
.visible .func bar();
.visible .func foo() { ret; }
.alias bar, foo;
.entry k() { call bar, (); ret; }
P
probe alias-without-declaration err <<'P'
.visible .func foo() { ret; }
.alias bar, foo;
.entry k() { call bar, (); ret; }
P
probe alias-before-definition ok <<'P'
.visible .func bar();
.visible .func foo();
.alias bar, foo;
.visible .func foo() { ret; }
.entry k() { ret; }
P
probe alias-of-declaration err <<'P'
.visible .func bar();
.extern .func foo();
.alias bar, foo;
.entry k() { ret; }
P
probe alias-with-body err <<'P'
.visible .func bar() { ret; }
.visible .func foo() { ret; }
.alias bar, foo;
.entry k() { ret; }
P
probe alias-of-entry err <<'P'
.visible .func bar();
.visible .entry foo() { ret; }
.alias bar, foo;
.entry k() { ret; }
P
probe alias-of-weak err <<'P'
.visible .func bar();
.weak .func foo() { ret; }
.alias bar, foo;
.entry k() { ret; }
P
probe alias-prototype-differs err <<'P'
.visible .func bar(.param .u32 a);
.visible .func foo(.param .u64 a) { ret; }
.alias bar, foo;
.entry k() { ret; }
P
probe alias-twice err <<'P'
.visible .func bar();
.visible .func foo() { ret; }
.visible .func foo2() { ret; }
.alias bar, foo;
.alias bar, foo2;
.entry k() { ret; }
P
# STRICTER: the aliasee must be a function defined in the module (11.3.3).
probe alias-of-alias ok <<'P'
.visible .func baz();
.visible .func bar();
.visible .func foo() { ret; }
.alias bar, foo;
.alias baz, bar;
.entry k() { ret; }
P
# Not probed: an alias whose name is defined with a body after the `.alias`. ptxas accepts it
# without -c and crashes with -c. The core rejects it (an alias is declared without a body).

## A declaration and a definition of one function must agree

probe signature-type-differs err <<'P'
.func g(.param .u32 a);
.func g(.param .u64 a) { ret; }
.entry k() { ret; }
P
probe signature-names-differ ok <<'P'
.func g(.param .u32 a);
.func g(.param .u32 b) { ret; }
.entry k() { ret; }
P
probe signature-space-differs err <<'P'
.func g(.reg .u32 a);
.func g(.param .u32 a) { ret; }
.entry k() { ret; }
P
probe signature-linkage-differs ok <<'P'
.visible .func g(.param .u32 a);
.func g(.param .u32 a) { ret; }
.entry k() { ret; }
P
probe signature-count-differs err <<'P'
.func g(.param .u32 a);
.func g(.param .u32 a, .param .u32 b) { ret; }
.entry k() { ret; }
P
probe signature-return-differs err <<'P'
.func (.param .u32 r) g();
.func (.param .u64 r) g() { ret; }
.entry k() { ret; }
P
probe signature-return-missing err <<'P'
.func g();
.func (.param .u32 r) g() { ret; }
.entry k() { ret; }
P
probe signature-natural-alignment ok <<'P'
.func g(.param .align 4 .u32 a);
.func g(.param .u32 a) { ret; }
.entry k() { ret; }
P
probe signature-alignment-differs err <<'P'
.func g(.param .align 8 .u32 a);
.func g(.param .u32 a) { ret; }
.entry k() { ret; }
P
probe signature-array-size-differs err <<'P'
.func g(.param .b8 a[8]);
.func g(.param .b8 a[16]) { ret; }
.entry k() { ret; }
P
probe signature-array-same-bytes err <<'P'
.func g(.param .b8 a[8]);
.func g(.param .b64 a) { ret; }
.entry k() { ret; }
P
probe signature-signedness-differs err <<'P'
.func g(.param .u32 a);
.func g(.param .s32 a) { ret; }
.entry k() { ret; }
P
probe signature-two-declarations-differ err <<'P'
.extern .func g(.param .u32 a);
.extern .func g(.param .u64 a);
.entry k() { ret; }
P
probe declaration-after-definition err <<'P'
.func g(.param .u32 a) { ret; }
.func g(.param .u32 a);
.entry k() { ret; }
P
probe signature-kind-differs err <<'P'
.func g();
.entry g() { ret; }
P
probe function-defined-twice err <<'P'
.func g() { ret; }
.func g() { ret; }
.entry k() { ret; }
P

probe extern-function-defined err <<'P'
.extern .func g();
.func g() { ret; }
.entry k() { ret; }
P
probe extern-function-with-body err <<'P'
.extern .func g() { ret; }
.entry k() { ret; }
P
probe extern-declared-again-without-linkage err <<'P'
.extern .func g();
.func g();
.entry k() { ret; }
P
probe extern-declared-twice ok <<'P'
.extern .func g();
.extern .func g();
.entry k() { ret; }
P
probe function-never-defined err <<'P'
.func g();
.entry k() { ret; }
P
probe extern-function-never-defined ok <<'P'
.extern .func g();
.entry k() { call g, (); ret; }
P

## The first declaration of a function fixes its linkage

probe linkage-from-declaration ok <<'P'
.weak .func f();
.func f() { ret; }
.entry k() { ret; }
P
probe linkage-added-by-definition err <<'P'
.func f();
.weak .func f() { ret; }
.entry k() { ret; }
P
probe linkage-changed-by-definition err <<'P'
.weak .func f();
.visible .func f() { ret; }
.entry k() { ret; }
P
probe alias-of-weak-declaration err <<'P'
.visible .func bar();
.weak .func foo();
.func foo() { ret; }
.alias bar, foo;
.entry k() { ret; }
P

## At module level a name is known from its declaration on

probe call-before-declaration err <<'P'
.entry k() { call g, (); ret; }
.func g() { ret; }
P
probe call-declared-defined-later ok <<'P'
.func g();
.entry k() { call g, (); ret; }
.func g() { ret; }
P
probe call-self ok <<'P'
.func g() { call g, (); ret; }
.entry k() { ret; }
P
probe calltargets-before-declaration err <<'P'
.entry k() { fs: .calltargets g; ret; }
.func g() { ret; }
P
probe calltargets-shadowed-by-register err <<'P'
.func f() { ret; }
.entry k() { .reg .b32 f; fs: .calltargets f; ret; }
P
probe global-used ok <<'P'
.global .u32 x;
.entry k() { .reg .u32 r; mov.u32 r, 1; st.global.u32 [x], r; ret; }
P
probe global-before-declaration err <<'P'
.entry k() { .reg .u32 r; mov.u32 r, 1; st.global.u32 [x], r; ret; }
.global .u32 x;
P
probe alias-before-declarations err <<'P'
.alias bar, foo;
.visible .func bar();
.visible .func foo() { ret; }
.entry k() { ret; }
P
probe alias-before-alias-declaration err <<'P'
.visible .func foo() { ret; }
.alias bar, foo;
.visible .func bar();
.entry k() { ret; }
P
probe alias-before-aliasee-declaration err <<'P'
.visible .func bar();
.alias bar, foo;
.visible .func foo() { ret; }
.entry k() { ret; }
P
probe call-alias-before-directive ok <<'P'
.visible .func bar();
.visible .func foo() { ret; }
.entry k() { call bar, (); ret; }
.alias bar, foo;
P
probe global-and-function-share-name err <<'P'
.global .u32 f;
.func f() { ret; }
.entry k() { ret; }
P
probe function-and-global-share-name err <<'P'
.func f() { ret; }
.global .u32 f;
.entry k() { ret; }
P
probe global-declared-twice err <<'P'
.global .u32 x;
.global .u32 x;
.entry k() { ret; }
P
probe function-named-like-special-register err <<'P'
.func %tid() { ret; }
.entry k() { ret; }
P
probe global-named-like-special-register err <<'P'
.global .u32 %tid;
.entry k() { ret; }
P
probe parameter-and-label-named-like-special-registers ok <<'P'
.entry k(.param .u32 %tid) { %laneid: ret; }
P
probe parameter-hides-global ok <<'P'
.global .u32 x;
.entry k(.param .u32 x) { ret; }
P
probe register-named-like-special-register ok <<'P'
.entry k() { .reg .u32 %tid; mov.u32 %tid, 1; ret; }
P

## Guards

probe guard-special-register ok 8.0 90 <<'P'
.entry k() { @%is_explicit_cluster bra done; done: ret; }
P
probe guard-special-register-negated ok <<'P'
.entry k() { @!%is_explicit_cluster bra done; done: ret; }
P
probe guard-special-register-not-predicate err <<'P'
.entry k() { @%laneid bra done; done: ret; }
P
probe guard-special-register-too-early err 7.7 80 <<'P'
.entry k() { @%is_explicit_cluster bra done; done: ret; }
P

## Declarations

probe b128-register-before-8.3 err 8.0 90 <<'P'
.entry k() { .reg .b128 r; ret; }
P
probe b128-global-before-8.3 err 8.0 90 <<'P'
.global .b128 g;
.entry k() { ret; }
P
probe b128-parameter-before-8.3 err 8.0 90 <<'P'
.func g(.param .b128 a) { ret; }
.entry k() { ret; }
P
# STRICTER: the type does not exist in this version, wherever it is written.
probe b128-extern-parameter-before-8.3 ok 8.0 90 <<'P'
.extern .func g(.param .b128 a);
.entry k() { ret; }
P
probe b128-register-from-8.3 ok 8.3 90 <<'P'
.entry k() { .reg .b128 r; ret; }
P
probe register-alignment-not-power-of-two err <<'P'
.entry k() { .reg .align 3 .u32 r; ret; }
P
probe register-alignment ok <<'P'
.entry k() { .reg .align 4 .u32 r; ret; }
P
probe pointer-alignment-not-power-of-two err <<'P'
.entry k(.param .u64 .ptr .global .align 3 x) { ret; }
P
probe pointer-alignment ok <<'P'
.entry k(.param .u64 .ptr .global .align 4 x) { ret; }
P
probe prototype-alignment-not-power-of-two err <<'P'
.entry k() { p: .callprototype _ (.param .align 3 .u32 _); ret; }
P
# STRICTER: as above.
probe prototype-b128-before-8.3 ok 8.0 90 <<'P'
.entry k() { p: .callprototype _ (.param .b128 _); ret; }
P

## Special registers have versions too

probe special-register-too-early err 7.7 80 <<'P'
.entry k() { .reg .u32 r; mov.u32 r, %clusterid.x; ret; }
P
probe special-register ok 7.8 90 <<'P'
.entry k() { .reg .u32 r; mov.u32 r, %clusterid.x; ret; }
P

## A `.target` after the first

# `%clusterid` needs sm_90. A `.target` in a function body counts from where it stands.
probe target-too-low err 9.2 80 90 <<'P'
.entry k() { .reg .u32 r; mov.u32 r, %clusterid.x; ret; }
P
probe target-in-body ok 9.2 80 90 <<'P'
.entry k() { .reg .u32 r; .target sm_90
  mov.u32 r, %clusterid.x; ret; }
P
probe target-in-body-after-use err 9.2 80 90 <<'P'
.entry k() { .reg .u32 r; mov.u32 r, %clusterid.x; .target sm_90
  ret; }
P
# It stays in force after the function, and after the block it stands in.
probe target-in-body-holds-for-next-function ok 9.2 80 90 <<'P'
.entry k() { .target sm_90
  ret; }
.entry j() { .reg .u32 r; mov.u32 r, %clusterid.x; ret; }
P
probe target-in-block-holds-after-block ok 9.2 80 90 <<'P'
.entry k() { .reg .u32 r; { .target sm_90
  } mov.u32 r, %clusterid.x; ret; }
P
# The last directive counts, not the highest.
probe target-in-body-lowers err 9.2 90 90 <<'P'
.entry k() { .reg .u32 r; .target sm_80
  mov.u32 r, %clusterid.x; ret; }
P
probe target-in-body-unknown-in-version err 7.0 80 90 <<'P'
.entry k() { .target sm_90
  ret; }
P
# Between the items of a module the directive is a syntax error.
probe target-between-items err 9.2 80 90 <<'P'
.entry j() { ret; }
.target sm_90
.entry k() { ret; }
P
# The header can hold more than one.
raw target-second-in-header ok 90 <<'P'
.version 9.2
.target sm_80
.target sm_90
.address_size 64
.entry k() { .reg .u32 r; mov.u32 r, %clusterid.x; ret; }
P
# `map_f64_to_f32` is for targets without double precision, before sm_13.
raw target-map-f64-to-f32 err 80 <<'P'
.version 9.2
.target sm_80, map_f64_to_f32
.address_size 64
.entry k() { ret; }
P

## A module has one texturing mode: the one its header names, or unified

# A `.samplerref` exists only in independent mode, which shows the mode in force.
probe samplerref-in-unified-mode err <<'P'
.global .samplerref s;
P
raw samplerref-in-independent-mode ok 90 <<'P'
.version 9.2
.target sm_80, texmode_independent
.address_size 64
.global .samplerref s;
P
raw texmode-from-second-header-target ok 90 <<'P'
.version 9.2
.target sm_80
.target sm_90, texmode_independent
.address_size 64
.global .samplerref s;
P
raw texmode-two-in-header err 90 <<'P'
.version 9.2
.target sm_80, texmode_unified
.target sm_90, texmode_independent
.address_size 64
P
probe texmode-in-body-is-the-default ok 9.2 80 90 <<'P'
.entry k() { .target sm_90, texmode_unified
  ret; }
P
probe texmode-in-body-differs err 9.2 80 90 <<'P'
.entry k() { .target sm_90, texmode_independent
  ret; }
P
raw texmode-in-body-repeats-header ok 90 <<'P'
.version 9.2
.target sm_80, texmode_independent
.address_size 64
.entry k() { .target sm_90, texmode_independent
  ret; }
P

## A module variable can be declared `.extern` several times and defined once

probe extern-variable-twice ok <<'P'
.extern .global .u32 x;
.extern .global .u32 x;
.entry k() { .reg .u32 r; st.global.u32 [x], r; ret; }
P
probe extern-variable-then-visible-definition ok <<'P'
.extern .global .u32 x;
.visible .global .u32 x;
P
probe variable-known-from-first-declaration ok <<'P'
.extern .global .u32 x;
.entry k() { .reg .u32 r; st.global.u32 [x], r; ret; }
.visible .global .u32 x;
P
probe variable-defined-twice err <<'P'
.visible .global .u32 x;
.weak .global .u32 x;
P
# An `.extern` symbol is defined `.visible` or `.weak` (11.7.1).
probe extern-variable-then-plain-definition err <<'P'
.extern .global .u32 x;
.global .u32 x;
P
# STRICTER: the same in the other order.
probe plain-definition-then-extern-variable ok <<'P'
.global .u32 x;
.extern .global .u32 x;
P
probe extern-variable-type-differs err <<'P'
.extern .global .u32 x;
.extern .global .s32 x;
P
probe extern-variable-size-differs err <<'P'
.extern .global .u32 x[4];
.extern .global .u32 x[8];
P
probe extern-variable-scalar-and-array err <<'P'
.extern .global .u32 x;
.extern .global .u32 x[1];
P
probe extern-variable-open-size ok <<'P'
.extern .global .u32 x[];
.extern .global .u32 x[8];
P
# STRICTER: one variable in two state spaces, or with two alignments, has no meaning.
probe extern-variable-space-differs ok <<'P'
.extern .global .u32 x;
.extern .const .u32 x;
P
probe extern-variable-alignment-differs ok <<'P'
.extern .global .u32 x;
.extern .global .align 8 .u32 x;
P
probe extern-variable-with-initializer err <<'P'
.extern .global .u32 x = 1;
P

## Linking directives only where they are allowed (11.7)

probe common-function err <<'P'
.common .func f() { ret; }
P
probe common-kernel err <<'P'
.common .entry k() { ret; }
P
probe common-global ok <<'P'
.common .global .u32 x;
P
probe common-const err <<'P'
.common .const .u32 x = 1;
P
probe common-shared err <<'P'
.common .shared .u32 x;
P
probe common-texref err <<'P'
.common .global .texref t;
P
probe weak-const ok <<'P'
.weak .const .u32 x = 1;
P
probe linkage-on-register err <<'P'
.entry k() { .visible .reg .u32 a; ret; }
P
probe linkage-on-local err <<'P'
.entry k() { .visible .local .u32 a; ret; }
P
probe linkage-on-parameter err <<'P'
.entry k(.weak .param .u32 a) { ret; }
P

## A component selector needs a vector with that component

probe selector-on-vector ok <<'P'
.entry k() { .reg .v4 .u32 v; .reg .u32 r; mov.u32 r, v.w; mov.u32 v.x, r; mov.u32 r, %tid.w; ret; }
P
probe selector-on-scalar-register err <<'P'
.entry k() { .reg .u32 r, a; mov.u32 r, a.x; ret; }
P
probe selector-on-scalar-destination err <<'P'
.entry k() { .reg .u32 r, a; mov.u32 a.x, r; ret; }
P
probe selector-on-scalar-special-register err <<'P'
.entry k() { .reg .u32 r; mov.u32 r, %laneid.x; ret; }
P
# ptxas does not reject this one: it crashes.
probe selector-beyond-vector err <<'P'
.entry k() { .reg .v2 .u32 v; .reg .u32 r; mov.u32 r, v.z; ret; }
P
# STRICTER: a vector of two has no third component (5.4.2).
probe selector-beyond-vector-destination ok <<'P'
.entry k() { .reg .v2 .u32 v; .reg .u32 r; mov.u32 v.z, r; ret; }
P

rm -rf "$dir"
exit $fail
