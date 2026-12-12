// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The control of `ub_copy_retag_after_many_pointers`: no access invalidates the 17th reference
// before the copy retags it. Miri accepts the program, but the checks still cannot perform that
// retag, so they are inconclusive.
// Miri retags the value where the literal builds it too (a typed write validated under the
// default retag mode), and the checks cannot track the pointer past the bound there either:
// they fail as unsupported at the literal, before the copy.
#[derive(Clone, Copy)]
struct Four<'a>(&'a i32, &'a i32, &'a i32, &'a i32);
struct S<'a>(Four<'a>, Four<'a>, Four<'a>, Four<'a>, &'a mut i32);

#[kani::proof]
fn unsupported_copy_retag_after_many_pointers() {
    let mut x = 0;
    let y = 7;
    let f = Four(&y, &y, &y, &y);
    let s = S(f, f, f, f, &mut x);
    let t = s;
    *t.4 = 1;
}
