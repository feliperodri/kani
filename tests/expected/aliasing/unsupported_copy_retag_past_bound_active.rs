// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The control of `ok_copy_retag_past_bound_inactive` with the value in the variant that holds the
// reference past the tracked pointers: Miri retags it at `let t = o;`, and the checks cannot, so
// they are inconclusive although Miri accepts the program.
// Miri retags the value where the literal builds it too (a typed write validated under the
// default retag mode), and the checks cannot track the pointer past the bound there either:
// they fail as unsupported at the literal, before the copy.
#[derive(Clone, Copy)]
struct Four<'a>(&'a i32, &'a i32, &'a i32, &'a i32);
struct S<'a>(Four<'a>, Four<'a>, Four<'a>, Four<'a>, &'a mut i32);

#[kani::proof]
fn unsupported_copy_retag_past_bound_active() {
    let mut x = 0;
    let y = 7;
    let f = Four(&y, &y, &y, &y);
    let o: Option<S> = Some(S(f, f, f, f, &mut x));
    let t = o;
    assert!(t.is_some());
}
