// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A value copied with a retag whose reference past the tracked pointers is in an enum variant the
// value is not in: Miri retags nothing there, and the checks do not fail.
#[derive(Clone, Copy)]
struct Four<'a>(&'a i32, &'a i32, &'a i32, &'a i32);
struct S<'a>(Four<'a>, Four<'a>, Four<'a>, Four<'a>, &'a mut i32);

#[kani::proof]
fn ok_copy_retag_past_bound_inactive() {
    let mut x = 0;
    let o: Option<S> = None;
    let t = o;
    let r = &mut x;
    *r = 1;
    assert!(t.is_none());
}
