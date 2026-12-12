// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The control of `ub_copy_retag_after_many_pointers_freezes` with 16 pointers, all of which the
// checks track: they perform the retag of the `&mut Cell` at `let _t = s;`, which freezes `m`,
// and catch the last write through `m`.
use std::cell::Cell;

#[derive(Clone, Copy)]
struct Four<'a>(&'a i32, &'a i32, &'a i32, &'a i32);
struct S<'a>(Four<'a>, Four<'a>, Four<'a>, (&'a i32, &'a i32, &'a i32), &'a mut Cell<i32>);

#[kani::proof]
fn control_ub_copy_retag_sixteen_pointers() {
    let mut x = Cell::new(0);
    let y = 7;
    let f = Four(&y, &y, &y, &y);
    let p = &raw mut x;
    let a: &mut Cell<i32> = unsafe { &mut *p };
    let m: &mut i32 = unsafe { &mut *(a as *mut Cell<i32> as *mut i32) };
    #[allow(unused_braces)]
    let s = S(f, f, f, (&y, &y, &y), { a });
    *m = 1;
    let _t = s; // the retag of `_t.4` freezes `m`
    *m = 2;
}
