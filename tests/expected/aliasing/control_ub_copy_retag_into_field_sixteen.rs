// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The control of `ub_copy_retag_into_field_past_bound` with 16 pointers in the local, all of
// which have tags: the checks perform both retags of the reference at `pair.1 = w;` (into the
// temporary, then into `pair.1`), the first of which freezes `m`, and catch the last write
// through `m`.
use std::cell::Cell;

#[derive(Clone, Copy)]
struct Four<'a>(&'a i32, &'a i32, &'a i32, &'a i32);
struct W<'a>(&'a mut Cell<i32>);

#[kani::proof]
fn control_ub_copy_retag_into_field_sixteen() {
    let mut x = Cell::new(0);
    let mut z = Cell::new(0);
    let y = 7;
    let f = Four(&y, &y, &y, &y);
    let p = &raw mut x;
    let a: &mut Cell<i32> = unsafe { &mut *p };
    let m: &mut i32 = unsafe { &mut *(a as *mut Cell<i32> as *mut i32) };
    #[allow(unused_braces)]
    let w = W({ a });
    let mut pair = ((f, f, f, (&y, &y, &y)), W(&mut z));
    *m = 1;
    pair.1 = w;
    *m = 2;
    let _ = pair;
}
