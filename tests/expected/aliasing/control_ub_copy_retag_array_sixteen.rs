// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The control of `ub_copy_retag_array_past_bound` with 16 elements, whose tags the checks store:
// they perform the retag of the last one at `let _t = arr;`, which freezes `m`, and catch the last
// write through `m`.
use std::cell::Cell;

#[kani::proof]
fn control_ub_copy_retag_array_sixteen() {
    let mut x = Cell::new(0);
    let mut c = [const { Cell::new(0) }; 15];
    let [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14] = &mut c;
    let p = &raw mut x;
    let a: &mut Cell<i32> = unsafe { &mut *p };
    let m: &mut i32 = unsafe { &mut *(a as *mut Cell<i32> as *mut i32) };
    #[allow(unused_braces)]
    let arr = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, { a }];
    *m = 1;
    let _t = arr; // the retag of `_t[15]` freezes `m`
    *m = 2;
}
