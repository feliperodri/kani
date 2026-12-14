// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// An array of 17 `&mut Cell` copied with a retag: an array local is in memory, where the checks
// store the tags of its first 16 elements only. Miri retags all 17 at `let _t = arr;`; the
// retag of the last one reads through it, foreign to the active `m`, which freezes `m`, so the
// last write through `m` is undefined behavior.
// Miri retags the value where the literal builds it too (a typed write validated under the
// default retag mode), and the checks cannot track the pointer past the bound there either:
// they fail as unsupported at the literal, before the copy.
use std::cell::Cell;

#[kani::proof]
fn ub_copy_retag_array_past_bound() {
    let mut x = Cell::new(0);
    let mut c = [const { Cell::new(0) }; 16];
    let [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] = &mut c;
    let p = &raw mut x;
    let a: &mut Cell<i32> = unsafe { &mut *p };
    let m: &mut i32 = unsafe { &mut *(a as *mut Cell<i32> as *mut i32) };
    #[allow(unused_braces)]
    let arr = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, { a }];
    *m = 1;
    let _t = arr; // the retag of `_t[16]` freezes `m`
    *m = 2;
}
