// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! On one path `stash` stores a pointer with a tag it created in memory that outlives it; on
//! the other it creates two tags that nothing keeps. The paths meet at the return with different
//! numbers of tags, and the stored one must survive the return.

#[inline(never)]
fn stash(c: bool, x: &mut u8, slot: &mut *mut u8) {
    if c {
        let r = &mut *x;
        *slot = r as *mut u8;
    } else {
        let _a = &*x;
        let _b = &*x;
    }
}

#[kani::proof]
fn ub_ret_stored_on_one_path() {
    let mut a = 0u8;
    let base = &mut a as *mut u8;
    let mut slot: *mut u8 = base;
    let c: bool = kani::any();
    stash(c, unsafe { &mut *base }, &mut slot);
    unsafe { *base = 1 };
    let _v = unsafe { *slot };
}
