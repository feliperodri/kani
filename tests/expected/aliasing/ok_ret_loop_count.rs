// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `chain` reborrows its argument a nondeterministic number of times and returns the last
//! reborrow: the paths meet at the return with different numbers of tags, and the returned tag
//! is a different one on each.

#[inline(never)]
fn chain(n: u8, x: &mut u8) -> *mut u8 {
    let mut p = x as *mut u8;
    let mut i = 0;
    while i < n {
        let r = unsafe { &mut *p };
        p = r as *mut u8;
        i += 1;
    }
    p
}

#[kani::proof]
#[kani::unwind(4)]
fn ok_ret_loop_count() {
    let mut a = 0u8;
    let base = &mut a as *mut u8;
    let n: u8 = kani::any();
    kani::assume(n <= 2);
    let r = chain(n, unsafe { &mut *base });
    let _v = unsafe { *r };
    unsafe { *base = 1 };
}
