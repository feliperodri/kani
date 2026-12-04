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
// Unwind bound 4: `chain` runs at most 2 iterations (n <= 2), so 4 covers its loop with the
// unwinding assertions on; a bound that is too low fails the harness instead of passing it.
#[kani::unwind(4)]
fn ok_ret_loop_count() {
    let mut a = 0u8;
    let base = &mut a as *mut u8;
    let n: u8 = kani::any();
    // Precondition of the harness (not of `chain`): n <= 2 bounds the loop below the unwind bound.
    // Paths with n = 0, 1 and 2 already meet at the return with three different tag counts.
    kani::assume(n <= 2);
    let r = chain(n, unsafe { &mut *base });
    let _v = unsafe { *r };
    unsafe { *base = 1 };
}
