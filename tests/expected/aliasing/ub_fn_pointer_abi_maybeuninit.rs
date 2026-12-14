// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! A function pointer called at an ABI-compatible type other than its function's: the pointer type
//! says `MaybeUninit<*mut i32>` where the callee takes `*mut i32`. The two list the pointers of the
//! arguments differently (the checks track no pointer in a `MaybeUninit`), so the callee must not
//! read the caller's tags: its write through `a`, which is `p`, whose tag the write through `r`
//! disabled, is UB, and must not verify. It fails as unsupported.

use std::mem::{MaybeUninit, transmute};

fn g(a: *mut i32, _b: *mut i32) {
    unsafe { *a = 2 };
}

#[kani::proof]
fn ub_fn_pointer_abi_maybeuninit() {
    let mut x = 0i32;
    let r0 = &mut x;
    let p = r0 as *mut i32;
    let r = &mut x;
    *r = 1;
    let f: fn(MaybeUninit<*mut i32>, *mut i32) = unsafe { transmute(g as fn(*mut i32, *mut i32)) };
    f(MaybeUninit::new(p), r as *mut i32);
}
