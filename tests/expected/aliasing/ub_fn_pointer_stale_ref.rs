// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! The reference that a call through a function pointer returns is a child of the reference
//! passed to it: a write through the parent `p` disables it, and the write through it after
//! that is UB.

fn id(x: &mut u8) -> &mut u8 {
    x
}

#[kani::proof]
fn ub_fn_pointer_stale_ref() {
    let mut v = 0u8;
    let p = &mut v as *mut u8;
    let f: fn(&mut u8) -> &mut u8 = id;
    let r = f(unsafe { &mut *p });
    unsafe { *p = 1 };
    *r = 2;
}
