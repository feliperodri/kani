// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! A safe function called through an `unsafe fn` pointer it coerced to: the pointer's signature
//! names the function, so the call passes the tags of its arguments. A write through the parent
//! `p` disables the returned reference, and the write through it after that is UB.

fn id(x: &mut u8) -> &mut u8 {
    x
}

#[kani::proof]
fn ub_fn_pointer_unsafe_coercion() {
    let mut v = 0u8;
    let p = &mut v as *mut u8;
    let f: unsafe fn(&mut u8) -> &mut u8 = id;
    let r = unsafe { f(&mut *p) };
    unsafe { *p = 1 };
    *r = 2;
}
