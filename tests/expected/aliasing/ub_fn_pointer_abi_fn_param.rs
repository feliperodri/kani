// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! As `ub_fn_pointer_abi_maybeuninit`, with a parameter of function pointer type: `fn()` and
//! `&mut i32` both have a pointer's ABI, so the call is allowed, but the callee's first pointer is
//! its second parameter. Its write through `b`, which is `p`, whose tag is disabled, must not
//! verify. It fails as unsupported.

use std::mem::transmute;

fn g(_h: fn(), b: *mut i32) {
    unsafe { *b = 2 };
}

#[kani::proof]
fn ub_fn_pointer_abi_fn_param() {
    let mut x = 0i32;
    let r0 = &mut x;
    let p = r0 as *mut i32;
    let r = &mut x;
    *r = 1;
    let f: fn(&mut i32, *mut i32) = unsafe { transmute(g as fn(fn(), *mut i32)) };
    f(r, p);
}
