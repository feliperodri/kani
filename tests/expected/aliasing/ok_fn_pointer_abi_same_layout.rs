// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! A function taking `&mut i32` called through an `unsafe fn(*mut i32)` pointer: the two
//! signatures are ABI-compatible and list their pointers the same way, so the call passes the
//! raw pointer's tag, and the callee's write through its reference, a child of it, is allowed.

fn g(b: &mut i32) {
    *b = 2;
}

#[kani::proof]
fn ok_fn_pointer_abi_same_layout() {
    let mut x = 0i32;
    let p = &raw mut x;
    let f: unsafe fn(*mut i32) = unsafe { std::mem::transmute(g as fn(&mut i32)) };
    unsafe { f(p) };
    assert!(x == 2);
}
