// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! A function taking two `&mut i32` called through a pointer whose type takes two `*mut i32`, an
//! ABI-compatible signature with the same pointer layout, with one raw pointer for both. The
//! callee's two arguments are protected children of the same tag: the write through `x` is a
//! write foreign to the protected `y`, which is UB.

fn both(x: &mut i32, y: &mut i32) {
    *x = 1;
    *y = 2;
}

#[kani::proof]
fn ub_fn_pointer_abi_refs_as_raw() {
    let mut v = 0i32;
    let p = &raw mut v;
    let f: fn(*mut i32, *mut i32) = unsafe { std::mem::transmute(both as fn(&mut i32, &mut i32)) };
    f(p, p);
}
