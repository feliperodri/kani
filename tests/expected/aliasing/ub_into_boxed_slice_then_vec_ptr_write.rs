// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// `Vec::into_boxed_slice` builds a Global Box from the Vec's buffer in the library, which Miri
// retags. A pointer taken from the Vec before then writes, which disables the Box's tag, and the
// read through the Box is undefined behavior.
#[kani::proof]
fn ub_into_boxed_slice_then_vec_ptr_write() {
    let mut v: Vec<i32> = Vec::with_capacity(1);
    v.push(0);
    let p = v.as_mut_ptr();
    let b: Box<[i32]> = v.into_boxed_slice();
    unsafe { *p = 7 };
    assert_eq!(b[0], 7);
}
