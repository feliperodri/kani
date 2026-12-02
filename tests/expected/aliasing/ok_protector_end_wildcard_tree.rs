// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The argument's tag is in the tree of a pointer created from an integer: when the function
//! returns, the end of its protector is an access that the checks do not model for such tags. They
//! must say so instead of ignoring the access.

#[inline(never)]
fn f(a: &mut u8) {
    *a = 1;
}

#[kani::proof]
fn ok_protector_end_wildcard_tree() {
    let mut x = 0u8;
    let addr = &mut x as *mut u8 as usize;
    f(unsafe { &mut *(addr as *mut u8) });
}
