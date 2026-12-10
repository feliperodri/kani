// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Writing through an alias of a protected `&mut` argument whose own slot has its address taken.
// The argument's tag goes to shadow memory, and the function-entry retag must still protect it.
#[inline(never)]
fn f(mut r: &mut i32, p: *mut i32) {
    let _slot = &raw mut r;
    unsafe { *p = 1 };
}

#[kani::proof]
fn ub_arg_ref_slot_address_taken() {
    let mut x = 0;
    let p = &raw mut x;
    unsafe { f(&mut *p, p) };
}
