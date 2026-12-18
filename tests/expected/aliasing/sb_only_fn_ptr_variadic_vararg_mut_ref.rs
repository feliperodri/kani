// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A Rust-defined C-variadic function called through a function pointer with a `&mut u8` vararg,
//! while the callee writes the byte through a raw pointer made before the reference. Miri moves
//! varargs into the callee's `VaList` without retags, so no protector covers the vararg. Tree
//! Borrows accepts the write; Stacked Borrows rejects the program earlier, where `&mut y` pops the
//! raw pointer.
#![feature(c_variadic)]

static mut ALIAS: *mut u8 = std::ptr::null_mut();

#[inline(never)]
pub unsafe extern "C" fn vfn(_n: usize, _args: ...) {
    unsafe { *ALIAS = 2 };
}

#[kani::proof]
fn sb_only_fn_ptr_variadic_vararg_mut_ref() {
    let f: unsafe extern "C" fn(usize, ...) = vfn;
    let mut y = 0u8;
    unsafe { ALIAS = &raw mut y };
    unsafe { f(1, &mut y) };
    y += 1;
    assert!(y == 3);
}
