// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function that takes `*mut u8`, called through a function pointer transmuted to
//! `fn(&mut u8)`: Miri retags the argument at the caller's type, a mutable reference protected
//! while the callee runs, before passing it as the callee's raw pointer. The callee's write
//! through another pointer to the same byte is undefined behavior.

static mut ALIAS: *mut u8 = std::ptr::null_mut();

#[inline(never)]
fn callee(_p: *mut u8) {
    unsafe { *ALIAS = 2 };
}

#[cfg_attr(kani, kani::proof)]
fn ub_transmuted_fn_ptr_ref_to_raw() {
    let f: fn(&mut u8) = unsafe { std::mem::transmute(callee as fn(*mut u8)) };
    let mut x = 0u8;
    unsafe { ALIAS = &raw mut x };
    f(&mut x);
}

fn main() {
    ub_transmuted_fn_ptr_ref_to_raw()
}
