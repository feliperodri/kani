// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function that returns `*mut u8`, called through a function pointer transmuted to
//! `fn() -> &'static mut u8`: Miri copies the returned value into the caller's place at both
//! types, so the caller holds a new mutable reference below the raw pointer. A write through the
//! root disables that reference, and the write through it afterwards is undefined behavior.

static mut X: u8 = 0;

#[inline(never)]
fn get() -> *mut u8 {
    #[allow(unused_unsafe)]
    unsafe {
        &raw mut X
    }
}

#[kani::proof]
fn ub_transmuted_fn_ptr_ret_raw_to_ref() {
    let f: fn() -> &'static mut u8 = unsafe { std::mem::transmute(get as fn() -> *mut u8) };
    let r = f();
    unsafe { *(&raw mut X) = 1 };
    *r = 2;
}
