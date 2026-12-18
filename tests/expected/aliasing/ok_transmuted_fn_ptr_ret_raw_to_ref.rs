// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function that returns `*mut u8`, called through a function pointer transmuted to
//! `fn() -> &'static mut u8`: the caller writes through the returned reference, then through
//! the root. The reference is not used after the root's write.

static mut X: u8 = 0;

#[inline(never)]
fn get() -> *mut u8 {
    #[allow(unused_unsafe)]
    unsafe {
        &raw mut X
    }
}

#[kani::proof]
fn ok_transmuted_fn_ptr_ret_raw_to_ref() {
    let f: fn() -> &'static mut u8 = unsafe { std::mem::transmute(get as fn() -> *mut u8) };
    let r = f();
    *r = 2;
    unsafe { *(&raw mut X) = 1 };
    assert!(unsafe { *(&raw const X) } == 1);
}
