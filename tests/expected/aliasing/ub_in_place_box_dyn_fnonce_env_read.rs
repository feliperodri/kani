// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Calling a `Box<dyn FnOnce()>` moves the closure's environment out of the box: std's
//! `call_once(*self, args)` is an unsized move, and the vtable shim passes `*self` to the closure
//! in place. Miri protects a place passed in place while the callee runs (a strong protector,
//! Active after Miri's write of the place), so the closure's read of its own environment through a
//! pointer taken before the call is undefined behavior.

static mut P: *const u8 = core::ptr::null();

#[cfg_attr(kani, kani::proof)]
fn ub_in_place_box_dyn_fnonce_env_read() {
    let x: u64 = 7;
    let c = move || {
        let v = unsafe { *P };
        assert!(x == 7);
        let _ = v;
    };
    let b: Box<dyn FnOnce()> = Box::new(c);
    let raw: *mut dyn FnOnce() = Box::into_raw(b);
    unsafe { P = raw as *const u8 };
    let b2: Box<dyn FnOnce()> = unsafe { Box::from_raw(raw) };
    b2();
}

fn main() {
    ub_in_place_box_dyn_fnonce_env_read()
}
