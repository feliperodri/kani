// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `ub_in_place_box_dyn_fnonce_env_read_cell` with a write: the closure's heap environment is
//! passed in place and protected while the closure runs, so writing it through a pointer taken
//! before the call is undefined behavior.

use std::cell::Cell;

#[cfg_attr(kani, kani::proof)]
fn ub_in_place_box_dyn_fnonce_env_write() {
    let slot: Cell<*const u8> = Cell::new(std::ptr::null());
    let sref: &Cell<*const u8> = &slot;
    let x: u64 = 7;
    let c = move || {
        let p = sref.get();
        unsafe { *(p as *mut u8) = 1 };
        let v = 0u8;
        assert!(x == 7);
        let _ = v;
    };
    let b: Box<dyn FnOnce()> = Box::new(c);
    let raw: *mut dyn FnOnce() = Box::into_raw(b);
    slot.set(raw as *const u8);
    let b2: Box<dyn FnOnce()> = unsafe { Box::from_raw(raw) };
    b2();
}

fn main() {
    ub_in_place_box_dyn_fnonce_env_write()
}
