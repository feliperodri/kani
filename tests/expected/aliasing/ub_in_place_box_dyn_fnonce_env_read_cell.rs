// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `ub_in_place_box_dyn_fnonce_env_read` without a static: the pointer to the closure's heap
//! environment reaches the closure through a `Cell` it captures by reference. The environment is
//! passed in place and protected while the closure runs, so reading it through the pointer is
//! undefined behavior.

use std::cell::Cell;

#[cfg_attr(kani, kani::proof)]
fn ub_in_place_box_dyn_fnonce_env_read_cell() {
    let slot: Cell<*const u8> = Cell::new(std::ptr::null());
    let sref: &Cell<*const u8> = &slot;
    let x: u64 = 7;
    let c = move || {
        let p = sref.get();
        let v = unsafe { *p };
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
    ub_in_place_box_dyn_fnonce_env_read_cell()
}
