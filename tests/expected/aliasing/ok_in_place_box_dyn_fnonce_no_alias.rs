// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The same `Box<dyn FnOnce()>` call as `ub_in_place_box_dyn_fnonce_env_read_cell` (the closure's
//! environment is passed in place and protected while it runs), but nothing accesses the
//! environment through another pointer during the call: the pointer is only compared.

use std::cell::Cell;

#[cfg_attr(kani, kani::proof)]
fn ok_in_place_box_dyn_fnonce_no_alias() {
    let slot: Cell<*const u8> = Cell::new(std::ptr::null());
    let sref: &Cell<*const u8> = &slot;
    let x: u64 = 7;
    let c = move || {
        let p = sref.get();
        assert!(x == 7);
        assert!(!p.is_null());
    };
    let b: Box<dyn FnOnce()> = Box::new(c);
    let raw: *mut dyn FnOnce() = Box::into_raw(b);
    slot.set(raw as *const u8);
    let b2: Box<dyn FnOnce()> = unsafe { Box::from_raw(raw) };
    b2();
}

fn main() {
    ok_in_place_box_dyn_fnonce_no_alias()
}
