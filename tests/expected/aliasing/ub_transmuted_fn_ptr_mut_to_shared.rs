// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function that takes `&Cell<u8>`, called through a function pointer transmuted to
//! `fn(&mut Cell<u8>)`: Miri retags the argument at the caller's type, a protected mutable
//! reference, then at the callee's. The callee writes the cell, which makes the protected
//! `&mut` tag active, so reading the byte through its root while the callee runs is undefined
//! behavior.

use std::cell::Cell;

static mut ALIAS: *const u8 = std::ptr::null();

#[inline(never)]
fn callee(c: &Cell<u8>) {
    c.set(1);
    let _v = unsafe { std::ptr::read(ALIAS) };
}

#[cfg_attr(kani, kani::proof)]
fn ub_transmuted_fn_ptr_mut_to_shared() {
    let f: fn(&mut Cell<u8>) = unsafe { std::mem::transmute(callee as fn(&Cell<u8>)) };
    let mut x = Cell::new(0u8);
    unsafe { ALIAS = &raw const x as *const u8 };
    f(&mut x);
}

fn main() {
    ub_transmuted_fn_ptr_mut_to_shared()
}
