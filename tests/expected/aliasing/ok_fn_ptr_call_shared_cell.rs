// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control for `ub_transmuted_fn_ptr_mut_to_shared`: the same callee called through a function
//! pointer of its own type, `fn(&Cell<u8>)`. Miri retags the argument only as a shared reference,
//! whose `Cell` byte takes foreign accesses, so the read through the root while the callee runs
//! is fine. The checks retag at the pointer's type and again at the callee's, and verify the
//! program.

use std::cell::Cell;

static mut ALIAS: *const u8 = std::ptr::null();

#[inline(never)]
fn callee(c: &Cell<u8>) {
    c.set(1);
    let _v = unsafe { std::ptr::read(ALIAS) };
}

#[cfg_attr(kani, kani::proof)]
fn ok_fn_ptr_call_shared_cell() {
    let f: fn(&Cell<u8>) = callee;
    let x = Cell::new(0u8);
    unsafe { ALIAS = &raw const x as *const u8 };
    f(&x);
    assert!(x.get() == 1);
}

fn main() {
    ok_fn_ptr_call_shared_cell()
}
