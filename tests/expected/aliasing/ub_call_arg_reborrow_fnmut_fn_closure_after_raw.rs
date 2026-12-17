// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The other direction of `ub_call_arg_reborrow_fnmut_fn_closure_cell`: no invalid parent. `go` calls an `Fn` closure through
//! `FnMut::call_mut` on a raw pointer with the root tag. Miri gives the dropped reborrow `&mut F`
//! (ReservedIM on the cell byte) a tag between the root and the body's `&F` (Cell). The body
//! writes its cell (the reborrow becomes Active), reads the byte through the root (Frozen), and
//! writes again: Miri UB at the second `set` (child write to a Frozen tag).
//! The reborrow's type is not the body's parameter's, so it keeps its own tag. Miri also retags
//! the argument at the caller's type, `&mut F`, with a protector, below the reborrow: the read
//! freezes that tag too, and the second `set` is a child write to it as well, which the tag-table
//! monitor reports first.
use std::cell::Cell;

static mut ALIAS: *const u8 = std::ptr::null();

#[inline(never)]
fn go<F: FnMut()>(q: *mut F) {
    unsafe { (*q)() }
}

#[inline(never)]
fn run<F: Fn()>(mut c: F) {
    let base: *mut F = &raw mut c;
    unsafe { ALIAS = base as *const u8 };
    go(base);
}

#[kani::proof]
fn ub_call_arg_reborrow_fnmut_fn_closure_after_raw() {
    let cell = Cell::new(0u8);
    run(move || {
        cell.set(1);
        let _v = unsafe { std::ptr::read(ALIAS) };
        cell.set(2);
    });
}
