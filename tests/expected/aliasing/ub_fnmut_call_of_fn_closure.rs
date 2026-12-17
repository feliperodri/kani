// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! An `Fn` closure called through `FnMut::call_mut`: rustc calls the closure's body, which takes
//! `&Self`, with the caller's `&mut Self`. Miri retags that argument at the caller's type first,
//! a protected mutable reborrow, then at the body's type. The closure writes its `Cell` through
//! its `&Self`, which makes the protected `&mut` tag active, so reading the closure's bytes
//! through the root while the closure runs is undefined behavior.

use std::cell::Cell;

static mut ALIAS: *const u8 = std::ptr::null();

#[inline(never)]
fn go<F: FnMut()>(q: *mut F) {
    unsafe { (*q)() }
}

#[inline(never)]
fn probe<F: Fn()>(mut c: F) {
    let base: *mut F = &raw mut c;
    unsafe { ALIAS = base as *const u8 };
    go(base);
}

#[cfg_attr(kani, kani::proof)]
fn ub_fnmut_call_of_fn_closure() {
    let cell = Cell::new(0u8);
    probe(move || {
        cell.set(1);
        let _v = unsafe { std::ptr::read(ALIAS) };
    });
}

fn main() {
    ub_fnmut_call_of_fn_closure()
}
