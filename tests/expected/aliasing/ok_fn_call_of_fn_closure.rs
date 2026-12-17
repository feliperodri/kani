// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control for `ub_fnmut_call_of_fn_closure`: the same `Fn` closure called through `Fn::call`,
//! with a `&Self` as the body declares, so Miri retags its argument only as a shared reference,
//! whose `Cell` byte takes foreign accesses: the read through the closure's root while it runs
//! is fine, and the checks verify the program.

use std::cell::Cell;

static mut ALIAS: *const u8 = std::ptr::null();

#[inline(never)]
fn go<F: Fn()>(q: *const F) {
    unsafe { (*q)() }
}

#[inline(never)]
fn probe<F: Fn()>(mut c: F) {
    let base: *mut F = &raw mut c;
    unsafe { ALIAS = base as *const u8 };
    go(base);
}

#[cfg_attr(kani, kani::proof)]
fn ok_fn_call_of_fn_closure() {
    let cell = Cell::new(0u8);
    probe(move || {
        cell.set(1);
        let _v = unsafe { std::ptr::read(ALIAS) };
    });
}

fn main() {
    ok_fn_call_of_fn_closure()
}
