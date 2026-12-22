// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A coroutine that captured a value whose `Drop` impl calls the stub with its own address, the
//! value holding a pointer into `Y` as a function pointer, is dropped before it runs. A coroutine's
//! type is incomplete for the escape bit's walk, so its drop store sets the bit as unknown (GATED).
//! Miri: reading `s` is undefined behavior.

#![feature(coroutines, coroutine_trait, stmt_expr_attributes)]

use std::ops::Coroutine;

static mut Y: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(pp)))]
unsafe fn f(pp: *const usize) -> u8 {
    let loaded = unsafe { *(pp as *const *mut u8) };
    if loaded == &raw mut Y {
        unsafe { *loaded = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(4)]
fn check_f() {
    let b: u8 = kani::any();
    let cell: *const u8 = &raw const b;
    let _ = unsafe { f(&raw const cell as *const usize) };
}

struct D {
    h: fn(),
}

impl Drop for D {
    fn drop(&mut self) {
        let _ = unsafe { f(self as *const D as *const usize) };
    }
}

fn make() -> impl Coroutine<(), Yield = (), Return = ()> {
    let d = D { h: unsafe { std::mem::transmute::<*mut u8, fn()>(&raw mut Y) } };
    #[coroutine]
    move || {
        let _keep = &d;
        yield;
    }
}

fn caller_body() {
    let s: &u8 = unsafe { &*(&raw const Y) };
    {
        let _co = make();
    }
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
