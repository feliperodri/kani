// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A local whose only pointer is a function pointer (a data pointer into the global `Y`,
//! transmuted) is dropped without its address being taken; its `Drop` impl passes the local's
//! address to the stub, whose body loads the word and writes `Y` through it. The drop store runs
//! the escape bit's walk for every sized value in the ungated mode, function pointers included
//! (GATED). Miri: the write disables `s`, and reading `s` is undefined behavior.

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

fn caller_body() {
    let s: &u8 = unsafe { &*(&raw const Y) };
    {
        let h: fn() = unsafe { std::mem::transmute::<*mut u8, fn()>(&raw mut Y) };
        let _d = D { h };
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
