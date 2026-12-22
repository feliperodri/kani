// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of the drop stores: the dropped local's function pointer is a real one, into a
//! function, which the escape bit skips; the caller verifies. Miri: no undefined behavior.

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

fn noop() {}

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
        let _d = D { h: noop };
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
