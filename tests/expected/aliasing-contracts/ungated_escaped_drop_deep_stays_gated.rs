// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! As `ungated_escaped_drop_fn_ptr_stays_gated`, with the pointer nested in ten single-field
//! structs, past the paths' depth: the dropped value's type is incomplete, and its drop store sets
//! the escape bit as unknown (GATED). Miri: reading `s` is undefined behavior.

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

#[repr(transparent)]
struct N1(*mut u8);
#[repr(transparent)]
struct N2(N1);
#[repr(transparent)]
struct N3(N2);
#[repr(transparent)]
struct N4(N3);
#[repr(transparent)]
struct N5(N4);
#[repr(transparent)]
struct N6(N5);
#[repr(transparent)]
struct N7(N6);
#[repr(transparent)]
struct N8(N7);
#[repr(transparent)]
struct N9(N8);
#[repr(transparent)]
struct D(N9);

impl Drop for D {
    fn drop(&mut self) {
        let _ = unsafe { f(self as *const D as *const usize) };
    }
}

fn caller_body() {
    let s: &u8 = unsafe { &*(&raw const Y) };
    {
        let p = &raw mut Y;
        let _d = D(N9(N8(N7(N6(N5(N4(N3(N2(N1(p))))))))));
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
