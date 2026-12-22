// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A pointer stored under a type that holds no pointer: `pp: *const usize` points to a stored
//! pointer, which the paths of the arguments do not list. The window is smaller than `pp`'s
//! pointee, so the generated proof never places `pp` in its buffer: the stored pointer is always
//! the harness's own, never `p`, and the body never writes. The caller stores `p` in memory
//! before the call: the escape bit keeps the gate closed (GATED). Miri: the write through `p`
//! disables `s`, and reading `s` is undefined behavior.

#[cfg_attr(kani, kani::footprint(rd(p), rd(pp)))]
unsafe fn f(p: *mut u8, pp: *const usize) -> u8 {
    if p as *const u8 == unsafe { *(pp as *const *const u8) } {
        unsafe { *p = 9 };
    }
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(4)]
fn check_f() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    let cell: *const u8 = &raw const b;
    let _ = unsafe { f(&raw mut a, &raw const cell as *const usize) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let cell: *const u8 = px;
    let _ = unsafe { f(px, &raw const cell as *const usize) };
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
