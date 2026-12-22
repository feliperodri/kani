// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A reference whose type holds no pointer, `h: &usize`, refers to the bytes of a stored pointer.
//! The body loads it through a cast and writes only where it equals `p`, which no proof's run
//! has. The caller stores `p` in memory before the call: the escape bit keeps the gate closed
//! (GATED). Miri: the write through `p` disables `s`, and reading `s` is undefined behavior.

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn f(p: *mut u8, h: &usize) -> u8 {
    if p as *const u8 == unsafe { *(h as *const usize as *const *const u8) } {
        unsafe { *p = 9 };
    }
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    let cell: *const u8 = &raw const b;
    let h: &usize = unsafe { &*(&raw const cell as *const usize) };
    let _ = unsafe { f(&raw mut a, h) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let cell: *const u8 = px;
    let h: &usize = unsafe { &*(&raw const cell as *const usize) };
    let _ = unsafe { f(px, h) };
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
