// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! Two raw pointers into one array, within the generated proof's window, and `h: &usize` that
//! refers to the bytes of a stored pointer equal to `q`, which no proof's run stores there. The
//! caller stores `q` in memory before the call: the escape bit keeps the gate closed (GATED).
//! Miri: the write through `p` disables `s`, and reading `s` is undefined behavior.

#[cfg_attr(kani, kani::footprint(rd(p), rd(q)))]
unsafe fn f(p: *mut u8, q: *const u8, h: &usize) -> u8 {
    if q == unsafe { *(h as *const usize as *const *const u8) } {
        unsafe { *p = 9 };
    }
    unsafe { *p ^ *q }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(2)]
fn check_f() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    let c: u8 = kani::any();
    let cell: *const u8 = &raw const b;
    let h: &usize = unsafe { &*(&raw const cell as *const usize) };
    let _ = unsafe { f(&raw mut a, &raw const c, h) };
}

fn caller_body() {
    let mut x = [0u8; 2];
    let px = &raw mut x as *mut u8;
    let s: &u8 = unsafe { &*px };
    let q = unsafe { px.add(1) } as *const u8;
    let cell: *const u8 = q;
    let h: &usize = unsafe { &*(&raw const cell as *const usize) };
    let _ = unsafe { f(px, q, h) };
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
