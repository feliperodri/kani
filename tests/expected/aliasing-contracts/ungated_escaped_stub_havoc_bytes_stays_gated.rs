// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! As `ungated_escaped_stub_havoc_arg_stays_gated`, with a `[u8; 8]` target written and read
//! unaligned: the havoc's bytes keep provenance whatever the target's type (GATED). Miri: the write
//! disables `s`, and reading `s` is undefined behavior.

#[cfg_attr(kani, kani::footprint(wr(slot)))]
#[cfg_attr(kani, kani::modifies(slot))]
unsafe fn g(slot: *mut [u8; 8], x: *mut u8) {
    unsafe { (slot as *mut *mut u8).write_unaligned(x) };
}

#[cfg_attr(kani, kani::footprint(rd(pp), rd(q)))]
unsafe fn f(pp: *const [u8; 8], q: *mut u8) -> u8 {
    let loaded = unsafe { (pp as *const *mut u8).read_unaligned() };
    if loaded == q {
        unsafe { *loaded = 9 };
    }
    unsafe { *q }
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(1)]
fn check_g() {
    let mut w: [u8; 8] = kani::any();
    let mut a: u8 = kani::any();
    unsafe { g(&raw mut w, &raw mut a) };
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(4)]
fn check_f() {
    let b: u8 = kani::any();
    let cell: *const u8 = &raw const b;
    let mut a: u8 = kani::any();
    let _ = unsafe { f(&raw const cell as *const [u8; 8], &raw mut a) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let mut slot = [0u8; 8];
    unsafe { g(&raw mut slot, px) };
    let _ = unsafe { f(&raw const slot, px) };
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(g)]
#[kani::stub_verified(f)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
