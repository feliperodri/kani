// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A keep and a static source in one footprint, a pair a theorem covers (`theorem_stub_sound_k_r`)
//! and so on the allowlist of the combinations: the stub passes its gate. The caller writes
//! through the kept pointer: both harnesses verify. Miri: no undefined behavior.

static mut N: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(static N), rd(p), returns(keep_mut(p))))]
#[cfg_attr(kani, kani::ensures(|q: &*mut u8| *q == p))]
unsafe fn handle(p: *mut u8) -> *mut u8 {
    let _n = unsafe { N };
    let k: &mut u8 = unsafe { &mut *p };
    k as *mut u8
}

#[cfg(kani)]
#[kani::proof_for_contract(handle)]
#[kani::pointer_harness(1)]
fn check_handle() {
    let mut x: u8 = kani::any();
    let _ = unsafe { handle(&raw mut x) };
}

fn caller_body() {
    unsafe { N = 3 };
    let mut x = 0u8;
    let p = &raw mut x;
    let k = unsafe { handle(p) };
    unsafe { *k = 2 };
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(handle)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
