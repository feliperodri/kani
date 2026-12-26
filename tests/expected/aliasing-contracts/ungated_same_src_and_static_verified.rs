// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A `same(src)` keep and a static source in one footprint, a pair a theorem covers
//! (`theorem_stub_sound_k_r`, with `same(src)` as a `Cell`-kind keep), so on the allowlist of the
//! combinations, unlike a `same(ret...)` keep with a static source: the stub passes its gate. The
//! caller writes through the result, then through `p`: both harnesses verify. Miri: no undefined
//! behavior.

static mut N: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(static N), rd(p), returns(same(p))))]
#[cfg_attr(kani, kani::ensures(|q: &*mut u8| *q == p))]
unsafe fn pass(p: *mut u8) -> *mut u8 {
    let _n = unsafe { N };
    let _v = unsafe { *p };
    p
}

#[cfg(kani)]
#[kani::proof_for_contract(pass)]
#[kani::pointer_harness(1)]
fn check_pass() {
    let mut x: u8 = kani::any();
    let _ = unsafe { pass(&raw mut x) };
}

fn caller_body() {
    unsafe { N = 3 };
    let mut x = 0u8;
    let p = &raw mut x;
    let q = unsafe { pass(p) };
    unsafe { *q = 2 };
    unsafe { *p = 1 };
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(pass)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
