// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A `frees` item and a static source in one footprint, a pair a theorem covers
//! (`theorem_stub_sound_d_r`) and so on the allowlist of the combinations: the stub passes its
//! gate, and both harnesses verify. Miri: no undefined behavior.

static mut N: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(static N), frees(b)))]
fn consume(b: Box<u8>) -> u8 {
    let n = unsafe { N };
    drop(b);
    n
}

#[cfg(kani)]
#[kani::proof_for_contract(consume)]
#[kani::pointer_harness(1)]
fn check_consume() {
    let _ = consume(Box::new(kani::any()));
}

fn caller_body() {
    unsafe { N = 3 };
    let _ = consume(Box::new(0u8));
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(consume)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
