// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A `frees` item out of the gate: the stub frees the caller's `Box` (its release is no clause of
//! the stub), and the caller, which never uses it again, verifies. Miri: no undefined behavior.

#[cfg_attr(kani, kani::footprint(frees(b)))]
fn consume(b: Box<u8>) {
    drop(b)
}

#[cfg(kani)]
#[kani::proof_for_contract(consume)]
#[kani::pointer_harness(1)]
fn check_consume() {
    consume(Box::new(kani::any()));
}

fn caller_body() {
    let mut y = 0u8;
    let py = &raw mut y;
    let s: &u8 = unsafe { &*py };
    consume(Box::new(1u8));
    let _v = *s;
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
