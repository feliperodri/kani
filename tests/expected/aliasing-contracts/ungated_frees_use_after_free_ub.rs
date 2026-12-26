// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A `frees` item out of the gate: the stub frees the caller's `Box`, and the caller's write
//! through a copy of its pointer after the call is a use after free, which Kani reports. Miri: the
//! write is undefined behavior.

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
    let raw = Box::into_raw(Box::new(0u8));
    consume(unsafe { Box::from_raw(raw) });
    unsafe { *raw = 1 };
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
