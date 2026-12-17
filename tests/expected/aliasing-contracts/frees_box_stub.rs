// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! The stub drops the `Box`, so the caller's write through the raw pointer is a use after free.

#[kani::footprint(frees(b))]
fn consume(b: Box<u8>) {
    drop(b)
}

#[kani::proof_for_contract(consume)]
fn check_consume() {
    consume(Box::new(kani::any()));
}

#[kani::proof]
#[kani::stub_verified(consume)]
fn caller() {
    let raw = Box::into_raw(Box::new(0u8));
    consume(unsafe { Box::from_raw(raw) });
    unsafe { *raw = 1 };
}
