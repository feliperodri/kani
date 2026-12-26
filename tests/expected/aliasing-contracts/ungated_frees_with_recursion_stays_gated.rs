// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A `frees` item with recursion: the ungated mode keeps the stub's gate, since no stub theorem
//! covers the two together. Without the recursion, the caller verifies (`ungated_frees_verified`). Miri:
//! no undefined behavior.

#[cfg_attr(kani, kani::footprint(frees(b)))]
#[cfg_attr(kani, kani::requires(n <= 1))]
#[cfg_attr(kani, kani::recursion)]
fn consume(b: Box<u8>, n: u8) {
    if n > 0 { consume(b, n - 1) } else { drop(b) }
}

#[cfg(kani)]
#[kani::proof_for_contract(consume)]
#[kani::pointer_harness(1)]
fn check_consume() {
    consume(Box::new(kani::any()), kani::any());
}

fn caller_body() {
    let mut y = 0u8;
    let py = &raw mut y;
    let s: &u8 = unsafe { &*py };
    consume(Box::new(1u8), 1);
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
