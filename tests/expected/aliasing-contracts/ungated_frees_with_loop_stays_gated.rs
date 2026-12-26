// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options -Z loop-contracts --cbmc-args --object-bits 12

//! A `frees` item with a loop with a contract in its body: the ungated mode keeps the stub's gate,
//! since no stub theorem covers the two together. Without the loop, the caller verifies
//! (`ungated_frees_verified`). Miri: no undefined behavior.

#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

/// A loop with a contract, in a function that the footprint's function calls.
fn spin(n: u8) -> u8 {
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n))]
    #[cfg_attr(kani, kani::loop_modifies(&i))]
    while i < n {
        i += 1;
    }
    i
}

#[cfg_attr(kani, kani::footprint(frees(b)))]
fn consume(b: Box<u8>) {
    let _ = spin(2);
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
