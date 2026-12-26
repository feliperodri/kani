// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options -Z loop-contracts --cbmc-args --object-bits 12

//! A `frees` item with a loop with a contract whose invariant has a `kani::alias` predicate: the
//! ungated mode keeps the stub's gate, since no stub theorem covers the two together. Without the
//! loop, the caller verifies (`ungated_frees_verified`). Miri: no undefined behavior.

#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

/// A loop with a contract whose invariant has a `kani::alias` predicate, in a function that the
/// footprint's function calls.
fn spin(r: &u8, n: u8) -> u8 {
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n && kani::alias::usable_rd(&r)))]
    #[cfg_attr(kani, kani::loop_modifies(&i))]
    while i < n {
        i += 1;
    }
    *r
}

#[cfg_attr(kani, kani::footprint(frees(b), rd(p)))]
unsafe fn consume(b: Box<u8>, p: *mut u8) {
    let _ = spin(unsafe { &*p }, 2);
    drop(b)
}

#[cfg(kani)]
#[kani::proof_for_contract(consume)]
#[kani::pointer_harness(1)]
fn check_consume() {
    let mut a: u8 = kani::any();
    unsafe { consume(Box::new(kani::any()), &raw mut a) };
}

fn caller_body() {
    let mut y = 0u8;
    let py = &raw mut y;
    unsafe { consume(Box::new(1u8), py) };
    let _v = unsafe { *py };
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
