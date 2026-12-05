// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts

//! This crate is named `alloc`, like `core` is when verify-rust-std compiles it with Kani, so
//! `boom` is a candidate for the checks' panic shortcut. In the check of `target`'s contract, its
//! `panics_only_if` clause permits the panic, which then ends the path without a failed property,
//! so the checks must instrument `boom`: the write goes through a pointer derived from a shared
//! reference.

#![allow(invalid_reference_casting)]

fn boom(p: *mut u8) -> ! {
    unsafe { *p = 1 };
    core::panic!()
}

#[kani::panics_only_if(true)]
fn target(_n: u8) {
    let x = 0u8;
    let r = &x;
    boom(r as *const u8 as *mut u8)
}

#[kani::proof_for_contract(target)]
fn ub_panic_shortcut_panics_only_if() {
    target(kani::any());
}
