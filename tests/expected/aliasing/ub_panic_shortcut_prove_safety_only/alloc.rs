// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z unstable-options --prove-safety-only

//! This crate is named `alloc`, like `core` is when verify-rust-std compiles it with Kani, so
//! `boom` is a candidate for the checks' panic shortcut. `--prove-safety-only` compiles its panic
//! to an assumption, so no execution that enters it reaches a failed property, and the checks must
//! instrument it: the write goes through a pointer derived from a shared reference.

#![allow(invalid_reference_casting)]

fn boom(p: *mut u8) -> ! {
    unsafe { *p = 1 };
    core::panic!()
}

#[kani::proof]
fn ub_panic_shortcut_prove_safety_only() {
    let x = 0u8;
    let r = &x;
    boom(r as *const u8 as *mut u8)
}
