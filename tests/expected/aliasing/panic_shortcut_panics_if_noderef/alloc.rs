// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts

//! The control of `panic_shortcut_panics_if_ub` where the pointer derived from a shared reference
//! is never dereferenced: instrumenting `boom` must not report anything, and the contract permits
//! the panic.

fn boom(_p: *mut u8) -> ! {
    core::panic!()
}

#[kani::panics_if(true)]
fn target(_n: u8) {
    let x = 0u8;
    let r = &x;
    boom(r as *const u8 as *mut u8)
}

#[kani::proof_for_contract(target)]
fn ok_panic_shortcut_panics_if_noderef() {
    target(kani::any());
}
