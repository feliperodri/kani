// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts

//! The control of `panic_shortcut_panics_if_ub`: the write goes through a pointer derived from a
//! mutable reference, which Tree Borrows allows, and the contract permits the panic.

fn boom(p: *mut u8) -> ! {
    unsafe { *p = 1 };
    core::panic!()
}

#[kani::panics_if(true)]
fn target(_n: u8) {
    let mut x = 0u8;
    boom(&mut x as *mut u8)
}

#[kani::proof_for_contract(target)]
fn ok_panic_shortcut_panics_if() {
    target(kani::any());
}
