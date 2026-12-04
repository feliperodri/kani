// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts
//! Kani prepares each harness's model separately (goto-cc specialization, then goto-instrument's
//! contract instrumentation) right before it runs CBMC on it. With two contract harnesses and a
//! plain harness in one crate, every harness gets its own prepared model and is verified, with
//! the aliasing checks of the function under contract.

#[kani::requires(*x < 100)]
#[kani::ensures(|r| *r == *x)]
#[kani::modifies(x)]
fn bump(x: &mut u32) -> u32 {
    *x += 1;
    let r = &*x;
    *r
}

// A reborrow of one field, then a shared reborrow of the other one: no conflict.
#[kani::requires(pair.0 < 100)]
#[kani::ensures(|r| *r == pair.0)]
#[kani::modifies(&pair.0)]
fn bump_first(pair: &mut (u8, u8)) -> u8 {
    let a = &mut pair.0;
    *a += 1;
    let b = &pair.1;
    let _ = *b;
    pair.0
}

#[kani::proof_for_contract(bump)]
fn check_bump() {
    let mut v: u32 = kani::any();
    bump(&mut v);
}

#[kani::proof_for_contract(bump_first)]
fn check_bump_first() {
    let mut pair: (u8, u8) = (kani::any(), kani::any());
    bump_first(&mut pair);
}

#[kani::proof]
fn check_plain() {
    let mut x = 1u32;
    let r = &mut x;
    *r += 1;
    assert!(x == 2);
}
