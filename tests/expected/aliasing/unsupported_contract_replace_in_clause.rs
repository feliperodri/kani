// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts -Z stubbing

//! A call that a function contract replaces fails as unsupported inside a contract clause too.
//! `dec`'s precondition calls `nonzero`, which the harness replaces by its contract, and Kani
//! checks that precondition where `caller` calls `dec`: the contract describes `nonzero`'s values,
//! not its reads, retags and protectors, so the checks cannot know how its body would change the
//! borrow state, and the harness fails as unsupported. `check_nonzero`, the proof of the contract,
//! verifies. Miri: no UB.

#[cfg_attr(kani, kani::requires(true))]
#[cfg_attr(kani, kani::ensures(|r: &bool| *r == (unsafe { *p } != 0)))]
unsafe fn nonzero(p: *const u8) -> bool {
    unsafe { *p != 0 }
}

#[cfg_attr(kani, kani::requires(unsafe { nonzero(p) }))]
#[cfg_attr(kani, kani::modifies(p))]
unsafe fn dec(p: *mut u8) {
    unsafe { *p -= 1 };
}

fn caller() {
    let mut x = 1u8;
    let p = &mut x as *mut u8;
    let a = unsafe { &mut *p };
    unsafe { dec(a) };
    assert_eq!(x, 0);
}

#[cfg(kani)]
#[kani::proof_for_contract(nonzero)]
fn check_nonzero() {
    let x: u8 = kani::any();
    unsafe { nonzero(&x as *const u8) };
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(nonzero)]
fn unsupported_contract_replace_in_clause() {
    caller();
}

fn main() {
    caller();
}
