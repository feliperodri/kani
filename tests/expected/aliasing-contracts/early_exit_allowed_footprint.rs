// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! Control flow that stays inside the clauses of a function with a footprint. The contract macros
//! reject a `?` or `return` that would leave a clause, but not one inside a closure of the clause,
//! such as the closure of a postcondition. They cannot see a `return` that a macro expands to: the
//! preconditions, the `old` values and the footprint's conditions and ranges are evaluated in
//! closures of their own, where it only ends the clause, with its value. The stub and the proof
//! evaluate the clauses alike, so the proof and the caller that uses the stub are both verified.
//! The proof is a generated pointer harness, which the ungated mode requires.

macro_rules! true_if {
    ($c:expr) => {{
        if $c {
            return true;
        }
        false
    }};
}

macro_rules! one_if {
    ($c:expr) => {{
        if $c {
            return 1;
        }
        1
    }};
}

#[kani::requires((|| { if c { return true; } true })())]
#[kani::requires(true_if!(c) || !c)]
#[kani::footprint(if true_if!(c) { wr(p) } else { wr(p[0..one_if!(c)]) })]
#[kani::modifies(p)]
#[kani::ensures(|r: &u8| { if *r == 1 { return true; } false })]
#[kani::ensures(|_r: &u8| old(true_if!(c)) == c)]
unsafe fn f(p: *mut u8, c: bool) -> u8 {
    unsafe { *p = 9 };
    1
}

#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let _ = unsafe { f(&raw mut a, kani::any()) };
}

/// The stub assumes the postconditions, whose first returns `true` only for a result of 1.
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    let mut x = 0u8;
    let r = unsafe { f(&raw mut x, kani::any()) };
    assert!(r == 1);
}
