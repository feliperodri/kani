// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z function-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A plain contract proof, without footprints, whose body uses its arguments by copy in a loop with
//! a contract (`let w = v;`), so that the contract's modifies wrapper captures them whole through
//! shared references, and the loop's roots read them through those captures. In `check_ub` the raw
//! pointer `p` writes the byte that the protected shared reference `v` covers, inside the loop
//! (Miri: undefined behavior), which the proof reports; in `check_ok` it points elsewhere, and the
//! proof verifies (Miri: no undefined behavior).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::requires(true)]
#[kani::modifies(p)]
pub fn scan(v: &[u8; 2], p: *mut u8) -> u8 {
    let mut acc = 0u8;
    let mut i = 0usize;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &acc, p)]
    while i < 2 {
        let w = v;
        let q = p;
        acc ^= w[i];
        unsafe { *q = acc };
        i += 1;
    }
    acc
}

#[kani::proof_for_contract(scan)]
fn check_ub() {
    let mut a: [u8; 2] = kani::any();
    let p = &raw mut a;
    let v: &[u8; 2] = unsafe { &*p };
    let _ = scan(v, p as *mut u8);
}

#[kani::proof_for_contract(scan)]
fn check_ok() {
    let a: [u8; 2] = kani::any();
    let mut b: u8 = kani::any();
    let _ = scan(&a, &raw mut b);
}
