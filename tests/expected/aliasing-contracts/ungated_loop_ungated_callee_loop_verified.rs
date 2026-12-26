// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, the stub of a footprint whose function calls a function with a loop with
//! a contract passes its gate: the proof runs the callee's loop through its abstraction, which the
//! loop theorems cover as one in the function's own body. Both harnesses verify (Miri: no
//! undefined behavior).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

fn count_nonzero(s: &[u8]) -> u8 {
    let mut n: u8 = 0;
    let mut i: usize = 0;
    let len = s.len();
    #[kani::loop_invariant(i <= len)]
    while i < len {
        if s[i] != 0 {
            n = n.wrapping_add(1);
        }
        i += 1;
    }
    n
}

#[kani::footprint(rd(s))]
fn nonzero(s: &[u8]) -> u8 {
    count_nonzero(s)
}

#[kani::proof_for_contract(nonzero)]
#[kani::pointer_harness(2)]
fn check_nonzero() {
    let b: [u8; 2] = kani::any();
    let _ = nonzero(&b);
}

#[kani::proof]
#[kani::stub_verified(nonzero)]
fn caller() {
    let a = [0u8, 3u8];
    let r = &a;
    let _n = nonzero(&a);
    let _w = r[1];
}
