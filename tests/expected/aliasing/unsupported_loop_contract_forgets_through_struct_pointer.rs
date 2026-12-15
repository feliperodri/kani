// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract that writes an element of an array field of a local struct, which makes
//! CBMC havoc the whole struct, and stores a pointer through the struct's other field into an
//! object in memory. The head forgets the tags stored in that object, found from the field where
//! the loop starts (where the head finds it, CBMC havocked it): the read through the stored
//! pointer after the loop cannot be checked.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

struct H {
    q: *const u8,
    n: u8,
}

struct S {
    k: [u8; 2],
    p: *mut H,
}

#[kani::proof]
fn unsupported_loop_contract_forgets_through_struct_pointer() {
    let x: u8 = 1;
    let y: u8 = 1;
    let mut h = H { q: &raw const x, n: 0 };
    let ph = &raw mut h;
    let mut s = S { k: [0; 2], p: ph };
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2 && s.p == ph
        && unsafe { (*ph).q == &raw const x || (*ph).q == &raw const y })]
    while i < 2 {
        s.k[i] = 1;
        unsafe { (*s.p).q = &raw const y };
        i += 1;
    }
    let v = unsafe { *(*s.p).q };
    assert!(v == 1);
}
