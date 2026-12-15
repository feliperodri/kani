// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract that writes one field of a struct in memory, whose other field holds
//! a reference stored before the loop. CBMC havocs the whole struct at the loop head, so the head
//! forgets the tags stored in it: the read through the reference after the loop cannot be checked.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

struct H<'a> {
    p: &'a [u8],
    k: u8,
}

#[kani::proof]
fn unsupported_loop_contract_forgets_written_object() {
    let a: [u8; 4] = [1, 2, 3, 4];
    let mut h = H { p: &a[..], k: 0 };
    let ph = &raw mut h;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2 && unsafe { (&*ph).p.as_ptr() == a.as_ptr() && (&*ph).p.len() == 4 })]
    while i < 2 {
        unsafe { (*ph).k = i };
        i += 1;
    }
    let first = unsafe { (&*ph).p[0] };
    assert!(first == 1);
}
