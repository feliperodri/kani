// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract whose `#[kani::loop_modifies]` clause names a struct in memory that holds
//! a reference stored before the loop. CBMC havocs the clause's targets at the head, so the head
//! forgets the tags stored in their objects, even where the loop writes nothing: the read through
//! the reference after the loop cannot be checked.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

struct H<'a> {
    p: &'a [u8],
    k: u8,
}

#[kani::proof]
fn unsupported_loop_contract_modifies_target_stored_tag() {
    let a: [u8; 4] = [1, 2, 3, 4];
    let mut h = H { p: &a[..], k: 0 };
    let ph = &raw mut h;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2 && unsafe { (&*ph).p.as_ptr() == a.as_ptr() && (&*ph).p.len() == 4 })]
    #[kani::loop_modifies(&i, ph)]
    while i < 2 {
        i += 1;
    }
    let _first = unsafe { (&*ph).p[0] };
}
