// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract compares two `NonNull` pointers with `!=`, which takes their addresses and
//! stores their tags: no function the loop runs writes through a pointer it loads, so the stored
//! pointers are no write uses, and the loop's reads through the pointer it walks verify.
//! Watched-tag monitor only: with the tag-table monitor, the loop invariant's captures fail their
//! pointer checks in this harness.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

use std::ptr::NonNull;

#[inline(never)]
fn step(first: NonNull<u8>, i: usize) -> (u8, NonNull<u8>) {
    let p = unsafe { first.add(i) };
    let ret = unsafe { p.read() };
    (ret, unsafe { p.add(1) })
}

#[kani::proof]
fn ok_loop_contract_pointer_compare_in_body() {
    let a: [u8; 4] = [1, 2, 3, 4];
    let first: NonNull<u8> = NonNull::from(&a).cast();
    let n = 4;
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= n)]
    while i < n {
        let (b, after) = step(first, i);
        if b == 0 {
            panic!("byte");
        }
        if after != unsafe { first.add(i + 1) } {
            panic!("moves");
        }
        i += 1;
    }
}
