// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract that calls a function which only reads, through a slice it loads from
//! the reference it is passed. A reference to the same array, stored in memory before the loop,
//! is read after it. No function the loop runs writes memory, so the reference the loop passes and
//! the root tag are roots that only read, and the head keeps the stored reference valid; the loop
//! writes none of the memory the references are stored in, so it also keeps their tags.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn peek(v: &&[u8], i: usize) -> u8 {
    (*v)[i]
}

#[kani::proof]
fn ok_loop_contract_reading_callee() {
    let a: [u8; 4] = [1, 2, 3, 4];
    let content: &[u8] = &a[..];
    let r: &&[u8] = &content;
    let c2: &[u8] = &a[..];
    let n = 4;
    let mut i = 0;
    let mut s: u8 = 0;
    #[kani::loop_invariant(i <= n)]
    while i < n {
        s = s.wrapping_add(peek(&c2, i));
        i += 1;
    }
    let _ = s;
    assert!((*r)[0] == 1);
}
