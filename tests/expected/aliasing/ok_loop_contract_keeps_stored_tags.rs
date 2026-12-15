// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A reference stored in memory (a local whose address is taken) before a call to a function
//! whose loop has a contract, read back after the call. The loop writes only its counter, so
//! its head forgets only the tags stored in the counter, and the reference keeps its tag.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

fn count(len: usize) -> usize {
    let mut i = 0;
    #[kani::loop_invariant(i <= len)]
    while i < len {
        i += 1;
    }
    i
}

#[kani::proof]
fn ok_loop_contract_keeps_stored_tags() {
    let a: [u8; 4] = [1, 2, 3, 4];
    let content: &[u8] = &a[..];
    let n = count(content.len());
    let r: &&[u8] = &content;
    assert!(n == r.len());
    assert!((*r)[0] == 1);
}
