// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract calls a helper that builds an iterator in its own frame, from a pointer
//! the loop passes, and advances it with a `next(&mut self)` that loads the pointer and writes it
//! back: the helper writes only its own local, so the pointer it is passed is no write root and
//! the root tag, which stands for what the helper loads, only reads. The loop's reads through a
//! shared reference verify.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
use std::ptr::NonNull;
struct Iter {
    ptr: NonNull<u8>,
}
impl Iter {
    #[inline(never)]
    fn next(&mut self) -> u8 {
        let b = unsafe { self.ptr.read() };
        self.ptr = unsafe { self.ptr.add(1) };
        b
    }
}
#[inline(never)]
fn step(first: NonNull<u8>, i: usize) -> u8 {
    let mut it = Iter { ptr: unsafe { first.add(i) } };
    it.next()
}
fn walk(all: &[u8; 4], content: &[u8]) {
    let first = NonNull::from(all).cast::<u8>();
    let n = content.len();
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= n)]
    while i < n {
        let b = step(first, i);
        if b != content[i] {
            panic!("byte");
        }
        i += 1;
    }
}
#[kani::proof]
fn ok_loop_contract_callee_writes_own_frame() {
    let a: [u8; 4] = [1, 2, 3, 4];
    walk(&a, &a[..3]);
}
