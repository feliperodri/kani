// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! As `ok_loop_contract_callee_writes_own_frame`, with a loop that also reads every byte through the
//! pointer it passes, and stops at a zero byte.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
use std::ptr::NonNull;
struct Iter {
    ptr: NonNull<u8>,
}
impl Iter {
    #[inline(never)]
    fn next(&mut self) -> Option<u8> {
        let b = unsafe { self.ptr.read() };
        if b == 0 {
            None
        } else {
            self.ptr = unsafe { self.ptr.add(1) };
            Some(b)
        }
    }
}
#[inline(never)]
fn step(first: NonNull<u8>, i: usize) -> (Option<u8>, NonNull<u8>) {
    let mut it = Iter { ptr: unsafe { first.add(i) } };
    let b = it.next();
    (b, it.ptr)
}
fn walk(with_nul: &[u8], n: usize) {
    let first = NonNull::from(with_nul).cast::<u8>();
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= n)]
    loop {
        let (b, _after) = step(first, i);
        match b {
            Some(b) => {
                if !(i < n && b == unsafe { first.add(i).read() }) {
                    panic!("byte");
                }
                i += 1;
            }
            None => {
                if i != n {
                    panic!("stops");
                }
                break;
            }
        }
    }
}
#[kani::proof]
fn ok_loop_contract_callee_iterator_rebuilt() {
    let s: [u8; 4] = [1, 2, 3, 0];
    walk(&s, 3);
}
