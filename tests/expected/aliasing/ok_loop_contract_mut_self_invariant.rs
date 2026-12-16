// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract in a method on `&mut self`, whose invariant reads through `self`. The
//! invariant's closure borrows `self`, so the reference is in memory, and each access of the loop
//! loads its tag from there. The loop does not change `self`: the tag it loads is the one stored
//! where the loop starts, a root of the loop, and the head keeps the permissions of `self` and of
//! the references it was derived from.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

const N: usize = 4;

struct Digits {
    d: [u8; N],
}

impl Digits {
    /// Shift the digits one place to the right, dropping the last one.
    fn shift_right(&mut self) {
        let mut i = N - 1;
        #[kani::loop_invariant(i < N && self.d[0] <= 9 && self.d[1] <= 9 && self.d[2] <= 9 && self.d[3] <= 9)]
        while i > 0 {
            self.d[i] = self.d[i - 1];
            i -= 1;
        }
        self.d[0] = 0;
    }
}

#[kani::proof]
fn ok_loop_contract_mut_self_invariant() {
    let mut x = Digits { d: kani::any() };
    kani::assume(x.d[0] <= 9 && x.d[1] <= 9 && x.d[2] <= 9 && x.d[3] <= 9);
    x.shift_right();
    let k: usize = kani::any_where(|k: &usize| *k < N);
    assert!(x.d[0] == 0 && x.d[k] <= 9);
}
