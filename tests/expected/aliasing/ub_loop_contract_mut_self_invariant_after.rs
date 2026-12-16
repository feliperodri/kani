// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! As `ok_loop_contract_mut_self_invariant`, with a pointer from a shared reference to one digit,
//! created before the loop. The loop writes that digit through `self`, which invalidates the
//! shared reference: the read through the pointer after the loop is undefined behavior.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

const N: usize = 4;

struct Digits {
    d: [u8; N],
}

impl Digits {
    fn shift_right(&mut self) -> u8 {
        let second = &self.d[1] as *const u8;
        let mut i = N - 1;
        #[kani::loop_invariant(i < N && self.d[0] <= 9 && self.d[1] <= 9 && self.d[2] <= 9 && self.d[3] <= 9)]
        while i > 0 {
            self.d[i] = self.d[i - 1];
            i -= 1;
        }
        self.d[0] = 0;
        unsafe { *second }
    }
}

#[kani::proof]
fn ub_loop_contract_mut_self_invariant_after() {
    let mut x = Digits { d: kani::any() };
    kani::assume(x.d[0] <= 9 && x.d[1] <= 9 && x.d[2] <= 9 && x.d[3] <= 9);
    let second = x.shift_right();
    assert!(second <= 9);
}
