// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! As `ok_loop_contract_mut_self_invariant`, with a `#[kani::loop_modifies]` clause. CBMC havocs
//! the clause's targets at the head, which forgets the tags stored in their objects (the digits and
//! `i`) as well as in those the loop writes, but not the tag stored in `self`, which the loop's
//! accesses load.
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
        #[kani::loop_modifies(&i, &self.d)]
        while i > 0 {
            self.d[i] = self.d[i - 1];
            i -= 1;
        }
        self.d[0] = 0;
    }
}

#[kani::proof]
fn ok_loop_contract_mut_self_invariant_modifies() {
    let mut x = Digits { d: kani::any() };
    kani::assume(x.d[0] <= 9 && x.d[1] <= 9 && x.d[2] <= 9 && x.d[3] <= 9);
    x.shift_right();
    let k: usize = kani::any_where(|k: &usize| *k < N);
    assert!(x.d[0] == 0 && x.d[k] <= 9);
}
