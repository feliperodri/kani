// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z quantifiers -Z loop-contracts

//! Quantifiers over the digits of a decimal, as verify-rust-std's harnesses of `dec2flt` use them:
//! in an `Arbitrary` implementation, to assume that every digit is at most 9, and in the invariant
//! of a loop that moves the digits.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

const MAX_DIGITS: usize = 8;

struct Decimal {
    digits: [u8; MAX_DIGITS],
}

impl kani::Arbitrary for Decimal {
    fn any() -> Self {
        let ret = Decimal { digits: kani::any() };
        kani::assume(kani::forall!(|i in (0, MAX_DIGITS)| ret.digits[i] <= 9));
        ret
    }
}

impl Decimal {
    /// Shift the digits one place to the right, dropping the last one.
    fn shift_right(&mut self) {
        let mut digits = self.digits;
        let mut i = MAX_DIGITS - 1;
        #[kani::loop_invariant(i < MAX_DIGITS && kani::forall!(|j in (0, MAX_DIGITS)| digits[j] <= 9))]
        while i > 0 {
            digits[i] = digits[i - 1];
            i -= 1;
        }
        digits[0] = 0;
        self.digits = digits;
    }
}

#[kani::proof]
fn check_shift_right() {
    let mut d: Decimal = kani::any();
    d.shift_right();
    let k: usize = kani::any_where(|k: &usize| *k < MAX_DIGITS);
    assert!(d.digits[0] == 0 && d.digits[k] <= 9);
}
