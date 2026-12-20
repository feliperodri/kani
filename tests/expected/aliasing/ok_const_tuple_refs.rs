// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A constant holds references: each points to its target's allocation with the root tag of that
//! allocation, as Miri gives every pointer of a constant. Reading through one, after the copy of
//! the constant retags it, is fine.
const ARR: &[u8; 3] = &[10, 20, 30];
const PAIR: (&u8, &u8) = (&ARR[0], &ARR[1]);

#[kani::proof]
fn ok_const_tuple_refs() {
    let pair = PAIR;
    assert!(*pair.1 == 20);
    assert!(*PAIR.0 == 10);
}
