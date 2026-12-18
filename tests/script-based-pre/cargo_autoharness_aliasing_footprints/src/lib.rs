// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Automatic harnesses of functions with a footprint, with `-Z aliasing-footprints`.

/// A true footprint.
#[cfg_attr(kani, kani::footprint(rd(a)))]
pub fn get_ref(a: &u8) -> u8 {
    *a
}

/// A false footprint: the body reads `*b` too.
#[cfg_attr(kani, kani::footprint(rd(a)))]
pub fn peek_ref(a: &u8, b: &u8) -> u8 {
    *a ^ *b
}

/// A false footprint behind a precondition that no input meets: no execution reaches the check.
#[cfg_attr(kani, kani::requires(false))]
#[cfg_attr(kani, kani::footprint(rd(a)))]
pub fn never_ref(a: &u8, b: &u8) -> u8 {
    *a ^ *b
}

/// No footprint, a value contract.
#[cfg_attr(kani, kani::requires(x < 200))]
#[cfg_attr(kani, kani::ensures(|r: &u8| *r == x + 1))]
pub fn succ(x: u8) -> u8 {
    x + 1
}

/// No contract.
pub fn plain(a: &u8) -> u8 {
    *a
}
