// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A shared reference to a value whose `UnsafeCell` bytes form more ranges than the checks compare
//! the tracked byte with: creating it over the tracked byte fails as unsupported.
use std::cell::Cell;

#[kani::proof]
fn unsupported_cells_too_many_ranges() {
    let x = [const { [const { (0u8, Cell::new(0u8)) }; 70] }; 2];
    let r = &x;
    assert!(r[1][69].1.get() == 0);
}
