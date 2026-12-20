// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A static holds a reference to a reference, both in global memory: the pointers of a global's
//! initial value point to their targets with their root tags, which the checks find where the
//! program reads them.
static UNIT: &&u8 = &&3;

#[kani::proof]
fn ok_static_ref_in_static_read() {
    let inner: &u8 = *UNIT;
    assert!(*inner == 3);
    assert!(**UNIT == 3);
}
