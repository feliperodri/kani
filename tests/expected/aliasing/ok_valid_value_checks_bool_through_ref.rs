// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z valid-value-checks

// Control for `ub_valid_value_checks_bool_through_ref`: a byte that holds 1, read through a
// reference and turned into a `bool`.

fn body() {
    let byte = std::hint::black_box(1u8);
    let r = &byte;
    let b: bool = unsafe { std::mem::transmute::<u8, bool>(*r) };
    assert!(b);
}

fn main() {
    body();
}

#[cfg(kani)]
#[kani::proof]
fn ok_valid_value_checks_bool_through_ref() {
    body();
}
