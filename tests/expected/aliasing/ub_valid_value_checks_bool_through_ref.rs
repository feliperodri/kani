// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z valid-value-checks

// A byte that holds 2, read through a reference and turned into a `bool`: an invalid value.
// Skipping the aliasing monitor in the valid-value checks must keep this check in the program's
// own code.

fn body() {
    let byte = std::hint::black_box(2u8);
    let r = &byte;
    let b: bool = unsafe { std::mem::transmute::<u8, bool>(*r) };
    std::hint::black_box(b);
}

fn main() {
    body();
}

#[cfg(kani)]
#[kani::proof]
fn ub_valid_value_checks_bool_through_ref() {
    body();
}
