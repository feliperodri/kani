// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z valid-value-checks -Z uninit-checks

// The aliasing checks together with the memory initialization and valid-value checks on a
// program without undefined behavior: one local, one reference, one read. The memory
// initialization checks must not instrument the aliasing monitor itself: they did, and every
// harness then failed a recursion unwinding assertion in the monitor.

fn body() {
    let x = 1u8;
    let r = &x;
    assert!(*r == 1);
}

fn main() {
    body();
}

#[cfg(kani)]
#[kani::proof]
fn ok_uninit_checks_three_line() {
    body();
}
