// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks --default-unwind 72
//! The reference temporaries that calls consume are dropped once the call returns: more calls than
//! the checks have tags still verify.

fn bump(r: &mut u8) {
    *r = r.wrapping_add(1);
}

#[kani::proof]
fn ok_call_temps_dropped() {
    let mut x = 0u8;
    let mut i = 0;
    while i < 70 {
        bump(&mut x);
        i += 1;
    }
    assert!(x == 70);
}
