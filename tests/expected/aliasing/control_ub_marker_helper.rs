// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Control of `ub_kanitool_marker_uninstrumented`: the helper without the marker. Its write through
// `p`, a foreign write to its protected, Active `r`, is reported.

#[inline(never)]
fn helper(r: &mut u8, p: *mut u8) {
    *r = 1;
    unsafe { *p = 2 };
}

#[kani::proof]
fn marked() {
    let mut x = 0u8;
    let px = &raw mut x;
    helper(unsafe { &mut *px }, px);
}
