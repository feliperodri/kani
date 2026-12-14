// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A function with the marker of one of Kani's models is not instrumented: with the aliasing
// checks, a user function cannot take one, so a helper whose write violates the protector of its
// own argument does not compile with the marker. (In the program, the write through `p` is a
// foreign write to the protected, Active `r`: undefined behavior in Tree Borrows.)

#[kanitool::fn_marker = "AliasingDropTagModel"]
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
