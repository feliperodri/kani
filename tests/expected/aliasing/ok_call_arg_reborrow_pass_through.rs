// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Reborrows made only to be passed to calls, in a loop: the callees read and write through
//! them, and the caller then uses the references they were made from. Every access is allowed.

#[inline(never)]
fn len(s: &[u8]) -> usize {
    s.len()
}

#[inline(never)]
fn bump(c: &mut u8) {
    *c += 1;
}

#[inline(never)]
fn first(s: &[u8]) -> u8 {
    s[0]
}

#[kani::proof]
#[kani::unwind(5)]
fn ok_call_arg_reborrow_pass_through() {
    let mut a = [1u8, 2, 3, 4];
    let s = &mut a;
    let mut i = 0;
    while i < len(&*s) {
        bump(&mut s[i]);
        i += 1;
    }
    assert!(first(&*s) == 2);
    s[3] = 0;
    assert!(a[3] == 0);
}
