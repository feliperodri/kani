// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z quantifiers

//! A closure that a quantifier's predicate and the program both call keeps its aliasing checks
//! when the program calls it: the quantifier uses a copy without them, and the program's call reads
//! through `s` after the write through `r` disabled it.

#[kani::proof]
fn ub_closure_called_in_quantifier_and_as_code() {
    let mut x = [1u8; 4];
    let r = &mut x;
    // A child of `r`, through a raw pointer, so that the borrow checker does not relate them.
    let s: &[u8; 4] = unsafe { &*(r as *const [u8; 4]) };
    let read = |i: usize| s[i] <= 9;
    kani::assume(kani::forall!(|i in (0, 4)| read(i)));
    r[0] = 2;
    let _ = read(0);
}
