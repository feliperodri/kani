// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A reference passed to a call keeps its own read when an argument evaluated after it exposes a
//! pointer: a read through a pointer made from an integer passes if a tag exposed when it runs
//! allows it, so the callee's entry read, after the exposure, could pass where the reborrow's fails.
//! `w` is made from an integer while the only exposed tag, `r`'s, is disabled, so the method
//! call's reborrow of `*w` (its receiver's autoref) is undefined behavior.
//! Here the argument exposes the root of `x`.

trait M {
    fn m(&self, n: usize) -> u8;
}

impl M for u8 {
    #[inline(never)]
    fn m(&self, _n: usize) -> u8 {
        *self
    }
}

#[kani::proof]
fn ub_call_arg_reborrow_expose_root_in_window() {
    let mut x = 5u8;
    let r = &mut x;
    let n = r as *mut u8 as usize;
    x = 1;
    let w = n as *mut u8;
    let _ = unsafe { (*w).m(&raw const x as usize) };
}
