// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! As `ub_call_arg_reborrow_expose_root_in_window`, with an argument that creates a new shared
//! reference to `x` and exposes it before the call.
//! `w` is made from an integer while the only exposed tag, `r`'s, is disabled, so the method
//! call's reborrow of `*w` (its receiver's autoref) is undefined behavior.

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
fn ub_call_arg_reborrow_expose_new_ref_in_window() {
    let mut x = 5u8;
    let r = &mut x;
    let n = r as *mut u8 as usize;
    x = 1;
    let w = n as *mut u8;
    let _ = unsafe {
        (*w).m({
            let e = &x;
            e as *const u8 as usize
        })
    };
}
