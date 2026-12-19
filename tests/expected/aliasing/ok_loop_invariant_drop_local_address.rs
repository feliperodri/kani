// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! As `ok_loop_invariant_callee_local_address`, with the address of the local taken by the drop of
//! a value that the invariant makes: the invariant's copies drop through copies of the drop glue
//! and of `Drop::drop`.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

struct Guard(usize);

impl Drop for Guard {
    #[inline(never)]
    fn drop(&mut self) {
        let mut local = self.0;
        let p = &raw mut local;
        unsafe { *p = 1 };
        assert!(local == 1);
    }
}

#[inline(never)]
fn check(n: usize) -> bool {
    let g = Guard(n);
    g.0 <= 2
}

#[kani::proof]
fn ok_loop_invariant_drop_local_address() {
    let mut i: usize = 0;
    assert!(check(0));
    #[kani::loop_invariant(i <= 2 && check(i))]
    #[kani::loop_modifies(&i)]
    while i < 2 {
        i += 1;
    }
    assert!(i == 2);
}
