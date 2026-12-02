// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A pointer that the loop assigns is used after the loop. CBMC havocs it at the loop head, so the
//! checks cannot know which reference it comes from: they must say so, not use the tag it had
//! before the loop. The expected file pins the first failed checks as consecutive lines, so that an
//! aliasing result the checks add between them (the tag the pointer had before the loop, used
//! after CBMC havocked it) fails the test.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

#[cfg_attr(kani, kani::proof)]
fn ok_loop_pointer_after() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let first = unsafe { &mut *p } as *mut u8;
    let mut cur = first;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 2))]
    while i < 2 {
        cur = p;
        i += 1;
    }
    unsafe {
        *cur = 1;
    }
}

fn main() {
    ok_loop_pointer_after()
}
