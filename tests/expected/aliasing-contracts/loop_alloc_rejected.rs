// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! CBMC's loop contracts reject allocation in a loop with a contract. The checks rely on it:
//! with a loop modifies clause, the head forgets the tags stored in the clause's targets, and
//! memory that an iteration allocates is in no write set, so the tags an earlier iteration stored
//! there would survive the head (the checks forget every tag at the head of a loop that may
//! allocate instead). This test fails the day CBMC accepts the loop: the head's model of the
//! memory that keeps its tags then needs that memory.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn alloc_in_loop() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let p = &raw mut x;
    let layout = std::alloc::Layout::new::<*mut u8>();
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n)]
    #[kani::loop_modifies(&i)]
    while i < n {
        // A fresh cell that holds a pointer, read back through it.
        unsafe {
            let cell = std::alloc::alloc(layout) as *mut *mut u8;
            cell.write(p);
            let _v = **cell;
            std::alloc::dealloc(cell as *mut u8, layout);
        }
        i += 1;
    }
}
