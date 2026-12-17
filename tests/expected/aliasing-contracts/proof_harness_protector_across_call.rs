// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A frame that runs across the call holds a protected reference to the memory the call wrote: the
//! end of its protector may access that memory, whose state after the call is not known, so it
//! fails as undecided. Miri reports no undefined behavior: a cost of failing closed.

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn store(p: *mut u8) {
    unsafe { *p = 1 };
}

fn helper(x: &mut u8) {
    unsafe { store(x as *mut u8) };
}

#[kani::proof_for_contract(store)]
fn check_helper() {
    let mut a: u8 = kani::any();
    helper(&mut a);
}
