// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The footprint is wrong: it says that `f` reads `r`, and the body writes `*r`. A caller whose
//! shared reference the write disables has undefined behavior (Miri, Tree Borrows), so an
//! automatic harness that verified this footprint would be unsound.

#[kani::footprint(rd(r))]
#[kani::modifies(r)]
pub fn f(r: &mut u8) {
    *r = 1;
}
