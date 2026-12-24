// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A raw-pointer constant points to a string literal with the root tag of its allocation, which
//! the borrow rules let deallocate, but the allocation is read-only: deallocating it is undefined
//! behavior whatever the pointer's tag (Miri: UB, "deallocating immutable allocation").

use std::alloc::{Layout, dealloc};

const P: *const u8 = "ab".as_ptr();

#[cfg_attr(kani, kani::proof)]
fn main() {
    unsafe { dealloc(P as *mut u8, Layout::new::<[u8; 2]>()) };
}
