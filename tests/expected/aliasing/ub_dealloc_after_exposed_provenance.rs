// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Deallocating a promoted value's memory through a raw-pointer constant, which has the root tag
//! of its allocation, after the program created a pointer from an integer: the checks then decide
//! accesses among the exposed pointers too, the borrow rules let the root deallocate, but the
//! allocation is read-only, so the deallocation is undefined behavior whatever the pointer's tag
//! (Miri: UB, "deallocating allocN, which is static memory").

use std::alloc::{Layout, dealloc};

const P: *const i32 = &4;

#[cfg_attr(kani, kani::proof)]
fn main() {
    let x = 1i32;
    let a = (&raw const x).expose_provenance();
    let q = std::ptr::with_exposed_provenance::<i32>(a);
    let _ = unsafe { *q };
    unsafe { dealloc(P as *mut u8, Layout::new::<i32>()) };
}
