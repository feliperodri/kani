// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A write through a raw-pointer constant that points to a promoted value with the root tag of its
//! allocation, after the program created a pointer from an integer: the checks then decide
//! accesses among the exposed pointers too, the borrow rules let the root write, but the
//! allocation is read-only, so the write is undefined behavior whatever the pointer's tag (Miri: UB,
//! "writing to allocN which is read-only").

const P: *const i32 = &4;

#[cfg_attr(kani, kani::proof)]
fn main() {
    let x = 1i32;
    let a = (&raw const x).expose_provenance();
    let q = std::ptr::with_exposed_provenance::<i32>(a);
    let _ = unsafe { *q };
    unsafe { *(P as *mut i32) = 5 };
}
