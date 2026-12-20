// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A shared reborrow of a trait object whose vtable is in a constant's memory: rustc laid out that
//! vtable, without the function that tells the checks which bytes of the value are inside an
//! `UnsafeCell`, so creating the reference over the tracked byte fails as unsupported.
trait Tr {
    fn get(&self) -> u8;
}

struct S {
    v: u8,
}

impl Tr for S {
    fn get(&self) -> u8 {
        self.v
    }
}

const D: &dyn Tr = &S { v: 4 };

#[kani::proof]
fn unsupported_dyn_cells_const_vtable() {
    let r: &dyn Tr = &*D;
    assert!(r.get() == 4);
}
