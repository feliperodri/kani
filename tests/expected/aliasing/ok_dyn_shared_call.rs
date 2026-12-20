// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A shared reference to a `dyn` value: which of its bytes are in an `UnsafeCell` depends on the
//! concrete type, which the vtable names. The checks read the cells there, and the method called
//! through the reference gets its tag: the call verifies.

trait T {
    fn get(&self) -> u8;
}
struct S {
    v: u8,
}
impl T for S {
    fn get(&self) -> u8 {
        self.v
    }
}

#[kani::proof]
fn ok_dyn_shared_call() {
    let s = S { v: 4 };
    let r: &dyn T = &s;
    assert!(r.get() == 4);
}
