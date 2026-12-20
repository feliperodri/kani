// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Dropping a `Box<dyn Tr>` runs the drop glue that the value's vtable names, with the reference
//! to the value the drop creates: the glue gets that reference's tag, and its own accesses are
//! checked.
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

impl Drop for S {
    fn drop(&mut self) {
        self.v = 0;
    }
}

#[kani::proof]
fn ok_dyn_box_drop_glue() {
    let b: Box<dyn Tr> = Box::new(S { v: 3 });
    assert!(b.get() == 3);
    drop(b);
}
