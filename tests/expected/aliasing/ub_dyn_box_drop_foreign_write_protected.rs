// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The drop of a `Box<dyn Tr>` runs the value's `Drop` with a protected reference to the value,
//! and that code writes the value through a pointer derived before the drop: a foreign write to a
//! protected reference, which the checks see once the drop glue gets the reference's tag.
trait Tr {
    fn get(&self) -> u8;
}

struct S {
    v: u8,
    alias: *mut u8,
}

impl Tr for S {
    fn get(&self) -> u8 {
        self.v
    }
}

impl Drop for S {
    fn drop(&mut self) {
        let _ = self.v;
        unsafe { *self.alias = 1 };
    }
}

#[kani::proof]
fn ub_dyn_box_drop_foreign_write_protected() {
    let raw = Box::into_raw(Box::new(S { v: 3, alias: std::ptr::null_mut() }));
    unsafe { (*raw).alias = &raw mut (*raw).v };
    let b: Box<dyn Tr> = unsafe { Box::from_raw(raw) };
    drop(b);
}
