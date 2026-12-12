// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A `Box<u8, &Counter>` argument. Miri does not retag the `Box`'s pointer, but it visits the
// allocator like the field of a struct and retags the reference there: at function entry, with a
// protector. Writing the allocator's memory through `p` while `foo` runs is undefined behavior.
// (The `Box` is built with `from_raw_in`: see `unsupported_box_ref_allocator_new_in`.)
use std::alloc::{AllocError, Allocator, Global, Layout};
use std::ptr::NonNull;

struct Counter {
    n: u8,
}

unsafe impl Allocator for Counter {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        Global.allocate(layout)
    }
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        unsafe { Global.deallocate(ptr, layout) }
    }
}

#[inline(never)]
fn foo(p: *mut Counter, b: Box<u8, &Counter>) {
    unsafe { (*p).n = 1 };
    drop(b);
}

#[kani::proof]
fn ub_box_ref_allocator_arg_protector() {
    let mut c = Counter { n: 0 };
    let p = &raw mut c;
    let raw = Global.allocate(Layout::new::<u8>()).unwrap().as_ptr() as *mut u8;
    unsafe { raw.write(5) };
    let b = unsafe { Box::from_raw_in(raw, &*p) };
    foo(p, b);
}
