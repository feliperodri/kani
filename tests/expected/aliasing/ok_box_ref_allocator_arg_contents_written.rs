// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The contents of a `Box<u8, &Counter>` argument are written through a pointer derived before
// the call while the function runs. Miri retags and protects the reference in the allocator, but
// not the `Box`'s pointer, which keeps the tag `p` derives from: Miri accepts the program. (The
// `Box` is built with `from_raw_in`: see `unsupported_box_ref_allocator_new_in`.)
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
fn foo(p: *mut u8, b: Box<u8, &Counter>) {
    assert_eq!(*b, 5);
    unsafe { *p = 6 };
    assert_eq!(*b, 6);
}

#[kani::proof]
fn ok_box_ref_allocator_arg_contents_written() {
    let c = Counter { n: 0 };
    let raw = Global.allocate(Layout::new::<u8>()).unwrap().as_ptr() as *mut u8;
    unsafe { raw.write(5) };
    let mut b = unsafe { Box::from_raw_in(raw, &c) };
    let p: *mut u8 = &mut *b;
    foo(p, b);
    assert_eq!(c.n, 0);
}
