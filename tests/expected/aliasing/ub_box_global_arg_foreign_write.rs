// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The control of `ok_box_custom_alloc_arg_foreign_write`, with the global allocator. Miri retags
// the `Box` argument and protects it while `foo` runs, so writing its memory through a pointer that
// does not derive from the new tag is undefined behavior; the read through the `Box` after that
// write is too.
#[inline(never)]
fn foo(p: *mut usize, b1: Box<usize>) {
    assert_eq!(*b1, 1);
    unsafe { *p = 3 };
    assert_eq!(*b1, 3);
}

#[kani::proof]
fn ub_box_global_arg_foreign_write() {
    let mut b1 = Box::new(1usize);
    let p: *mut usize = &mut *b1;
    foo(p, b1);
}
