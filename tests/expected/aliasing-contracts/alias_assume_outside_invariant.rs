// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z unstable-options --cbmc-args --object-bits 12

//! A predicate of `kani::alias` outside a loop invariant fails as unsupported. The assumption is
//! true (`r` is disabled), and it must not hide the undefined behavior at `*s = 4` in another
//! allocation: an instance of the checks that tracks that allocation does not decide the
//! predicate, and a fixed value for it there would make the negation false.

#[kani::proof]
fn assume_outside_invariant() {
    let mut x = 0u8;
    let p = &raw mut x;
    let r = unsafe { &mut *p };
    *r = 1;
    unsafe { *p = 2 };
    kani::assume(!kani::alias::usable_wr(&r));
    let mut y = 0u8;
    let q = &raw mut y;
    let s = unsafe { &mut *q };
    unsafe { *q = 3 };
    *s = 4;
}
