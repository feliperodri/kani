// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! On one path `deep` reborrows its argument until the tags are used up to the capacity of 64
//! (29 steps is the longest chain TB0 supports here; 30 runs out) and returns the last reborrow;
//! on the other it returns its caller's raw pointer. The paths meet at the return with all the
//! tags in use and with a few.
//! The read through the returned pointer after its parent's write is UB on the path that
//! returns the last tag: that tag must be kept (not dropped as above the count) and checked.
//! The capacity is the tag-table fallback's (`KANI_ALIASING_MONITOR=table`); the watched-tag
//! monitor has no bound on the number of tags and reports the read too.

macro_rules! chain {
    ($p:ident;) => {};
    ($p:ident; $x:tt $($rest:tt)*) => {
        let r = unsafe { &mut *$p };
        $p = r as *mut u8;
        chain!($p; $($rest)*);
    };
}

#[inline(never)]
fn deep(c: bool, p: *mut u8, x: &mut u8) -> *mut u8 {
    if c {
        let mut q = x as *mut u8;
        // 29 reborrows, two tags each (the reference and its cast to a raw pointer).
        chain!(q; 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8);
        q
    } else {
        p
    }
}

#[kani::proof]
fn ub_ret_capacity_exact_on_one_path() {
    let mut a = 0u8;
    let base = &mut a as *mut u8;
    let c: bool = kani::any();
    let r = deep(c, base, unsafe { &mut *base });
    unsafe { *base = 1 };
    let _v = unsafe { *r };
}
