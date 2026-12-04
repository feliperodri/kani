// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! On one path `deep` reborrows its argument until all 64 tags are in use and returns the last
//! reborrow; on the other it returns its caller's raw pointer. The paths meet at the return with
//! 64 tags and with a few.
//! The read through the returned pointer after its parent's write is UB on the path that
//! returns the last tag. With 60 reborrows the chain itself runs out of tags: a reborrow gets the
//! unknown tag and the access through it fails as unsupported (as in TB0), never passes.
//! `ub_ret_capacity_exact_on_one_path` uses exactly the last tag.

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
        // 60 reborrows.
        chain!(q; 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9
                  0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9);
        q
    } else {
        p
    }
}

#[kani::proof]
fn ub_ret_capacity_on_one_path() {
    let mut a = 0u8;
    let base = &mut a as *mut u8;
    let c: bool = kani::any();
    let r = deep(c, base, unsafe { &mut *base });
    unsafe { *base = 1 };
    let _v = unsafe { *r };
}
