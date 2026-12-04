// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! On one path `deep` reborrows its argument until all 64 tags are in use (29 steps of two tags,
//! as in `ub_ret_capacity_exact_on_one_path`) and returns the last reborrow; on the other it
//! returns its caller's raw pointer. The paths meet at the return with 64 tags and with a few.
//! After the return and a read through the returned pointer, the path that kept the 64th tag has
//! no free tag: the reference created then gets the unknown tag, and the write through it fails
//! as unsupported. Miri accepts the program on both paths (the read comes before the write that
//! would disable the returned pointer).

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
        // 29 reborrows, two tags each.
        chain!(q; 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8);
        q
    } else {
        p
    }
}

#[kani::proof]
fn ok_ret_capacity_on_one_path() {
    let mut a = 0u8;
    let base = &mut a as *mut u8;
    let c: bool = kani::any();
    let r = deep(c, base, unsafe { &mut *base });
    let _v = unsafe { *r };
    let s = unsafe { &mut *base };
    *s = 5;
}
