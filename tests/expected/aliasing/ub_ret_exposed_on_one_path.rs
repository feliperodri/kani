// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! On one path `leak` exposes a pointer with a tag it created and returns its address; on the
//! other it creates two tags that nothing keeps and returns 0. The exposed tag must survive the
//! return: the caller rebuilds a pointer from the address.

#[inline(never)]
fn leak(c: bool, x: &mut u8) -> usize {
    if c {
        let r = &mut *x;
        (r as *mut u8).expose_provenance()
    } else {
        let _a = &*x;
        let _b = &*x;
        0
    }
}

#[kani::proof]
fn ub_ret_exposed_on_one_path() {
    let mut a = 0u8;
    let base = &mut a as *mut u8;
    let c: bool = kani::any();
    let addr = leak(c, unsafe { &mut *base });
    unsafe { *base = 1 };
    let p = if addr != 0 { std::ptr::with_exposed_provenance_mut::<u8>(addr) } else { base };
    let _v = unsafe { *p };
}
