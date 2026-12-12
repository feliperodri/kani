// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Writing through an alias of a protected `&mut` argument field that comes after more pointers
// than the checks track in one value.
// Miri also retags the value where it is built (a struct or array literal, a typed write
// validated under the default retag mode), and the checks cannot track the pointer there
// either: they fail as unsupported where the value is built, before the call.
struct S<'a>([*const i32; 16], &'a mut i32);

#[inline(never)]
fn f(p: *mut i32, _s: S) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ub_arg_ref_after_many_pointers() {
    let mut x = 0;
    let y = 0;
    let q = &raw const y;
    let p = &raw mut x;
    unsafe { f(p, S([q; 16], &mut *p)) };
}
