// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A value copied with a retag (`let _t = s;`) holds more pointers than the checks track in one
// value. Miri retags every reference in it, the 17th too, which a foreign write through its
// sibling `m` disabled: that retag reads through a disabled tag. The checks cannot perform it, so
// they must fail as unsupported rather than pass.
// Miri retags the value where the literal builds it too (a typed write validated under the
// default retag mode), and the checks cannot track the pointer past the bound there either:
// they fail as unsupported at the literal, before the copy.
#[derive(Clone, Copy)]
struct Four<'a>(&'a i32, &'a i32, &'a i32, &'a i32);
struct S<'a>(Four<'a>, Four<'a>, Four<'a>, Four<'a>, &'a mut i32);

#[kani::proof]
fn ub_copy_retag_after_many_pointers() {
    let mut x = 0;
    let y = 7;
    let f = Four(&y, &y, &y, &y);
    let p = &raw mut x;
    let a: &mut i32 = unsafe { &mut *p };
    let m: &mut i32 = unsafe { &mut *(a as *mut i32) };
    #[allow(unused_braces)]
    let s = S(f, f, f, f, { a });
    *m = 1; // a foreign write: `s.4` is disabled
    let _t = s;
}
