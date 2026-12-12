// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The retag the checks cannot perform is not itself the violation: it freezes a reference they
// track. The 17th reference of `s` is a `&mut Cell`, which the write through its sibling `m`
// leaves usable. Miri retags it at `let _t = s;`: a read through it, foreign to the active `m`,
// which freezes `m`, so the last write through `m` is undefined behavior.
// Miri retags the value where the literal builds it too (a typed write validated under the
// default retag mode), and the checks cannot track the pointer past the bound there either:
// they fail as unsupported at the literal, before the copy.
use std::cell::Cell;

#[derive(Clone, Copy)]
struct Four<'a>(&'a i32, &'a i32, &'a i32, &'a i32);
struct S<'a>(Four<'a>, Four<'a>, Four<'a>, Four<'a>, &'a mut Cell<i32>);

#[kani::proof]
fn ub_copy_retag_after_many_pointers_freezes() {
    let mut x = Cell::new(0);
    let y = 7;
    let f = Four(&y, &y, &y, &y);
    let p = &raw mut x;
    let a: &mut Cell<i32> = unsafe { &mut *p };
    let m: &mut i32 = unsafe { &mut *(a as *mut Cell<i32> as *mut i32) };
    #[allow(unused_braces)]
    let s = S(f, f, f, f, { a });
    *m = 1;
    let _t = s; // the retag of `_t.4` freezes `m`
    *m = 2;
}
