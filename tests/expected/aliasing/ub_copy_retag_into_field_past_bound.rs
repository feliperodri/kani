// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A value copied with a retag into a field of a local: the field's own type is within the bounds,
// but the local holds more pointers than the checks track, so the field's reference has no tag
// of its own. rustc moves `w` into a temporary and then copies the temporary into `pair.1`, and
// Miri retags the reference at both copies. The first retag reads through it, foreign to the
// active `m`, which freezes `m`, so the last write through `m` is undefined behavior. The checks
// cannot perform the second retag, so they fail as unsupported there.
// Miri retags the value where the literal builds it too (a typed write validated under the
// default retag mode), and the checks cannot track the pointer past the bound there either:
// they fail as unsupported at the literal, before the copy.
use std::cell::Cell;

#[derive(Clone, Copy)]
struct Four<'a>(&'a i32, &'a i32, &'a i32, &'a i32);
struct W<'a>(&'a mut Cell<i32>);

#[kani::proof]
fn ub_copy_retag_into_field_past_bound() {
    let mut x = Cell::new(0);
    let mut z = Cell::new(0);
    let y = 7;
    let f = Four(&y, &y, &y, &y);
    let p = &raw mut x;
    let a: &mut Cell<i32> = unsafe { &mut *p };
    let m: &mut i32 = unsafe { &mut *(a as *mut Cell<i32> as *mut i32) };
    #[allow(unused_braces)]
    let w = W({ a });
    let mut pair = ((f, f, f, f), W(&mut z));
    *m = 1;
    pair.1 = w;
    *m = 2;
    let _ = pair;
}
