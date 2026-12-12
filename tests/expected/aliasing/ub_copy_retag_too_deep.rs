// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A value copied with a retag holds a `&mut Cell` nested deeper than the pointers whose tags the
// checks track in one value. Miri retags it at `let _t = w;`: a read through it, foreign to the
// active `m`, which freezes `m`, so the last write through `m` is undefined behavior. The checks
// cannot perform that retag, so they must fail as unsupported rather than pass.
// Miri retags the value where the literal builds it too (a typed write validated under the
// default retag mode), and the checks cannot track the pointer past the bound there either:
// they fail as unsupported at the literal, before the copy.
use std::cell::Cell;

struct W0<'a>(&'a mut Cell<i32>);
struct W1<'a>(W0<'a>);
struct W2<'a>(W1<'a>);
struct W3<'a>(W2<'a>);
struct W4<'a>(W3<'a>);
struct W5<'a>(W4<'a>);
struct W6<'a>(W5<'a>);
struct W7<'a>(W6<'a>);
struct W8<'a>(W7<'a>);

#[kani::proof]
fn ub_copy_retag_too_deep() {
    let mut x = Cell::new(0);
    let p = &raw mut x;
    let a: &mut Cell<i32> = unsafe { &mut *p };
    let m: &mut i32 = unsafe { &mut *(a as *mut Cell<i32> as *mut i32) };
    #[allow(unused_braces)]
    let w = W8(W7(W6(W5(W4(W3(W2(W1(W0({ a })))))))));
    *m = 1;
    let _t = w; // the retag of the nested `&mut Cell` freezes `m`
    *m = 2;
}
