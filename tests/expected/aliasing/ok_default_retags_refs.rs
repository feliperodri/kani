// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// References written by aggregates (a struct, a tuple, an `Option`, a closure's captures), a
// repeat, an unsizing cast, a transmute and returns, all used afterwards as Miri allows: the
// default-mode retags create new tags but no access disables them.
struct Pair<'a> {
    a: &'a mut i32,
    b: &'a i32,
}

#[inline(never)]
fn first<'a>(p: Pair<'a>) -> &'a mut i32 {
    p.a
}

#[inline(never)]
fn pick<'a>(o: Option<&'a i32>, d: &'a i32) -> &'a i32 {
    match o {
        Some(r) => r,
        None => d,
    }
}

#[kani::proof]
fn ok_default_retags_refs() {
    let mut x = 1i32;
    let y = 2i32;
    let p = Pair { a: &mut x, b: &y };
    assert_eq!(*p.b, 2);
    let a = first(p);
    *a += 1;
    let t = (&y, &y);
    assert_eq!(*t.0 + *t.1, 4);
    let arr = [&y; 3];
    let s: &[&i32] = &arr;
    assert_eq!(*s[2], 2);
    let r: &i32 = unsafe { std::mem::transmute::<*const i32, &i32>(&raw const y) };
    assert_eq!(*pick(Some(r), &y), 2);
    let mut z = 0;
    let mut add = |v: &i32| z += *v;
    add(&y);
    assert_eq!(z, 2);
    assert_eq!(x, 2);
}
