// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A closure body has one local per argument, but its callers pass the arguments after the
// environment as one tuple, whose walk reaches one level less deep into each argument than the
// walk of the argument as a root.
// At 7 levels below `a` (8 below the tuple) the pointer is tracked on both sides, and the write
// through the disabled `p_bad` is caught as UB. A control: both walks agree at this depth.
struct D1(*mut i32);
struct D2(D1);
struct D3(D2);
struct D4(D3);
struct D5(D4);
struct D6(D5);
struct D7(D6);
struct D8(D7);

fn wrap(p: *mut i32) -> D8 {
    D8(D7(D6(D5(D4(D3(D2(D1(p))))))))
}

#[kani::proof]
fn control_closure_arg_tuple_depth_seven() {
    let mut x = 0i32;
    let r = &mut x;
    let p_bad: *mut i32 = r as *mut i32;
    let q: *mut i32 = &raw mut x;
    unsafe { *q = 1 };
    let f = |a: D7, _q: *mut i32| unsafe { *a.0.0.0.0.0.0.0 = 2 };
    f(wrap(p_bad).0, q);
}
