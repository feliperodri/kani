// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A closure body has one local per argument, but its callers pass the arguments after the
// environment as one tuple, whose walk reaches one level less deep into each argument than the
// walk of the argument as a root.
// The pointer after one the tuple's walk leaves out gets its own tag (that of the disabled
// `q_bad`), so the write through it is caught as UB, where the closure used to read it from a
// slot the caller does not fill.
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
fn ub_closure_arg_after_deep() {
    let mut x = 0i32;
    let r = &mut x;
    let q_bad: *mut i32 = r as *mut i32;
    let p: *mut i32 = &raw mut x;
    unsafe { *p = 1 }; // a foreign write: `r` and `q_bad` are disabled
    let f = |_a: D8, q: *mut i32| unsafe { *q = 2 };
    f(wrap(p), q_bad);
}
