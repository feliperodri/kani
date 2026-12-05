// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A user `extern "rust-call"` implementation has the tuple as one local (`spread_arg`), as its
// callers pass it: the pointer after the deep one gets its own tag (that of the disabled `q_bad`),
// and the write through it is caught as UB. A control: such bodies were aligned already.
#![feature(unboxed_closures, fn_traits)]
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

struct S;

impl FnOnce<(D8, *mut i32)> for S {
    type Output = ();
    extern "rust-call" fn call_once(self, args: (D8, *mut i32)) {
        unsafe { *args.1 = 2 }
    }
}

#[kani::proof]
fn control_rust_call_impl_arg_after_deep() {
    let mut x = 0i32;
    let r = &mut x;
    let q_bad: *mut i32 = r as *mut i32;
    let p: *mut i32 = &raw mut x;
    unsafe { *p = 1 }; // a foreign write: `r` and `q_bad` are disabled
    let s = S;
    s(wrap(p), q_bad);
}
