// How the aliasing monitor's state crosses loop contracts and verified stubs.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

// Loop contract, no UB: a reference created before the loop, used after it.
#[kani::proof]
fn loop_ok() {
    let mut x: u32 = 0;
    let r = &mut x;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3)]
    while i < 3 {
        i += 1;
    }
    *r = 1;
}

// Loop contract, UB after the loop: `p` is disabled by the write through `r` in the loop.
#[kani::proof]
fn loop_ub_after() {
    let mut x: u32 = 0;
    let p = &mut x as *mut u32;
    let r = unsafe { &mut *p };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3)]
    while i < 3 {
        unsafe { *p = 1 }; // disables `r`
        i += 1;
    }
    *r = 2; // UB
}

// UB inside the loop body.
#[kani::proof]
fn loop_ub_inside() {
    let mut x: u32 = 0;
    let p = &mut x as *mut u32;
    let r = unsafe { &mut *p };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3)]
    while i < 3 {
        unsafe { *p = 1 };
        *r = 2; // UB
        i += 1;
    }
}

#[kani::requires(true)]
#[kani::modifies(x)]
fn bump(x: &mut u32) {
    *x = x.wrapping_add(1);
}

#[kani::proof_for_contract(bump)]
fn check_bump() {
    let mut x: u32 = kani::any();
    bump(&mut x);
}

// Verified stub, no UB.
#[kani::proof]
#[kani::stub_verified(bump)]
fn stub_ok() {
    let mut x: u32 = 0;
    let r = &mut x;
    bump(r);
    *r = 3;
}

// Verified stub, UB after the call: `r` was disabled before the call.
#[kani::proof]
#[kani::stub_verified(bump)]
fn stub_ub_after() {
    let mut x: u32 = 0;
    let p = &mut x as *mut u32;
    let r = unsafe { &mut *p };
    unsafe { *p = 1 }; // disables `r`
    bump(unsafe { &mut *p });
    *r = 2; // UB
}

// Verified stub, UB in the call's argument: passing a disabled reference.
#[kani::proof]
#[kani::stub_verified(bump)]
fn stub_ub_arg() {
    let mut x: u32 = 0;
    let p = &mut x as *mut u32;
    let r = unsafe { &mut *p };
    unsafe { *p = 1 }; // disables `r`
    bump(r); // UB: retagging a disabled reference
}
