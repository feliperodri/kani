#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

// No UB, explicit write set: each iteration reborrows `r` into `t` and writes through `t`.
#[kani::proof]
fn loop_reborrow_ok_mod() {
    let mut x: u32 = 0;
    let r = &mut x;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3)]
    #[kani::loop_modifies(&i, &*r)]
    while i < 3 {
        let t = &mut *r;
        *t = i as u32;
        i += 1;
    }
    *r = 7;
}

// No UB, explicit write set: writes through a raw pointer derived from `r`.
#[kani::proof]
fn loop_child_raw_ok_mod() {
    let mut x: u32 = 0;
    let r = &mut x;
    let p = r as *mut u32;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3)]
    #[kani::loop_modifies(&i, p)]
    while i < 3 {
        unsafe { *p = i as u32 };
        i += 1;
    }
    unsafe { *p = 7 };
}

// UB needing two iterations, explicit write set: iteration 0 disables `r`, iteration 1 uses it.
#[kani::proof]
fn loop_ub_second_iteration_mod() {
    let mut x: u32 = 0;
    let p = &mut x as *mut u32;
    let r = unsafe { &mut *p };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, p)]
    while i < 2 {
        if i == 1 {
            *r = 2; // UB: disabled in iteration 0
        }
        if i == 0 {
            unsafe { *p = 1 };
        }
        i += 1;
    }
}
