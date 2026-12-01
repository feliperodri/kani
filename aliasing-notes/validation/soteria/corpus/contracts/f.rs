#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

fn ub() {
    let mut x: u32 = 0;
    let p = &mut x as *mut u32;
    let r = unsafe { &mut *p };
    unsafe { *p = 1 };
    *r = 2; // UB
}

// UB before a loop with a contract.
#[kani::proof]
fn ub_then_contracted_loop() {
    ub();
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3)]
    while i < 3 {
        i += 1;
    }
}

// The same harness with the loop unrolled instead of a contract.
#[kani::proof]
#[kani::unwind(4)]
fn ub_then_plain_loop() {
    ub();
    let mut i: u8 = 0;
    while i < 3 {
        i += 1;
    }
}
