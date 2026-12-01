#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

// UB: iteration 2 disables `r` (write through `p`), iteration 4 writes through `r`.
// Miri reports UB on the unrolled program. A sound loop abstraction must report it.
#[kani::proof]
fn loop_ub_later_iterations() {
    let mut x: u32 = 0;
    let p = &mut x as *mut u32;
    let r = unsafe { &mut *p };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 5)]
    #[kani::loop_modifies(&i, p)]
    while i < 5 {
        if i == 4 {
            *r = 2; // UB
        }
        if i == 2 {
            unsafe { *p = 1 };
        }
        i += 1;
    }
}

fn main() {
    let mut x: u32 = 0;
    let p = &mut x as *mut u32;
    let r = unsafe { &mut *p };
    let mut i: u8 = 0;
    while i < 5 {
        if i == 4 { *r = 2; }
        if i == 2 { unsafe { *p = 1 }; }
        i += 1;
    }
}
