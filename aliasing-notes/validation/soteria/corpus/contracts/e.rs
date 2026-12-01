#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

// No UB: the loop writes through `r` each iteration, then `r` is used after the loop.
#[kani::proof]
fn loop_uses_ref_ok() {
    let mut x: u32 = 0;
    let r = &mut x;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3)]
    while i < 3 {
        *r = i as u32;
        i += 1;
    }
    *r = 7;
}
