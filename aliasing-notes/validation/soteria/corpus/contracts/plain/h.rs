#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

// Only a loop contract can verify this: the trip count is unbounded.
#[kani::proof]
fn unbounded() {
    let n: u32 = kani::any();
    let mut i: u32 = 0;
    while i < n {
        i += 1;
    }
    assert!(i == n);
}
