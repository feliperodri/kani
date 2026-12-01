// UB under Stacked Borrows (the write through `r` pops the raw pointer), fine under Tree Borrows
// (the raw pointer has `r`'s tag).
#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut x = 0;
    let r = &mut x;
    let p = r as *mut i32;
    *r = 1;
    unsafe { *p = 2 };
}
