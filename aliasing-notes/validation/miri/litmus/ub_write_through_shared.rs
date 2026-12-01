#![allow(invalid_reference_casting)]
#[cfg_attr(kani, kani::proof)]
fn main() {
    let x = 0;
    let r = &x;
    let p = r as *const i32 as *mut i32;
    unsafe { *p = 1 };
}
