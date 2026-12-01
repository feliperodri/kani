#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut x = 0;
    let p = &mut x as *mut i32;
    let s = unsafe { &*p };
    unsafe { *p = 1 };
    let _v = *s;
}
