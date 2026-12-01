#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut a = [0u8; 4];
    let p = a.as_mut_ptr();
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let first = &mut s[0];
    unsafe { *p = 7 };
    *first = 1;
}
