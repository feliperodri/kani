#![allow(invalid_reference_casting)]
// `write_bytes` through a pointer derived from a shared reference.
#[cfg_attr(kani, kani::proof)]
fn main() {
    let x = [1u8; 2];
    let s = &x;
    let p = s as *const [u8; 2] as *mut u8;
    unsafe { std::ptr::write_bytes(p, 0, 2) };
}
