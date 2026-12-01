// A reference into the vector, then a write through a raw pointer to the same element.
#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut v = vec![0u8; 2];
    let p = v.as_mut_ptr();
    let r = unsafe { &mut *p };
    unsafe { *p = 1 };
    *r = 2;
}
