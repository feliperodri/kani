// A `copy_nonoverlapping` into the memory behind a live `&mut` invalidates it.
#[cfg_attr(kani, kani::proof)]
fn main() {
    let src = [7u8; 2];
    let mut dst = [0u8; 2];
    let p = &mut dst as *mut [u8; 2] as *mut u8;
    let r = unsafe { &mut *p };
    unsafe { std::ptr::copy_nonoverlapping(src.as_ptr(), p, 2) };
    *r = 1;
}
