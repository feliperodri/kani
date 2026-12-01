// The reference to the second element is invalidated by a write through the array pointer.
#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut a = [0i32; 2];
    let p = &mut a as *mut [i32; 2] as *mut i32;
    let r = unsafe { &mut *p.add(1) };
    unsafe { *p.add(1) = 5 };
    *r = 1;
}
