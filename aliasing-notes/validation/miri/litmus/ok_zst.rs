// Zero-sized accesses never conflict.
#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut u = ();
    let p = &mut u as *mut ();
    let r = unsafe { &mut *p };
    unsafe { *p = () };
    *r = ();
}
