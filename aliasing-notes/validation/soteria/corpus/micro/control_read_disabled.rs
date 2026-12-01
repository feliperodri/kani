// Creating (not using) a reference from a disabled pointer: the retag reads through the
// disabled tag, which Miri reports as UB.
fn main() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let a = unsafe { &mut *p };
    let q = a as *mut u8;
    unsafe { *p = 1 }; // disables a (and q, which has a's tag)
    let _r = unsafe { *q }; // control: an explicit read instead of a retag
}
