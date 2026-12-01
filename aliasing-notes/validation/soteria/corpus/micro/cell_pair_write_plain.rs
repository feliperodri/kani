// Writing the plain byte of `&(Cell<u8>, u8)` through the shared reference's own tag: UB under
// precise interior mutability (Miri's default: the plain byte is Frozen), allowed if the whole
// pointee is treated as interior mutable.
use std::cell::Cell;
fn main() {
    let x = (Cell::new(0u8), 0u8);
    let r = &x;
    let p = r as *const (Cell<u8>, u8) as *mut (Cell<u8>, u8);
    unsafe { (*p).1 = 1 };
}
