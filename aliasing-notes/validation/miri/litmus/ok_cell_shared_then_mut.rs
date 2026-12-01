// A shared reference to a `Cell`, then a mutable reborrow of the same parent that writes, then
// the shared reference is used again.
use std::cell::Cell;

#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut c = Cell::new(0);
    let p = &mut c as *mut Cell<i32>;
    let r = unsafe { &*p };
    let m = unsafe { &mut *p };
    *m.get_mut() = 1;
    r.set(2);
}
