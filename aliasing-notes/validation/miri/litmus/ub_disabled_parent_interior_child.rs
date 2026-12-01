// A mutable reborrow `v` of a `Cell` that is never written survives a foreign write (Tree
// Borrows' reserved interior-mutable state), but its parent `u` was written and is disabled by
// that write. Accessing through `v` goes through the disabled parent, which is UB.
use std::cell::Cell;

#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut c = Cell::new(0);
    let root = &mut c as *mut Cell<i32>;
    let u = unsafe { &mut *root };
    let v: &mut Cell<i32> = &mut *u;
    let v = v as *mut Cell<i32>;
    *u.get_mut() = 1;
    unsafe { (*root).set(5) };
    unsafe { (*v).set(2) };
}
