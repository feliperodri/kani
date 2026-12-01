// Like ub_disabled_parent_interior_child, but the access through `v` is a plain write through a
// mutable reborrow of it, so only the disabled parent makes it UB.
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
    unsafe { *(*v).get_mut() = 2 };
}
