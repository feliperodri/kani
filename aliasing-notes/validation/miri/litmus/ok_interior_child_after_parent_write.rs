// Like ub_disabled_parent_interior_child, without the write through the parent: no UB.
use std::cell::Cell;

#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut c = Cell::new(0);
    let root = &mut c as *mut Cell<i32>;
    let u = unsafe { &mut *root };
    let v: &mut Cell<i32> = &mut *u;
    let v = v as *mut Cell<i32>;
    *u.get_mut() = 1;
    unsafe { (*v).set(2) };
}
