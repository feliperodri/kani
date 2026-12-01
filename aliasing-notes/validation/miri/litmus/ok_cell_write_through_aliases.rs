use std::cell::Cell;

#[cfg_attr(kani, kani::proof)]
fn main() {
    let c = Cell::new(0);
    let p = &c as *const Cell<i32>;
    let r = &c;
    unsafe { (*p).set(1) };
    r.set(r.get() + 1);
    unsafe { (*p).set((*p).get() + 1) };
    assert_eq!(c.get(), 3);
}
