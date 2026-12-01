use std::cell::Cell;

#[cfg_attr(kani, kani::proof)]
fn main() {
    let c = Cell::new(0);
    let a = &c;
    let b = &c;
    a.set(1);
    b.set(b.get() + 1);
    assert_eq!(c.get(), 2);
}
