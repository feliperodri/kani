use std::cell::RefCell;
use std::rc::Rc;

#[cfg_attr(kani, kani::proof)]
fn main() {
    let shared = Rc::new(RefCell::new(vec![1u8]));
    let other = Rc::clone(&shared);
    other.borrow_mut().push(2);
    {
        let b = shared.borrow();
        assert_eq!(b.len(), 2);
    }
    shared.borrow_mut()[0] = 5;
    assert_eq!(other.borrow()[0], 5);
}
