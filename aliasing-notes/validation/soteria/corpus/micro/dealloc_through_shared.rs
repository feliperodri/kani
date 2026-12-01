// Deallocating through a pointer derived from a shared reference: in Miri deallocation is a
// write access, which is UB through a Frozen tag.
use std::alloc::{alloc, dealloc, Layout};
fn main() {
    unsafe {
        let p = alloc(Layout::new::<u8>());
        *p = 0;
        let s = &*p;
        let q = s as *const u8 as *mut u8;
        dealloc(q, Layout::new::<u8>());
    }
}
