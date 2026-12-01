//@compile-flags: -Zmiri-permissive-provenance
// An integer-to-pointer cast picks up only the exposed tag `a`; after `a` is disabled by a
// write through `p`, an access through the wildcard pointer has no valid exposed tag: UB.
fn main() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let a = unsafe { &mut *p };
    let addr = a as *mut u8 as usize; // exposes a's tag only
    unsafe { *p = 1 };                // disables a
    let w = addr as *mut u8;
    unsafe { *w = 2 };
}
