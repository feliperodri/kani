// Function contracts with the aliasing checks: checking a contract, replacing calls by it
// (stub_verified), and recursion (#[kani::recursion]).

#[kani::requires(true)]
#[kani::modifies(x)]
#[kani::ensures(|_| true)]
fn bump(x: &mut u32) {
    *x = x.wrapping_add(1);
}

#[kani::proof] // was proof_for_contract(bump); requires turned into assume below
fn check_bump() {
    let mut x: u32 = kani::any();
    bump(&mut x);
}

// No UB: the reference passed to the replaced call is used after it.
#[kani::proof]
#[kani::stub_verified(bump)]
fn stub_ok() {
    let mut x: u32 = 0;
    let r = &mut x;
    bump(r);
    *r = 3;
}

// UB: the replaced call writes through a pointer derived from `p`, which disables `r`.
#[kani::proof]
#[kani::stub_verified(bump)]
fn stub_ub_after() {
    let mut x: u32 = 0;
    let p = &mut x as *mut u32;
    let r = unsafe { &mut *p };
    bump(unsafe { &mut *p });
    *r = 2; // UB
}

// UB: a shared reference is disabled by the replaced call's write, then read.
#[kani::proof]
#[kani::stub_verified(bump)]
fn stub_ub_shared() {
    let mut x: u32 = 0;
    let p = &mut x as *mut u32;
    let s = unsafe { &*p };
    bump(unsafe { &mut *p });
    let _v = *s; // UB
}

// UB: the reference passed to the call was disabled before it.
#[kani::proof]
#[kani::stub_verified(bump)]
fn stub_ub_arg() {
    let mut x: u32 = 0;
    let p = &mut x as *mut u32;
    let r = unsafe { &mut *p };
    unsafe { *p = 1 }; // disables `r`
    bump(r); // UB
}

// Recursion: the recursive call is replaced by the contract while it is being checked.
#[kani::requires(n <= 3)]
#[kani::modifies(x)]
#[kani::recursion]
fn add_n(x: &mut u32, n: u32) {
    if n > 0 {
        *x = x.wrapping_add(1);
        add_n(x, n - 1);
    }
}

#[kani::proof] // was proof_for_contract(add_n); requires turned into assume below
fn check_add_n() {
    let mut x: u32 = kani::any();
    let n: u32 = kani::any();
    kani::assume(n <= 3);
    add_n(&mut x, n);
}

// Recursion with UB: the recursive call receives `x`, then the function writes through a
// pointer created before the call from the same reference... that the call disabled.
#[kani::requires(n <= 3)]
#[kani::modifies(x)]
#[kani::recursion]
fn add_n_ub(x: &mut u32, n: u32) {
    if n > 0 {
        let p = x as *mut u32;
        let r = unsafe { &mut *p };
        add_n_ub(unsafe { &mut *p }, n - 1); // writes through a child of `p`: disables `r`
        *r = 0; // UB when the recursive call wrote (n > 1)
    }
}

#[kani::proof] // was proof_for_contract(add_n_ub); requires turned into assume below
fn check_add_n_ub() {
    let mut x: u32 = kani::any();
    let n: u32 = kani::any();
    kani::assume(n <= 3);
    add_n_ub(&mut x, n);
}
