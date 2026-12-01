// Reduction of Ch13's check_count_bytes: a nul-terminated view of a nondeterministic-length
// slice, and a loop over its bytes.
fn until_nul(bytes: &[u8]) -> Option<&[u8]> {
    let mut i = 0;
    let mut found = None;
    while i < bytes.len() {
        if bytes[i] == 0 {
            found = Some(i);
            break;
        }
        i += 1;
    }
    match found {
        Some(i) => Some(&bytes[..=i]),
        None => None,
    }
}

fn count(s: &[u8]) -> usize {
    let mut n = 0;
    while s[n] != 0 {
        n += 1;
    }
    n
}

#[kani::proof]
#[kani::unwind(4)]
fn count_bytes_small() {
    let string: [u8; 3] = kani::any();
    let slice = kani::slice::any_slice_of_array(&string);
    kani::assume(slice.len() > 0 && slice[slice.len() - 1] == 0);
    let c = until_nul(slice).unwrap();
    let n = count(c);
    assert!(n < c.len());
}
