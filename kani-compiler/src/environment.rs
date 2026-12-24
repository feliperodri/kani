// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The compiler's only reader of its environment at run time (`var`). It records every variable
//! that it reads and that is set, with its value, for the metadata
//! (`KaniMetadata::kani_compiler_env`). In the ungated mode of footprint contracts, `kani-driver`
//! keeps the footprint stubs gated when the compiler read a variable that can change the code it
//! builds, so that no variable can change how the compiler builds the proofs without the driver
//! seeing it. Reads at compile time (`env!`, `option_env!`) are not reads of this environment.

use std::collections::BTreeMap;
use std::env::VarError;
use std::sync::Mutex;

/// The variables read so far that are set, with their values, and whether the metadata took them
/// (`take_record`).
static RECORD: Mutex<(BTreeMap<String, String>, bool)> = Mutex::new((BTreeMap::new(), false));

/// The value of the environment variable `name`, as `std::env::var` gives it. A variable that is
/// set is recorded, even when its value is not valid Unicode. Once the metadata took the record, a
/// read of a variable that is set panics unless the record holds it with the same value: the
/// metadata would not show it.
pub fn var(name: &str) -> Result<String, VarError> {
    let value = std::env::var_os(name);
    if let Some(value) = &value {
        let value = value.to_string_lossy().into_owned();
        let mut record = RECORD.lock().unwrap();
        if record.1 && record.0.get(name) != Some(&value) {
            drop(record);
            panic!(
                "the compiler read the environment variable `{name}` after it wrote the record of \
                 its environment in the metadata"
            );
        }
        record.0.insert(name.to_string(), value);
    }
    match value {
        Some(value) => value.into_string().map_err(VarError::NotUnicode),
        None => Err(VarError::NotPresent),
    }
}

/// The variables read so far that are set, with their values, for the metadata. Reads of variables
/// that are set and not in this record panic from then on (`var`).
pub fn take_record() -> BTreeMap<String, String> {
    let mut record = RECORD.lock().unwrap();
    record.1 = true;
    record.0.clone()
}
