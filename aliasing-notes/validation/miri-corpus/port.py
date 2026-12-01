#!/usr/bin/env python3
"""Port Miri tests to files that run under both Kani and Miri.

Usage: port.py <miri>/tests <out-dir> [<inventory.csv>]
Without an inventory, ports Miri's borrow-tracker tests (tests/{pass,fail}/*_borrows).
With an inventory (see ext/inventory.py), ports every row with in_scope=yes.
Writes <out-dir>/<path relative to tests/>, <out-dir>/utils/mod.rs and manifest.csv.
Changes to each test: `fn main` gets `#[cfg_attr(kani, kani::proof)]`, and `#[path]` to
Miri's utils is redirected to a stub. Nothing else is edited.

The manifest also records, for the Tree Borrows revision of the test (the `tree` revision if
the test has one, else the first revision, else none):
  revision     the chosen revision
  edition      `//@edition` or Miri's default, 2021
  miri_flags   the test's compile-flags for that revision, minus the borrow-tracker selection
               flags (-Zmiri-tree-borrows, -Zmiri-tree-borrows-implicit-writes,
               -Zmiri-disable-stacked-borrows); run_one_ext.sh adds -Zmiri-tree-borrows
  rustc_flags  the compile-flags that are rustc flags rather than Miri flags (given to Kani too),
               except -Cdebug-assertions=no (see rev_flags)
"""
import csv, pathlib, re, shutil, sys

DROP = {"-Zmiri-tree-borrows", "-Zmiri-tree-borrows-implicit-writes", "-Zmiri-disable-stacked-borrows"}


def rev_flags(directives, revs):
    rev = "tree" if "tree" in revs else (revs[0] if revs else "")
    flags = []
    for d in directives:
        m = re.match(r"\s*(?:\[([^\]]*)\])?\s*compile-flags:(.*)$", d)
        if m and (m.group(1) is None or rev in m.group(1).replace(",", " ").split()):
            flags += m.group(2).split()
    miri = [f for f in flags if f not in DROP]
    # -Cdebug-assertions=no stays with Miri (it keeps std's debug precondition checks from
    # panicking before Miri's own UB check) but is not given to Kani: rustc's alignment check
    # for raw-pointer dereferences, which Kani relies on, only runs with debug assertions.
    rustc = [f for f in flags if not f.startswith("-Zmiri") and f != "-Cdebug-assertions=no"]
    return rev, " ".join(miri), " ".join(rustc)


def port(src, out, rel):
    f = src / rel
    text = f.read_text()
    dst = out / rel
    dst.parent.mkdir(parents=True, exist_ok=True)
    depth = len(dst.relative_to(out).parts) - 1
    uses_utils = "utils/mod.rs" in text
    text = re.sub(r'#\[path = "(\.\./)+utils/mod\.rs"\]',
                  '#[path = "' + "../" * depth + 'utils/mod.rs"]', text)
    text, n = re.subn(r"^(pub )?fn main\(\)", r"#[cfg_attr(kani, kani::proof)]\n\g<0>", text,
                      count=1, flags=re.M)
    assert n == 1, f
    dst.write_text(text)
    directives = re.findall(r"^//@(.*)$", text, re.M)
    revs = next((d.split(":", 1)[1].split() for d in directives
                 if d.strip().startswith("revisions:")), [])
    flags = " ".join(d.split(":", 1)[1] for d in directives if "compile-flags" in d)
    rev, miri, rustc = rev_flags(directives, revs)
    edition = next((d.split(":", 1)[1].strip() for d in directives
                    if d.strip().startswith("edition")), "2021")
    parts = pathlib.Path(rel).parts
    return dict(
        file=rel, kind=parts[0], model=parts[1] if len(parts) > 2 else "",
        revisions=" ".join(revs), compile_flags=flags.strip(),
        permissive="-Zmiri-permissive-provenance" in flags,
        implicit_writes_only=bool(revs) and all("implicit" in r or "iwrites" in r
                                               for r in revs if r != "stack"),
        threads=bool(re.search(r"\bthread::|std::thread|spawn\(", text)),
        features=" ".join(re.findall(r"#!\[feature\(([^)]*)\)\]", text)),
        uses_utils=uses_utils, revision=rev, edition=edition, miri_flags=miri, rustc_flags=rustc)


def main():
    src, out = map(pathlib.Path, sys.argv[1:3])
    here = pathlib.Path(__file__).resolve().parent
    if len(sys.argv) > 3:
        rels = [r["path"] for r in csv.DictReader(open(sys.argv[3])) if r["in_scope"] == "yes"]
    else:
        rels = [str(f.relative_to(src)) for kind in ("pass", "fail")
                for model in ("both_borrows", "tree_borrows", "stacked_borrows")
                for f in sorted((src / kind / model).rglob("*.rs"))]
    rows = [port(src, out, rel) for rel in rels]
    (out / "utils").mkdir(parents=True, exist_ok=True)
    shutil.copy(here / "utils_stub.rs", out / "utils" / "mod.rs")
    with open(out / "manifest.csv", "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0]))
        w.writeheader(); w.writerows(rows)
    print(len(rows), "tests ported")


main()
