# Emit one job per Miri-corpus file: id<TAB>file<TAB>flags. Flags follow soteria-rust/scripts/config.py
# (soteria_dyn_flags) and the runner's --miri; all //@compile-flags lines except [stack]-revision ones.
import csv, re, sys
root = "/work/corpus/miri"
MAP = {"-Zmiri-ignore-leaks": "--ignore-leaks", "-Zmiri-strict-provenance": "--provenance=strict",
       "-Zmiri-permissive-provenance": "--provenance=permissive",
       "-Zmiri-disable-stacked-borrows": "--ignore-aliasing",
       "-Zmiri-recursive-validation": "--reference-to-invalid-memory=deny"}
for r in csv.DictReader(open(root + "/manifest.csv")):
    f = r["file"]; text = open(f"{root}/{f}").read()
    flags = []
    for m in re.finditer(r"^//@(\[[^\]]*\])?compile-flags:(.*)$", text, re.M):
        if m.group(1) and "stack" in m.group(1): continue
        for fl in m.group(2).split():
            if fl in MAP and MAP[fl] not in flags: flags.append(MAP[fl])
    print(f"{f}\t{root}/{f}\t{' '.join(['--frontend=obol', '--miri'] + flags)}")
