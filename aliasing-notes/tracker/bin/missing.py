#!/usr/bin/env python3
"""missing.py <list> <runs dir> <label>: harnesses in <list> with no final result in runs/<label>."""
import csv, os, sys
lst, runs, label = sys.argv[1:]
done = set()
p = os.path.join(runs, label, "results.csv")
if os.path.exists(p):
    done = {r["harness"] for r in csv.DictReader(open(p)) if r["status"] != "not_run"}
for h in (l.strip() for l in open(lst)):
    if h and h not in done:
        print(h)
