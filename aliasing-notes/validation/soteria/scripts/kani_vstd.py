# Per-harness Kani results for the verify-rust-std challenges: verdict from kani.log, CBMC time and
# peak RSS from cbmc.tsv (vstd-eval/bin/cbmc wrapper). Prints harness,verdict,secs,rss_kb per run.
import os
import re, sys, csv
R = os.environ["VSTD_EVAL_RUNS"].rstrip("/") + "/"
def comps(fn):
    s = fn.split("_4core", 1)[1]
    out = []; i = 0
    while i < len(s) and s[i].isdigit():
        j = i
        while s[j].isdigit(): j += 1
        n = int(s[i:j]); out.append(s[j:j+n]); i = j + n
    return out
w = csv.writer(sys.stdout); w.writerow(["challenge", "harness", "kani", "kani_cbmc_secs", "kani_cbmc_rss_kb"])
for ch, run, key in [("ch9", "ch9-on-flag", "duration_verify"), ("ch6", "ch6-on-flag", "verify"),
                     ("ch13", "ch13-on-flag", "verify"), ("ch14", "ch14-on-shadow", "verify")]:
    log = open(R + run + "/kani.log").read()
    failed = set(re.findall(r"Verification failed for - (\S+)", log))
    for line in open(R + run + "/cbmc.tsv"):
        fn, rest = line.rstrip("\n").split("\t"); secs, rss, code = rest.split()
        c = comps(fn); h = "::".join(c[c.index(key) + 1:])
        full = [f for f in failed if f.endswith("::" + h) or f.endswith(key + "::" + h)]
        w.writerow([ch, h, "FAIL" if full else "pass", secs, rss])
