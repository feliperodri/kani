import csv, collections, re, os
S = {r["id"]: r for r in csv.DictReader(open("results/kani_aliasing.csv"))}
rows = []
for f, s in sorted(S.items()):
    base = os.path.basename(f)
    exp_miri = "UB" if base.startswith("ub_") else "pass"   # ok_* and sb_only_* pass under Tree Borrows
    t = open("corpus/kani-aliasing/" + f[:-3] + ".expected").read()
    kani = "inconclusive" if ("do not know" in t or "cannot" in t) else ("UB" if "VERIFICATION:- FAILED" in t else "pass")
    sv = {"UB": "UB", "UB_OTHER": "UB", "PASS": "pass"}.get(s["verdict"], "inconclusive")
    def cl(v):
        if v == "inconclusive": return "inconclusive/other"
        return "both " + v if v == exp_miri else ("missed UB" if exp_miri == "UB" else "false alarm")
    rows.append(dict(file=f, expected=exp_miri, kani_expected=kani, soteria=s["verdict"], detail=s["detail"],
                     secs=s["secs"], rss_kb=s["maxrss_kb"], s_class=cl(sv), k_class=cl(kani)))
with open("results/kani_joined.csv", "w", newline="") as fh:
    w = csv.DictWriter(fh, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
cs = collections.Counter(r["s_class"] for r in rows); ck = collections.Counter(r["k_class"] for r in rows)
for c in ["both UB", "both pass", "missed UB", "false alarm", "inconclusive/other"]:
    print(f"{c:20s} soteria={cs[c]:4d} kani={ck[c]:4d}")
for r in rows:
    if r["s_class"] not in ("both UB", "both pass"):
        print(r["s_class"][:8], r["file"], "kani=" + r["kani_expected"], r["soteria"], r["detail"][:90])
