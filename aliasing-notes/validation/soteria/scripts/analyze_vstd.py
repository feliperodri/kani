import csv, collections, statistics as st
K = {(r["challenge"], r["harness"]): r for r in csv.DictReader(open("results/kani_vstd.csv"))}
MAP = {"ch9_duration": "ch9", "ch13_cstr": "ch13", "ch6_nonnull": "ch6", "ch14_convert": "ch14"}
rows = []
for r in csv.DictReader(open("results/vstd.csv")):
    f, h = r["id"].split(":", 1); ch = MAP[f]; h = h.removeprefix("verify::")
    k = K.get((ch, h))
    rows.append(dict(challenge=ch, harness=h, soteria=r["verdict"], detail=r["detail"], secs=float(r["secs"]),
                     rss_kb=int(r["maxrss_kb"]), fuel=r["fuel"], kani=k["kani"] if k else "not recorded",
                     kani_secs=float(k["kani_cbmc_secs"]) if k else None, kani_rss_kb=int(k["kani_cbmc_rss_kb"]) if k else None))
with open("results/vstd_joined.csv", "w", newline="") as fh:
    w = csv.DictWriter(fh, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
for ch in ["ch9", "ch14", "ch6", "ch13"]:
    rs = [r for r in rows if r["challenge"] == ch]
    if not rs: continue
    s = sorted(r["secs"] for r in rs); m = sorted(r["rss_kb"] for r in rs)
    ks = sorted(r["kani_secs"] for r in rs if r["kani_secs"] is not None); km = sorted(r["kani_rss_kb"] for r in rs if r["kani_rss_kb"])
    print(ch, len(rs), dict(collections.Counter(r["soteria"] for r in rs)), "kani", dict(collections.Counter(r["kani"] for r in rs)),
          f"S {st.median(s):.2f}/{s[-1]:.1f}s {st.median(m)//1024}/{m[-1]//1024}MB",
          f"K {st.median(ks) if ks else '-'}/{ks[-1] if ks else '-'}s {st.median(km)//1024 if km else '-'}/{km[-1]//1024 if km else '-'}MB")
    for r in rs:
        if r["soteria"] != "PASS" or r["kani"] != "pass":
            print("   ", r["harness"], r["soteria"], r["detail"][:80], "kani=" + r["kani"], r["kani_secs"])
