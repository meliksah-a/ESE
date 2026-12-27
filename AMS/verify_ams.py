#!/usr/bin/env python3
"""Independent verifier for AMS CompE schedules (does NOT reuse CP model, does NOT validate pre-Summer-2)."""
import collections
import json
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import schedule_builder as sb

SCHED_TERMS = ["Summer 2", "Fall 3", "Spring 3", "Summer 3", "Fall 4", "Spring 4", "Summer 4", "Fall 5"]
SCHED_SEAS  = ["Summer",   "Fall",   "Spring",   "Summer",   "Fall",   "Spring",   "Summer",   "Fall"]
FS_INDICES = [1, 2, 4, 5, 7]
MIN12_INDICES = [1, 2, 4, 5]
OPT_FS = 7
SUMMER_INDICES = [0, 3, 6]
STANDING = {3: 56, 4: 85}
USER_PREREQ = {"ESE 346": ("course", "ESE 306")}

REQ_ESE = [
    "ESE 123", "ESE 118", "ESE 271", "ESE 272", "ESE 305", "ESE 280", "ESE 345",
    "ESE 382", "ESE 440", "ESE 441", "ESE 122", "ESE 306", "ESE 124", "ESE 224",
    "ESE 333", "ESE 344", "ESE 301", "ESE 300",
]
REQUESTED_ELECTIVES = [355, 375, 381, 356, 323]
EXTRA_ELECTIVE_POOL = [337, 342, 346, 343, 358, 360, 388, 457, 327]
PRE_DONE_BASE = {
    "SPN 111", "COM 100", "WRT 102", "MAT 120X", "TCE 100",
    "CHE 131", "MAT 131", "PHY 131", "PHY 133", "HIS 102",
    "MAT 132", "PHY 132", "PHY 134", "MAT 303", "MAT 200", "ANT 102",
    "MAT 211", "MAT 203", "ENG 102",
}

d = SCRIPT_DIR / "inputs"
off = sb.parse_roster((d / "roster.txt").read_text())
ug = sb.parse_undergrad((d / "undergrad_restrictions.txt").read_text())

path = Path(sys.argv[1]) if len(sys.argv) > 1 else (SCRIPT_DIR / "results" / "ams_schedules.json")
raw = json.loads(path.read_text())
credits_map = raw["credits"]
plans = raw["schedules"]


def ev(e, done):
    k = e[0]
    if k == "true":
        return True
    if k == "false":
        return False
    if k == "course":
        c = sb.ALIASES.get(e[1], e[1])
        return c in done
    return (any if k == "or" else all)(ev(x, done) for x in e[1])


bad = 0
dups = 0
seen = set()
cfg_cnt = collections.Counter()
e124_cnt = collections.Counter()
pk_cnt = collections.Counter()
wvr_cnt = collections.Counter()
no_sum_cnt = 0

for idx, res in enumerate(plans, 1):
    errs = []
    P = res["plan"]
    opt = res["options"]
    e124_done = bool(res["ese124_done"])
    pre_done = set(PRE_DONE_BASE) | ({"ESE 124"} if e124_done else set())
    start_cr = raw["pre_credits"] + (4 if e124_done else 0)

    sig = (e124_done, tuple((tn, tuple(P[tn])) for tn in SCHED_TERMS if P[tn]))
    if sig in seen:
        dups += 1
        errs.append("DUPLICATE")
    seen.add(sig)

    place = {}
    for ti, tn in enumerate(SCHED_TERMS):
        for c in P[tn]:
            if c in place:
                errs.append(f"{c} taken twice")
            place[c] = ti

    # Required courses (excluding pre-completed ESE 124 if marked done)
    need = [c for c in REQ_ESE if not (e124_done and c == "ESE 124")]
    for c in need:
        if c not in place:
            errs.append(f"missing {c}")
    if e124_done and "ESE 124" in place:
        errs.append("ESE 124 scheduled despite marked complete")

    el = [c for c in place if c not in REQ_ESE]
    if len(el) != 7 or not all(f"ESE {n}" in el for n in REQUESTED_ELECTIVES):
        errs.append(f"bad electives: {el}")
    if any(int(c[4:]) not in REQUESTED_ELECTIVES + EXTRA_ELECTIVE_POOL for c in el):
        errs.append(f"elective outside pool: {el}")

    # Offered terms
    for c, ti in place.items():
        if SCHED_SEAS[ti] not in off.get(c, set()):
            errs.append(f"{c} not offered {SCHED_TERMS[ti]}")
        if opt.get("no_tentative") and c == "ESE 118" and SCHED_SEAS[ti] == "Summer":
            errs.append("ESE 118 in summer though disabled")

    # Waiver check
    waiver = "ESE 300" in place and "ESE 280" in place and place["ESE 300"] <= place["ESE 280"]
    if waiver:
        if not (place["ESE 280"] == place["ESE 440"] and place["ESE 300"] < place["ESE 440"]):
            errs.append("waiver rule violated")
        if opt.get("no_waiver"):
            errs.append("waiver used though forbidden")

    # Prereqs, standing, coreq, 440 rule
    for c, ti in place.items():
        done = set(pre_done) | {p for p, s in place.items() if s < ti}
        expr = USER_PREREQ.get(c) or (ug[c]["prereq"] if c in ug else sb.TRUE)
        if c == "ESE 300" and waiver:
            expr = sb.TRUE
        if not ev(expr, done):
            errs.append(f"{c} prereq unmet in {SCHED_TERMS[ti]}")
        earned = start_cr + sum(credits_map[p] for p, s in place.items() if s < ti)
        if c in ug and ug[c]["standing"] and earned < STANDING[ug[c]["standing"]]:
            errs.append(f"{c} standing ({earned}) < {STANDING[ug[c]['standing']]} in {SCHED_TERMS[ti]}")
        if c == "ESE 440" and sum(1 for p in place if place[p] < ti and p in el) < 2:
            errs.append("ESE 440 needs 2 electives earlier")
        if c == "ESE 122" and not ("ESE 123" in done or place.get("ESE 123", 99) == ti):
            errs.append("ESE 122 coreq unmet")

    # Loads & peak ONLY over scheduled terms (Fall 3 .. Fall 5)
    tot_by_t = [sum(credits_map[c] for c in P[SCHED_TERMS[ti]]) for ti in range(len(SCHED_TERMS))]
    for ti, tn in enumerate(SCHED_TERMS):
        cap = 19 if ti in FS_INDICES else 9
        if tot_by_t[ti] > cap:
            errs.append(f"{tn}: {tot_by_t[ti]} > {cap}")
        if ti in MIN12_INDICES and tot_by_t[ti] < 12:
            errs.append(f"{tn}: {tot_by_t[ti]} < 12")
        if ti == OPT_FS and tot_by_t[ti] > 0 and tot_by_t[ti] < 12:
            errs.append(f"Fall 5 used with {tot_by_t[ti]} < 12")
        if ti in SUMMER_INDICES:
            hn = [c for c in P[tn] if c in set(opt.get("hard_set", []))]
            if len(hn) > 1:
                errs.append(f"{tn}: >1 hard course {hn}")

    used_fs = [tot_by_t[ti] for ti in FS_INDICES if tot_by_t[ti] > 0]
    computed_peak = max(used_fs)
    if computed_peak != res["peak_fs"]:
        errs.append(f"peak mismatch: computed {computed_peak} != stored {res['peak_fs']}")
    if opt.get("max_peak") is not None and computed_peak > opt["max_peak"]:
        errs.append(f"peak {computed_peak} > max_peak {opt['max_peak']}")
    if opt.get("min_peak") is not None and computed_peak < opt["min_peak"]:
        errs.append(f"peak {computed_peak} < min_peak {opt['min_peak']}")
    if opt.get("force_s4_used") and tot_by_t[6] == 0:
        errs.append("Summer 4 empty despite force_s4_used")
    if opt.get("force_s4_free") and tot_by_t[6] != 0:
        errs.append("Summer 4 used despite force_s4_free")

    total_cr = start_cr + sum(tot_by_t)
    if total_cr < 120:
        errs.append(f"total_cr {total_cr} < 120")

    if errs:
        bad += len(errs)
        if bad <= 20:
            print(f"ERROR #{idx} [{res['config']}]: {errs[:6]}")

    cfg_cnt[res["config"]] += 1
    e124_cnt[e124_done] += 1
    pk_cnt[computed_peak] += 1
    wvr_cnt[waiver] += 1
    if res["summer_cr"] == 0:
        no_sum_cnt += 1

print(f"Verified {len(plans)} AMS schedules | DUPLICATES: {dups} | TOTAL ERRORS: {bad}")
print("By ESE 124 done:", dict(e124_cnt))
print("By peak(F3..F5):", dict(sorted(pk_cnt.items())))
print("By waiver:      ", dict(wvr_cnt))
print("Zero-summer:    ", no_sum_cnt)
print("By config:      ", dict(cfg_cnt.most_common()))
sys.exit(1 if bad else 0)
