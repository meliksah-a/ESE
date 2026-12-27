#!/usr/bin/env python3
"""Independent verifier for transfer_planner_v4 results (no CP model reused)."""
import collections
import json
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
PROJECT_V3_DIR = SCRIPT_DIR / "transfer_project_v3"
if str(PROJECT_V3_DIR) not in sys.path:
    sys.path.insert(0, str(PROJECT_V3_DIR))

import schedule_builder as sb
import transfer_planner as tp

d = PROJECT_V3_DIR / "inputs_transfer"
off = sb.parse_roster((d / "roster.txt").read_text())
ug = sb.parse_undergrad((d / "undergrad_restrictions.txt").read_text())
TERMS, SEAS, PHASE = tp.TERMS, tp.SEAS, tp.PHASE

path = Path(sys.argv[1]) if len(sys.argv) > 1 else (SCRIPT_DIR / "transfer_results_v4" / "schedules_v4.json")
raw_data = json.loads(path.read_text())
if isinstance(raw_data, dict) and raw_data.get("format") == "v4-compact":
    catalogs = raw_data["catalogs"]
    plans = raw_data["schedules"]
    get_spec = lambda r: catalogs[r["catalog_id"]]
else:
    plans = raw_data
    get_spec = lambda r: r["courses"]


def ev(e, done):
    k = e[0]
    if k == "true":
        return True
    if k == "false":
        return False
    if k == "course":
        c = sb.ALIASES.get(e[1], e[1])
        return c in done or c in tp.ASSUMED_DONE
    return (any if k == "or" else all)(ev(x, done) for x in e[1])


bad_total = 0
seen = set()
dups = 0
cfg_counts = collections.Counter()
last_counts = collections.Counter()
peak_counts = collections.Counter()
ge_counts = collections.Counter()

for idx, res in enumerate(plans, 1):
    errs = []
    P, spec, opt = res["plan"], get_spec(res), res["options"]
    sig = tuple((tn, tuple((c, l) for c, l in P[tn])) for tn in TERMS if P[tn])
    if sig in seen:
        dups += 1
        errs.append("DUPLICATE schedule")
    seen.add(sig)

    place = {}
    for ti, name in enumerate(TERMS):
        for c, l in P[name]:
            if c in place:
                errs.append(f"{c} taken twice")
            place[c] = (ti, l)

    cr = lambda c: spec[c]["pl"][f"{place[c][0]}|{place[c][1]}"][0]
    cnt = lambda c: spec[c]["pl"][f"{place[c][0]}|{place[c][1]}"][1]
    physB = res.get("phys_b", False)

    # Required courses (gen eds are OPTIONAL in v4!)
    need = tp.REQ_ESE + ["MAT 131", "MAT 132", "MAT 203", "MAT 211", "MAT 303", "CHE 131"]
    if not opt.get("optional_ge", True):
        need += [f"GE-{g}" for g in tp.GE]
    need += ["PHY 125", "PHY 126", "PHY 127", "PHY 133", "PHY 134"] if physB else ["PHY 131", "PHY 132"]
    for c in need:
        if c not in place:
            errs.append(f"missing {c}")

    if physB and ("PHY 131" in place or "PHY 132" in place):
        errs.append("mixed physics sequences")
    if not physB and any(c in place for c in ("PHY 125", "PHY 126", "PHY 127")):
        errs.append("mixed physics sequences")

    el = [c for c in place if c.startswith("ESE") and c not in tp.REQ_ESE]
    if len(el) != 7 or not all(f"ESE {n}" in el for n in tp.REQUESTED_ELECTIVES):
        errs.append(f"electives {el}")
    if any(int(c[4:]) not in tp.REQUESTED_ELECTIVES + tp.EXTRA_ELECTIVE_POOL for c in el):
        errs.append("elective outside pool")

    if place.get("MAT 131") != (2, "S"):
        errs.append("MAT 131 not Spring 1 at SCCC")
    if place.get("MAT 132", (9,))[0] != 3:
        errs.append("MAT 132 not Summer 1")
    if opt.get("no_calc2_sbu") and place.get("MAT 132") == (3, "B"):
        errs.append("Calc 2 taken at SBU")

    # Placement & phase restrictions
    ce = opt.get("cross_ese", ())
    for c, (t, l) in place.items():
        if f"{t}|{l}" not in spec[c]["pl"]:
            errs.append(f"{c} not allowed at {TERMS[t]} ({l})")
        if c.startswith("ESE"):
            if l != "B":
                errs.append(f"{c} taken at SCCC")
            if SEAS[t] not in off.get(c, set()):
                errs.append(f"{c} not offered {TERMS[t]}")
            restricted = c in ug and ug[c]["major_restricted"]
            if opt.get("no_tentative") and c == "ESE 118" and SEAS[t] == "Summer":
                errs.append("118 in summer though disabled")
            if t < 6 and not (ce == "all" or c in ce):
                errs.append(f"{c} at SBU before Spring 2")
            if 6 <= t < 8 and restricted and not (c == "ESE 124" and opt.get("allow_124_tsm")):
                errs.append(f"{c} ECE-restricted in TSM phase")
        if c.startswith("PHY") and SEAS[t] == "Summer" and PHASE[t] == "COMPE":
            errs.append(f"{c} in CompE summer")
    if opt.get("no_cross"):
        for c, (t, l) in place.items():
            if (PHASE[t] == "SCCC" and l == "B") or (PHASE[t] != "SCCC" and l == "S"):
                errs.append(f"{c} cross-enrolled though disabled")

    # Prerequisites, standing, waiver
    manual = {
        "MAT 132": (["MAT 131"], False), "MAT 200": (["MAT 132"], False), "MAT 203": (["MAT 132"], False),
        "MAT 211": (["MAT 131"], False), "MAT 303": (["MAT 132"], False), "PHY 131": (["MAT 131"], True),
        "PHY 132": (["PHY 131"], False), "PHY 125": (["MAT 131"], True), "PHY 127": (["PHY 125"], False),
        "PHY 126": (["PHY 127"], False),
    }
    waiver = "ESE 300" in place and "ESE 280" in place and place["ESE 300"][0] <= place["ESE 280"][0]
    if waiver:
        if not (place["ESE 280"][0] == place["ESE 440"][0] and place["ESE 300"][0] < place["ESE 440"][0]):
            errs.append("waiver rule broken")
        if opt.get("no_waiver"):
            errs.append("waiver used though forbidden")
    if physB:
        if place["PHY 133"][0] != place["PHY 125"][0]:
            errs.append("PHY 133 not with PHY 125")
        if place["PHY 134"][0] != place["PHY 126"][0]:
            errs.append("PHY 134 not with PHY 126")

    for c, (t, l) in place.items():
        done = {p for p, (s, _) in place.items() if s < t}
        same = {p for p, (s, _) in place.items() if s <= t}
        if c in manual:
            pre, st = manual[c]
            for p in pre:
                if p not in (same if st else done):
                    errs.append(f"{c} prereq {p} unmet in {TERMS[t]}")
        if c in ug or c in tp.USER_PREREQ:
            expr = tp.USER_PREREQ.get(c) or ug[c]["prereq"]
            if c == "ESE 300" and waiver:
                expr = sb.TRUE
            if not ev(expr, done):
                errs.append(f"{c} prereq unmet in {TERMS[t]}")
        earned = tp.BASE_CREDITS + sum(cr(p) for p in done)
        if c in ug and ug[c]["standing"] and earned < tp.STANDING[ug[c]["standing"]]:
            errs.append(f"{c} standing ({earned}) in {TERMS[t]}")
        if c == "ESE 440" and sum(1 for p in done if p in el) < 2:
            errs.append("440 needs 2 electives earlier")
        if c == "ESE 122" and not ("ESE 123" in done or place.get("ESE 123", (99,))[0] == t):
            errs.append("122 coreq")

    # Loads & counting credits
    ese_tsm_used = 0
    for ti, name in enumerate(TERMS):
        cs = [c for c, l in P[name]]
        tot_t = sum(cr(c) for c in cs)
        cap = (
            opt.get("spring2_cap", 19) if ti == tp.SPRING2
            else tp.FS_CAP if SEAS[ti] in ("Fall", "Spring")
            else tp.SUMMER_CAP if SEAS[ti] == "Summer"
            else tp.WINTER_CAP
        )
        if ti and tot_t > cap:
            errs.append(f"{name}: {tot_t} credits > cap {cap}")
        if SEAS[ti] == "Winter" and len(cs) > 1:
            errs.append(f"{name}: >1 winter course")
        n = sum(cnt(c) for c in cs if not (ti in (6, 7) and spec[c]["ese_w"]))
        if ti in (6, 7):
            ese = sum(spec[c]["ese_w"].get(str(ti), 0) for c in cs if spec[c]["ese_w"])
            ese_tsm_used += ese
            n += min(ese, max(0, opt.get("ese_tsm", 3) - (ese_tsm_used - ese)))
        if ti in tp.MIN12 and n < 12 and not (ti == 6 and opt.get("spring2_zero")):
            errs.append(f"{name}: only {n} counting credits")
        if ti == tp.OPT_FS and cs and n < 12:
            errs.append(f"Fall 5 used with {n} < 12 counting")
        if SEAS[ti] == "Summer":
            hardn = [c for c in cs if c in set(opt.get("hard_set", []))]
            if len(hardn) > 1:
                errs.append(f"{name}: {len(hardn)} hard courses {hardn}")
        if opt.get("max_fs_load") is not None and ti in (2, 4, 8, 10, 12, 14, 16):
            if tot_t > opt["max_fs_load"]:
                errs.append(f"{name}: {tot_t} > max_fs_load {opt['max_fs_load']}")
        if opt.get("max_fs_load") is not None and opt.get("cap_includes_spring2") and ti == tp.SPRING2:
            if tot_t > opt["max_fs_load"]:
                errs.append(f"{name}: {tot_t} > max_fs_load {opt['max_fs_load']} (Spring 2)")

    if opt.get("visit_caps"):
        pre = sum(cr(c) for c, (t, l) in place.items() if l == "B" and t < 6)
        if pre > 24:
            errs.append(f"visiting credits {pre} > 24")
        for tfs in (2, 4):
            v = sum(cr(c) for c, (t, l) in place.items() if l == "B" and t == tfs)
            if v > 9:
                errs.append(f"visiting credits {v} > 9 in {TERMS[tfs]}")

    # Admission & degree totals
    qual = sum(cr(c) for c, (t, l) in place.items() if spec[c]["qual"] and l == "B" and t <= tp.SPRING2)
    if qual < tp.ADMISSION_CREDITS:
        errs.append(f"only {qual} qualifying SBU credits before Summer 2")
    total = tp.BASE_CREDITS + sum(cr(c) for c in place)
    transfer = tp.BASE_CREDITS + sum(cr(c) for c, (t, l) in place.items() if l == "S")
    sbu = sum(cr(c) for c, (t, l) in place.items() if l == "B")
    if total < 120 or transfer > 84 or sbu < 36:
        errs.append(f"degree totals {total}/{transfer}/{sbu}")

    if errs:
        bad_total += len(errs)
        if bad_total <= 25:
            print(f"ERROR in #{idx} [{res['config']}] {res['bucket']}: {errs[:6]}")

    cfg_counts[res["config"]] += 1
    last_counts[res["last_term"]] += 1
    peak_counts[res["peak_fs"]] += 1
    ge_counts[res["ge_used"]] += 1

print(f"Verified {len(plans)} schedules | DUPLICATES: {dups} | TOTAL ERRORS: {bad_total}")
print("By last_term:", dict(sorted(last_counts.items())))
print("By peak_fs:  ", dict(sorted(peak_counts.items())))
print("By ge_used:  ", dict(sorted(ge_counts.items())))
print("By config:   ", dict(cfg_counts.most_common()))
sys.exit(1 if bad_total else 0)
