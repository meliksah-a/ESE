"""Independent checker for transfer_planner v2 results (does not use the CP model)."""
import json, sys
from pathlib import Path
import schedule_builder as sb
import transfer_planner as tp

d = Path("inputs_transfer")
off = sb.parse_roster((d / "roster.txt").read_text())
ug = sb.parse_undergrad((d / "undergrad_restrictions.txt").read_text())
TERMS, SEAS, PHASE = tp.TERMS, tp.SEAS, tp.PHASE
plans = json.loads(Path(sys.argv[1] if len(sys.argv) > 1 else "transfer_results_v3/transfer_plans_v3.json").read_text())

def ev(e, done):
    k = e[0]
    if k == "true": return True
    if k == "false": return False
    if k == "course":
        c = sb.ALIASES.get(e[1], e[1]); return c in done or c in tp.ASSUMED_DONE
    return (any if k == "or" else all)(ev(x, done) for x in e[1])

bad_total = 0
for res in plans:
    errs = []
    P, spec, opt = res["plan"], res["courses"], res["options"]
    place = {}                                   # course -> (term, loc)
    for ti, name in enumerate(TERMS):
        for c, l in P[name]:
            if c in place: errs.append(f"{c} taken twice")
            place[c] = (ti, l)
    cr = lambda c: spec[c]["pl"][f"{place[c][0]}|{place[c][1]}"][0]
    cnt = lambda c: spec[c]["pl"][f"{place[c][0]}|{place[c][1]}"][1]
    physB = res.get("phys_b", False)
    # ---- requirements -------------------------------------------------------------------------------
    need = tp.REQ_ESE + ["MAT 131", "MAT 132", "MAT 203", "MAT 211", "MAT 303", "CHE 131"] + [f"GE-{g}" for g in tp.GE]
    need += ["PHY 125", "PHY 126", "PHY 127", "PHY 133", "PHY 134"] if physB else ["PHY 131", "PHY 132"]
    for c in need:
        if c not in place: errs.append(f"missing {c}")
    if physB and ("PHY 131" in place or "PHY 132" in place): errs.append("mixed physics sequences")
    if not physB and any(c in place for c in ("PHY 125", "PHY 126", "PHY 127")): errs.append("mixed physics sequences")
    el = [c for c in place if c.startswith("ESE") and c not in tp.REQ_ESE]
    if len(el) != 7 or not all(f"ESE {n}" in el for n in tp.REQUESTED_ELECTIVES): errs.append(f"electives {el}")
    if any(int(c[4:]) not in tp.REQUESTED_ELECTIVES + tp.EXTRA_ELECTIVE_POOL for c in el): errs.append("elective outside pool")
    if place.get("MAT 131") != (2, "S"): errs.append("MAT 131 not Spring 1 at SCCC")
    if place.get("MAT 132", (9,))[0] != 3: errs.append("MAT 132 not Summer 1")
    # ---- where / when courses may be taken --------------------------------------------------------------
    ce = opt.get("cross_ese", ())
    for c, (t, l) in place.items():
        if f"{t}|{l}" not in spec[c]["pl"]: errs.append(f"{c} not allowed at {TERMS[t]} ({l})")
        if c.startswith("ESE"):
            if l != "B": errs.append(f"{c} taken at SCCC")
            if SEAS[t] not in off.get(c, set()): errs.append(f"{c} not offered {TERMS[t]}")
            restricted = c in ug and ug[c]["major_restricted"]
            if opt.get("no_tentative") and c == "ESE 118" and SEAS[t] == "Summer": errs.append("118 in summer though not offered")
            if t < 6 and not (ce == "all" or c in ce): errs.append(f"{c} at SBU before Spring 2 (not allowed)")
            if 6 <= t < 8 and restricted and not (c == "ESE 124" and opt.get("allow_124_tsm")): errs.append(f"{c} ECE-restricted in TSM phase")
        if c == "MAT 132" and l == "B" and False: pass
        if c.startswith("PHY") and SEAS[t] == "Summer" and PHASE[t] == "COMPE": errs.append(f"{c} in CompE summer")
    if opt.get("no_cross"):
        for c, (t, l) in place.items():
            if (PHASE[t] == "SCCC" and l == "B") or (PHASE[t] != "SCCC" and l == "S"): errs.append(f"{c} cross-enrolled though disabled")
    # ---- prerequisites -------------------------------------------------------------------------------------
    manual = {"MAT 132": (["MAT 131"], False), "MAT 200": (["MAT 132"], False), "MAT 203": (["MAT 132"], False), "MAT 211": (["MAT 131"], False),
              "MAT 303": (["MAT 132"], False), "PHY 131": (["MAT 131"], True), "PHY 132": (["PHY 131"], False),
              "PHY 125": (["MAT 131"], True), "PHY 127": (["PHY 125"], False), "PHY 126": (["PHY 127"], False)}
    waiver = "ESE 300" in place and "ESE 280" in place and place["ESE 300"][0] <= place["ESE 280"][0]
    if waiver:
        if not (place["ESE 280"][0] == place["ESE 440"][0] and place["ESE 300"][0] < place["ESE 440"][0]): errs.append("waiver rule broken")
        if opt.get("no_waiver"): errs.append("waiver used though forbidden")
    if physB:
        if place["PHY 133"][0] != place["PHY 125"][0]: errs.append("PHY 133 not with PHY 125")
        if place["PHY 134"][0] != place["PHY 126"][0]: errs.append("PHY 134 not with PHY 126")
    for c, (t, l) in place.items():
        done = {p for p, (s, _) in place.items() if s < t}
        same = {p for p, (s, _) in place.items() if s <= t}
        if c in manual:
            pre, st = manual[c]
            for p in pre:
                if p not in (same if st else done): errs.append(f"{c} prereq {p} unmet in {TERMS[t]}")
        if c in ug or c in tp.USER_PREREQ:
            expr = tp.USER_PREREQ.get(c) or ug[c]["prereq"]
            if c == "ESE 300" and waiver: expr = sb.TRUE
            if not ev(expr, done): errs.append(f"{c} prereq unmet in {TERMS[t]}")
        earned = tp.BASE_CREDITS + sum(cr(p) for p in done)
        if c in ug and ug[c]["standing"] and earned < tp.STANDING[ug[c]["standing"]]: errs.append(f"{c} standing ({earned}) in {TERMS[t]}")
        if c == "ESE 440" and sum(1 for p in done if p in el) < 2: errs.append("440 needs 2 electives earlier")
        if c == "ESE 122" and not ("ESE 123" in done or place.get("ESE 123", (99,))[0] == t): errs.append("122 coreq")
    # ---- loads, counting rule -------------------------------------------------------------------------------
    ese_tsm_used = 0
    for ti, name in enumerate(TERMS):
        cs = [c for c, l in P[name]]
        tot = sum(cr(c) for c in cs)
        cap = (opt.get("spring2_cap", 19) if ti == tp.SPRING2 else tp.FS_CAP if SEAS[ti] in ("Fall", "Spring") else tp.SUMMER_CAP if SEAS[ti] == "Summer" else tp.WINTER_CAP)
        if ti and tot > cap: errs.append(f"{name}: {tot} credits > cap {cap}")
        if SEAS[ti] == "Winter" and len(cs) > 1: errs.append(f"{name}: >1 winter course")
        n = sum(cnt(c) for c in cs if not (ti in (6, 7) and spec[c]["ese_w"]))
        if ti in (6, 7):
            ese = sum(spec[c]["ese_w"].get(str(ti), 0) for c in cs if spec[c]["ese_w"])
            ese_tsm_used += ese
            n += ese                                   # cap enforced across both TSM terms below
        if ti in tp.MIN12 and n < 12 and not (ti in (6,)):                    # Spring 2 checked with the cap applied
            errs.append(f"{name}: only {n} counting credits")
        if ti == tp.OPT_FS and cs and n < 12: errs.append("Fall 5 used with < 12 counting")
        if ti == 6 and not opt.get("spring2_zero"):
            capped = n - ese + min(ese, opt.get("ese_tsm", 3))
            if capped < 12: errs.append(f"Spring 2: only {capped} counting credits after the ESE elective cap")
        if SEAS[ti] == "Summer":
            hardn = [c for c in cs if c in set(opt.get("hard_set", []))]
            if len(hardn) > 1: errs.append(f"{name}: {len(hardn)} hard courses {hardn}")
    if opt.get("visit_caps"):
        pre = sum(cr(c) for c, (t, l) in place.items() if l == "B" and t < 6)
        if pre > 24: errs.append(f"visiting credits {pre} > 24")
        for tfs in (2, 4):
            v = sum(cr(c) for c, (t, l) in place.items() if l == "B" and t == tfs)
            if v > 9: errs.append(f"visiting credits {v} > 9 in {TERMS[tfs]}")
    # ---- admission / degree --------------------------------------------------------------------------------------
    qual = sum(cr(c) for c, (t, l) in place.items() if spec[c]["qual"] and l == "B" and t <= tp.SPRING2)
    if qual < tp.ADMISSION_CREDITS: errs.append(f"only {qual} qualifying SBU credits before Summer 2")
    total = tp.BASE_CREDITS + sum(cr(c) for c in place)
    transfer = tp.BASE_CREDITS + sum(cr(c) for c, (t, l) in place.items() if l == "S")
    sbu = sum(cr(c) for c, (t, l) in place.items() if l == "B")
    if total < 120 or transfer > 84 or sbu < 36: errs.append(f"degree totals {total}/{transfer}/{sbu}")
    last = max(t for t, l in place.values())
    bad_total += len(errs)
    print(f"{res['name'][:14]:14s} courses {len(place):2d} qual {qual:2d} total {total} last {TERMS[last]:9s} waiver {str(waiver):5s} errors {len(errs)}")
    for e in errs[:6]: print("      ", e)
print("TOTAL ERRORS:", bad_total, "in", len(plans), "plans")
