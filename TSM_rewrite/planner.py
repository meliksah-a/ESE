#!/usr/bin/env python3
"""Self-contained SCCC -> SBU TSM -> SBU CompE schedule planner, verifier, and bug auditor.

Reads ONLY ./inputs/{roster,undergrad_restrictions,program}.txt and writes ONLY inside this folder:
  ./all_available_schedules.txt
  ./transfer_results_v4/{schedules_v4.json,matrix_v4.json}
(Matches the schema expected by the unedited ./browse_schedules.py copy.)

Fixes all three bugs from the earlier v4/AMS planners:
  1. Every auxiliary var (peak, exc_t, over_math, hi_ce, lo_ce, ec, prereq alt booleans) is
     EXACTLY bound (AddMaxEquality / AddMinEquality / two-way reification).
  2. Enumeration uses exact x-only no-good cuts (zero duplicate callbacks, zero max_skip starvation).
  3. Buckets explicitly cover previously omitted valid regions (S4 used, actual seqB==1 3-sem physics,
     peak 16-19, waste>0, optGE for 124/physB/hard configs, GE outside SCCC main, noT pk13 ex12>4).
"""
import argparse, collections, json, multiprocessing as mp, os, re, sys, time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from ortools.sat.python import cp_model

HERE = Path(__file__).resolve().parent
INP = HERE / "inputs"
OUT_DIR = HERE / "transfer_results_v4"

TERMS = ["Fall 1", "Winter 1", "Spring 1", "Summer 1", "Fall 2", "Winter 2", "Spring 2", "Summer 2",
         "Fall 3", "Winter 3", "Spring 3", "Summer 3", "Fall 4", "Winter 4", "Spring 4", "Summer 4", "Fall 5"]
SEAS = ["Fall", "Winter", "Spring", "Summer", "Fall", "Winter", "Spring", "Summer",
        "Fall", "Winter", "Spring", "Summer", "Fall", "Winter", "Spring", "Summer", "Fall"]
PHASE = ["SCCC"] * 6 + ["TSM"] * 2 + ["COMPE"] * 9
NT = len(TERMS)
WINTER = [t for t in range(NT) if SEAS[t] == "Winter"]
SUMMER = [t for t in range(NT) if SEAS[t] == "Summer"]
FS = [t for t in range(NT) if SEAS[t] in ("Fall", "Spring")]
MIN12, OPT_FS, SPRING2, SUMMER3, SUMMER4 = [2, 4, 6, 8, 10, 12, 14], 16, 6, 11, 15
BASE_CR, FS_CAP, SUM_CAP, WIN_CAP = 14, 19, 9, 4
TOT_MIN, MAX_XFER, SBU_MIN, ADM_MIN, ESE_TSM_MAX = 120, 84, 36, 10, 3
STANDING = {3: 56, 4: 85}
HARD_CORE = ("MAT 132", "PHY 131")
HARD_DEF = HARD_CORE + ("MAT 203", "MAT 303", "PHY 132", "PHY 125", "PHY 126", "PHY 127")
HARD_WIDE = HARD_DEF + ("ESE 305",)
REQ_ESE = ["ESE 123", "ESE 118", "ESE 271", "ESE 272", "ESE 305", "ESE 280", "ESE 345", "ESE 382", "ESE 440",
           "ESE 441", "ESE 122", "ESE 306", "ESE 124", "ESE 224", "ESE 333", "ESE 344", "ESE 301", "ESE 300"]
REQ_EL = [355, 375, 381, 356, 323]
EXTRA_EL = sorted([327, 337, 342, 343, 346, 358, 360, 388, 457])
EXTRA_IDS = [f"ESE {n}" for n in EXTRA_EL]
EL_IDS = [f"ESE {n}" for n in REQ_EL + EXTRA_EL]
EL_CR = {355: 4, 381: 4}
USER_PRE = {"ESE 346": ("course", "ESE 306")}
ALIASES = {"ESE 218": "ESE 118"}
DONE0 = {"WRT 102", "SPN 111", "COM 100", "MAT 120X", "TCE 100"}
GE = ["HUM", "GLO", "USA", "ARTS", "SBS"]
GE_IDS = [f"GE-{g}" for g in GE]
GE_NAME = {"HUM": "ENG 102", "GLO": "HIS 101/102", "USA": "HIS 103/104", "ARTS": "Arts elective", "SBS": "SOC 101"}
TSM_FILL = {"CSE 114": 4, "ISE 218": 3, "EST 194": 3, "EST 202": 3, "EST 100": 3, "EST 106": 3, "EST 291": 3, "EST 305": 3}
CODE_RE = re.compile(r"\b([A-Z]{3})\s*(\d{3})\b")
TRUE = ("true",)


def parse_clause(c):
    c = re.sub(r"\s*(?:,\s*)?or\s+(?:similar\s+or\s+)?equivalent\b", "", c, flags=re.I)
    s = re.sub(r",\s*or\s+", " or ", re.sub(r",\s*and\s+", " and ", c)).replace(",", " and ")
    alts = []
    for a in re.split(r"\s+or\s+", s):
        if re.search(r"permission|approval", a, re.I):
            continue
        atoms = []
        for p in re.split(r"\s+and\s+", a):
            cs = [f"{x} {y}" for x, y in CODE_RE.findall(p)]
            atoms.append(TRUE if not cs else ("course", cs[0]) if len(cs) == 1 else ("and", [("course", z) for z in cs]))
        alts.append(("and", atoms))
    return ("or", alts) if alts else TRUE


def parse_req(txt):
    t = (txt or "").strip()
    return TRUE if not t or t.lower() == "none" else ("and", [parse_clause(c) for c in t.split(";") if c.strip()])


def load_data():
    off = {}
    for ln in (INP / "roster.txt").read_text().splitlines():
        m = re.match(r"\s*(Summer|Fall|Spring)\s*:\s*(.*)", ln)
        if m:
            for a, b in CODE_RE.findall(m.group(2)):
                off.setdefault(f"{a} {b}", set()).add(m.group(1))
    ug, keys = {}, "course restriction|corequisite|major restriction|standing restriction|other restriction"
    for ln in (INP / "undergrad_restrictions.txt").read_text().splitlines():
        if not ln.strip().startswith("ESE"):
            continue
        ps = re.split(rf"({keys}):", ln)
        f = {ps[i]: ps[i + 1].strip().rstrip(";").strip() for i in range(1, len(ps) - 1, 2)}
        sm = re.search(r"U(\d)", f.get("standing restriction", ""))
        ug[ps[0].strip().rstrip(":").strip()] = {
            "prereq": parse_req(f.get("course restriction", "none")),
            "coreq": parse_req(f.get("corequisite", "none")),
            "major_restricted": f.get("major restriction", "no").lower().startswith("yes"),
            "standing": int(sm.group(1)) if sm else 0,
        }
    pt = (INP / "program.txt").read_text()
    body = pt[pt.find("Degree Requirements"):pt.find("\nGrading") if "\nGrading" in pt else None]
    cred = {}
    for m in re.finditer(r"^([A-Z]{3}) (\d{3}) - .+? (\d+) credits?\s*$", body, re.M):
        cred.setdefault(f"{m.group(1)} {m.group(2)}", int(m.group(3)))
    return {"offered": off, "ug": ug, "credits": cred}


def dnf(expr, plan):
    k = expr[0]
    if k == "true": return [frozenset()]
    if k == "false": return []
    if k == "course":
        c = ALIASES.get(expr[1], expr[1])
        return [frozenset([c])] if c in plan else ([frozenset()] if c in DONE0 else [])
    if k == "or":
        out = []
        for e in expr[1]: out += dnf(e, plan)
        return list(dict.fromkeys(out))
    res = [frozenset()]
    for e in expr[1]:
        res = list({a | b for a in res for b in dnf(e, plan)})
    return res


def ev(expr, done):
    k = expr[0]
    if k == "true": return True
    if k == "false": return False
    if k == "course": c = ALIASES.get(expr[1], expr[1]); return c in done or c in DONE0
    return (any if k == "or" else all)(ev(x, done) for x in expr[1])


def build_courses(data, opt):
    off, ug, cred = data["offered"], data["ug"], data["credits"]
    cross = not opt.get("no_cross", False)
    S_MAIN, S_WIN, TSMT = [2, 3, 4], [1, 5], [6, 7]
    CNW = [t for t in range(8, NT) if SEAS[t] != "Winter"]
    CFS = [t for t in CNW if SEAS[t] in ("Fall", "Spring")]
    SX, BX = ([6, 7, 11], [2, 3, 4]) if cross else ([], [])
    C = {}

    def put(cid, terms, loc, cr, cnt):
        for t in terms: C[cid]["pl"][(t, loc)] = (cr, cnt)

    def add(cid, kind="req", label=None, waste=False, qual=False, prereq=None, same=False):
        C[cid] = {"id": cid, "kind": kind, "label": label or cid, "waste": waste, "qual": qual,
                  "prereq": prereq, "same": same, "pl": {}, "standing": 0, "ese_w": {}}
        return cid

    add("MAT 131", qual=True, prereq=[[]]); put("MAT 131", [2], "S", 4, 4)
    add("MAT 132", qual=True, prereq=[["MAT 131"]]); put("MAT 132", [3], "S", 4, 4)
    if cross: put("MAT 132", [3], "B", 4, 0)
    add("MAT 200", "opt", waste=True, prereq=[["MAT 132"]]); put("MAT 200", [4], "S", 3, 3)
    for m, crb in (("MAT 203", 4), ("MAT 211", 3), ("MAT 303", 4)):
        add(m, qual=True, prereq=[["MAT 131" if m == "MAT 211" else "MAT 132"]])
        put(m, [4], "S", 4, 4); put(m, SX[:2], "S", 4, 0)
        # MAT 211 at SBU only requires MAT 131 (completed in Spring 1, t=2), so Summer 1 (t=3) is valid when cross-enrolling
        put(m, (BX[1:] if m == "MAT 211" else BX[2:]), "B", crb, 0); put(m, TSMT, "B", crb, 0); put(m, CNW, "B", crb, crb)
    add("PHY 131", "physA", qual=True, prereq=[["MAT 131"]], same=True)
    put("PHY 131", S_MAIN, "S", 4, 4); put("PHY 131", SX[:2], "S", 4, 0); put("PHY 131", BX, "B", 4, 0)
    put("PHY 131", TSMT, "B", 4, 3); put("PHY 131", CFS, "B", 4, 4)
    add("PHY 132", "physA", qual=True, prereq=[["PHY 131"]])
    put("PHY 132", [3, 4], "S", 4, 4); put("PHY 132", SX[:2], "S", 4, 0)
    if cross: put("PHY 132", [3, 4], "B", 4, 0)
    put("PHY 132", TSMT, "B", 4, 3); put("PHY 132", CFS, "B", 4, 4)
    add("CHE 131", label="CHE 131 (Suffolk: e.g. CHE 133)", prereq=[[]])
    put("CHE 131", S_MAIN, "S", 4, 4); put("CHE 131", SX[:2], "S", 4, 0); put("CHE 131", BX, "B", 4, 0)
    put("CHE 131", TSMT, "B", 4, 4); put("CHE 131", CNW, "B", 4, 4)
    if opt.get("phy_b"):
        for pid, crd, pre, lab in (("PHY 125", 3, [["MAT 131"]], False), ("PHY 127", 3, [["PHY 125"]], False),
                                   ("PHY 126", 3, [["PHY 127"]], False), ("PHY 133", 1, [[]], True), ("PHY 134", 1, [[]], True)):
            add(pid, "physB", qual=True, prereq=pre, same=(pid == "PHY 125"))
            put(pid, BX, "B", crd, 0); put(pid, TSMT, "B", crd, 0 if lab else crd); put(pid, CFS, "B", crd, crd)
    for g in GE:
        gid = f"GE-{g}"
        add(gid, "opt", label=GE_NAME[g], waste=False, prereq=[[]])
        put(gid, S_WIN, "S", 3, 0); put(gid, S_MAIN, "S", 3, 3)
        if cross: put(gid, SX + [9, 13], "S", 3, 0); put(gid, BX + S_WIN, "B", 3, 0)
        put(gid, TSMT + list(range(8, NT)), "B", 3, 0)
    if not opt.get("cse101_done"):
        add("CSE 101", "opt", waste=True, prereq=[[]])
        put("CSE 101", S_MAIN, "S", 4, 4); put("CSE 101", TSMT, "B", 4, 4); put("CSE 101", BX, "B", 4, 0)
    for i in (1, 2):
        add(f"TCE PE {i}", "opt", waste=True, prereq=[[]]); put(f"TCE PE {i}", S_MAIN, "S", 1, 1)
    for f, crd in TSM_FILL.items():
        add(f, "opt", waste=True, prereq=[[]]); put(f, TSMT, "B", crd, crd)
    pool = REQ_ESE + EL_IDS
    pids = set(C) | set(pool)
    for code in pool:
        expr = USER_PRE.get(code) or (ug[code]["prereq"] if code in ug else TRUE)
        cr = cred[code] if code in cred else EL_CR.get(int(code[4:]), 3)
        restr = bool(code in ug and ug[code]["major_restricted"] and not (opt.get("allow_124_tsm") and code == "ESE 124"))
        seas = off.get(code, set()) - ({"Summer"} if opt.get("no_tentative") and code == "ESE 118" else set())
        add(code, "req" if code in REQ_ESE else "elective", prereq=[sorted(a) for a in dnf(expr, pids)],
            qual=(code in REQ_ESE and code not in ("ESE 300", "ESE 301")))
        C[code]["standing"] = ug[code]["standing"] if code in ug else 0
        C[code]["coreq"] = [sorted(a) for a in dnf(ug[code]["coreq"], pids)] if code in ug else [[]]
        for t in range(2, NT):
            if SEAS[t] not in seas: continue
            if t in (2, 3, 4):
                ce = opt.get("cross_ese", ())
                if cross and ((ce == "all" and not restr) or (ce != "all" and code in ce)):
                    C[code]["pl"][(t, "B")] = (cr, 0)
            elif t in TSMT and not restr:
                C[code]["pl"][(t, "B")] = (cr, 0)
                if int(code[4:]) >= 300 and cr == 3:
                    C[code]["ese_w"][t] = cr
            elif t >= 8:
                C[code]["pl"][(t, "B")] = (cr, cr)
    return C


def build_model(data, opt):
    C = build_courses(data, opt)
    m = cp_model.CpModel()
    x = {(c["id"], t, l): m.NewBoolVar(f"x_{c['id']}_{t}{l}")
         for c in C.values() for (t, l) in c["pl"] if not (opt.get("no_f5") and t == OPT_FS)}
    by_c = collections.defaultdict(list)
    for (cid, t, l), v in x.items(): by_c[cid].append((t, l, v))
    done = lambda p, t, inc=False: sum(v for (s, _, v) in by_c.get(p, []) if (s <= t if inc else s < t))
    here = lambda p, t: sum(v for (s, _, v) in by_c.get(p, []) if s == t)
    def reify_pos(expr, upper, tag):
        b = m.NewBoolVar(tag)
        m.Add(expr >= 1).OnlyEnforceIf(b)
        m.Add(expr <= 0).OnlyEnforceIf(b.Not())
        return b

    w = m.NewBoolVar("w")
    if opt.get("no_waiver"): m.Add(w == 0)
    seqB = m.NewBoolVar("seqB")
    if not opt.get("phy_b"): m.Add(seqB == 0)
    if opt.get("force_phys_b") is True: m.Add(seqB == 1)
    elif opt.get("force_phys_b") is False: m.Add(seqB == 0)

    sel = {}
    for cid, c in C.items():
        tot_v = sum(v for _, _, v in by_c.get(cid, []))
        k = c["kind"]
        if k == "physA": m.Add(tot_v == 1 - seqB)
        elif k == "physB": m.Add(tot_v == seqB)
        elif k == "req": m.Add(tot_v == 1)
        elif k == "opt": m.Add(tot_v <= 1)
        elif int(cid[4:]) in REQ_EL: m.Add(tot_v == 1)
        else:
            s = m.NewBoolVar(f"s_{cid}")
            m.Add(tot_v == s)
            sel[cid] = s
    m.Add(sum(sel.values()) == 7 - len(REQ_EL))
    m.Add(here("MAT 131", 2) == 1)
    m.Add(here("MAT 132", 3) == 1)
    if opt.get("no_calc2_sbu") and ("MAT 132", 3, "B") in x: m.Add(x["MAT 132", 3, "B"] == 0)
    if opt.get("force_calc2_sbu") and ("MAT 132", 3, "B") in x: m.Add(x["MAT 132", 3, "B"] == 1)
    elif opt.get("force_calc2_sbu"): m.Add(0 == 1)

    # Prerequisites (EXACT two-way reification when multiple alts -> zero unbound bool vars!)
    p_cache = {}
    def p_ok(p, t, inc):
        key = (p, t, inc)
        if key not in p_cache:
            d = done(p, t, inc)
            p_cache[key] = 0 if isinstance(d, int) else reify_pos(d, 1, f"po_{p}_{t}{int(inc)}")
        return p_cache[key]

    for (cid, t, l), xv in x.items():
        c = C[cid]
        if cid == "ESE 300":
            m.Add(done("ESE 280", t) + w >= xv)
        elif c["prereq"] == []:
            m.Add(xv == 0)
        elif c["prereq"] not in (None, [[]]):
            if len(c["prereq"]) == 1:
                for p in c["prereq"][0]: m.Add(done(p, t, c["same"]) >= xv)
            else:
                alts = []
                for ai, alt in enumerate(c["prereq"]):
                    oks = [p_ok(p, t, c["same"]) for p in alt]
                    if any(isinstance(o, int) and o == 0 for o in oks): continue
                    if not oks: alts = None; break
                    b = m.NewBoolVar(f"alt_{cid}_{t}{l}_{ai}")
                    m.AddBoolAnd(oks).OnlyEnforceIf(b)
                    m.AddBoolOr([o.Not() for o in oks]).OnlyEnforceIf(b.Not())
                    alts.append(b)
                if alts is not None: m.Add(sum(alts) >= 1).OnlyEnforceIf(xv)
        if c["standing"]:
            earned = BASE_CR + sum(C[p]["pl"][(s, ll)][0] * vv for (p, s, ll), vv in x.items() if s < t)
            m.Add(earned >= STANDING[c["standing"]] * xv)
        if cid == "ESE 440":
            m.Add(sum(done(e, t) for e in EL_IDS if e in C) >= 2 * xv)
        cq = c.get("coreq")
        if cq == []:
            m.Add(xv == 0)
        elif cq not in (None, [[]]):
            if len(cq) == 1:
                for p in cq[0]: m.Add(done(p, t, True) >= xv)
            else:
                calts = []
                for ai, alt in enumerate(cq):
                    oks = [p_ok(p, t, True) for p in alt]
                    if any(isinstance(o, int) and o == 0 for o in oks): continue
                    if not oks: calts = None; break
                    b = m.NewBoolVar(f"calt_{cid}_{t}{l}_{ai}")
                    m.AddBoolAnd(oks).OnlyEnforceIf(b)
                    m.AddBoolOr([o.Not() for o in oks]).OnlyEnforceIf(b.Not())
                    calts.append(b)
                if calts is not None: m.Add(sum(calts) >= 1).OnlyEnforceIf(xv)

    if opt.get("phy_b"):
        for t in range(NT):
            m.Add(here("PHY 133", t) == here("PHY 125", t))
            m.Add(here("PHY 134", t) == here("PHY 126", t))
    for t in range(NT):
        if any(k[0] in ("ESE 280", "ESE 440") and k[1] == t for k in x):
            m.Add(here("ESE 280", t) == here("ESE 440", t)).OnlyEnforceIf(w)

    # Term loads + EXACT ec[6]/ec[7] bindings
    tot = [sum(C[c]["pl"][(tt, l)][0] * v for (c, tt, l), v in x.items() if tt == t) for t in range(NT)]
    ese_cap = opt.get("ese_tsm", ESE_TSM_MAX)
    w6 = sum(C[c]["ese_w"][6] * v for (c, tt, l), v in x.items() if tt == 6 and 6 in C[c]["ese_w"])
    w7 = sum(C[c]["ese_w"][7] * v for (c, tt, l), v in x.items() if tt == 7 and 7 in C[c]["ese_w"])
    ec6 = m.NewIntVar(0, ese_cap, "ec6")
    ec7 = m.NewIntVar(0, ese_cap, "ec7")
    m.AddMinEquality(ec6, [ese_cap, w6])
    m.AddMinEquality(ec7, [ese_cap - ec6, w7])
    cnt = [
        sum(C[c]["pl"][(tt, l)][1] * v for (c, tt, l), v in x.items() if tt == t and not (t in (6, 7) and C[c]["ese_w"]))
        + (ec6 if t == 6 else ec7 if t == 7 else 0)
        for t in range(NT)
    ]

    for t in range(1, NT):
        cap = opt.get("spring2_cap", FS_CAP) if t == SPRING2 else FS_CAP if t in FS else SUM_CAP if t in SUMMER else WIN_CAP
        m.Add(tot[t] <= cap)
    for t in WINTER: m.Add(sum(v for (c, tt, l), v in x.items() if tt == t) <= 1)
    hard = set(opt.get("hard_set", ()))
    if hard:
        for t in SUMMER: m.Add(sum(v for (c, tt, l), v in x.items() if tt == t and c in hard) <= 1)
    for t in MIN12:
        if not (t == SPRING2 and opt.get("spring2_zero")): m.Add(cnt[t] >= 12)

    if opt.get("no_f5"):
        u5 = 0
    else:
        u5 = m.NewBoolVar("u5")
        f5_cnt = sum(v for (c, t, l), v in x.items() if t == OPT_FS)
        m.Add(f5_cnt >= 1).OnlyEnforceIf(u5)
        m.Add(f5_cnt == 0).OnlyEnforceIf(u5.Not())
        m.Add(cnt[OPT_FS] >= 12 * u5)
        if opt.get("force_f5") is True: m.Add(u5 == 1)
        elif opt.get("force_f5") is False: m.Add(u5 == 0)

    if opt.get("force_s4_free"): m.Add(tot[SUMMER4] == 0)
    if opt.get("force_s4_used"): m.Add(tot[SUMMER4] >= 1)
    if opt.get("force_s3_free"): m.Add(tot[SUMMER3] == 0)
    if opt.get("force_s3_used"): m.Add(tot[SUMMER3] >= 1)
    if opt.get("min_spring2") is not None: m.Add(tot[SPRING2] >= opt["min_spring2"])
    if opt.get("zero_waste"):
        for (c, t, l), v in x.items():
            if C[c]["waste"]: m.Add(v == 0)
    if opt.get("force_waste"):
        m.Add(sum(C[c]["pl"][(t, l)][0] * v for (c, t, l), v in x.items() if C[c]["waste"]) >= 1)
    if opt.get("no_ge_outside_sccc_main"):
        for (c, t, l), v in x.items():
            if c in GE_IDS and not (l == "S" and t in (2, 3, 4)): m.Add(v == 0)
    if opt.get("min_ge_outside_sccc"):
        m.Add(sum(v for (c, t, l), v in x.items() if c in GE_IDS and not (l == "S" and t in (2, 3, 4))) >= opt["min_ge_outside_sccc"])
    if opt.get("no_extra_ge"):
        for (c, t, l), v in x.items():
            if c in GE_IDS: m.Add(v == 0)
    if opt.get("min_ge"):
        m.Add(sum(v for (c, t, l), v in x.items() if c in GE_IDS) >= opt["min_ge"])
    if opt.get("force_pair") is not None:
        ps = set(opt["force_pair"])
        for eid, sv in sel.items(): m.Add(sv == (1 if eid in ps else 0))

    # Degree & visiting constraints
    allc = lambda fn: sum(C[c]["pl"][(t, l)][0] * v for (c, t, l), v in x.items() if fn(t, l))
    m.Add(BASE_CR + allc(lambda t, l: True) >= TOT_MIN)
    m.Add(BASE_CR + allc(lambda t, l: l == "S") <= MAX_XFER)
    m.Add(allc(lambda t, l: l == "B") >= SBU_MIN)
    m.Add(sum(C[c]["pl"][(t, l)][0] * v for (c, t, l), v in x.items() if C[c]["qual"] and l == "B" and t <= SPRING2) >= ADM_MIN)
    if opt.get("visit_caps"):
        m.Add(sum(C[c]["pl"][(tt, l)][0] * v for (c, tt, l), v in x.items() if l == "B" and tt < 6) <= 24)
        for tfs in (2, 4): m.Add(sum(C[c]["pl"][(tt, l)][0] * v for (c, tt, l), v in x.items() if l == "B" and tt == tfs) <= 9)

    # EXACTLY BOUND metric auxiliary variables (AddMaxEquality / AddMinEquality — ZERO floating slack!)
    fs_act = [t for t in (2, 4, 6, 8, 10, 12, 14, 16) if not (opt.get("no_f5") and t == 16)]
    if opt.get("max_fs_load") is not None:
        for t in fs_act:
            if t != SPRING2 or opt.get("cap_includes_spring2"):
                m.Add(tot[t] <= opt["max_fs_load"])
    peak = m.NewIntVar(0, 30, "peak")
    m.AddMaxEquality(peak, [tot[t] for t in fs_act])
    if opt.get("min_peak") is not None: m.Add(peak >= opt["min_peak"])
    if opt.get("max_peak") is not None: m.Add(peak <= opt["max_peak"])

    exc = []
    for t in fs_act:
        e = m.NewIntVar(0, 15, f"exc_{t}")
        m.AddMaxEquality(e, [0, tot[t] - 12])
        exc.append(e)
    ex12 = sum(exc)
    if opt.get("max_excess12") is not None: m.Add(ex12 <= opt["max_excess12"])
    if opt.get("min_excess12") is not None: m.Add(ex12 >= opt["min_excess12"])

    om = []
    for t in range(1, NT):
        mc = sum(v for (c, tt, l), v in x.items() if tt == t and c in ("MAT 200", "MAT 203", "MAT 211", "MAT 303"))
        if not isinstance(mc, int):
            o = m.NewIntVar(0, 4, f"om_{t}")
            m.AddMaxEquality(o, [0, mc - 2])
            om.append(o)

    hi_ce, lo_ce = m.NewIntVar(0, 30, "hi_ce"), m.NewIntVar(0, 30, "lo_ce")
    if opt.get("no_f5"):
        ce_list = [tot[t] for t in (8, 10, 12, 14)]
    else:
        f5_m = m.NewIntVar(0, 30, "f5_m")
        m.Add(f5_m == tot[16]).OnlyEnforceIf(u5)
        m.Add(f5_m == tot[8]).OnlyEnforceIf(u5.Not())
        ce_list = [tot[8], tot[10], tot[12], tot[14], f5_m]
    m.AddMaxEquality(hi_ce, ce_list)
    m.AddMinEquality(lo_ce, ce_list)

    calc2 = x["MAT 132", 3, "B"] if ("MAT 132", 3, "B") in x else 0
    waste = sum(C[c]["pl"][(t, l)][0] * v for (c, t, l), v in x.items() if C[c]["waste"])
    ge_used = sum(v for (c, t, l), v in x.items() if c in GE_IDS)
    ctx = {"C": C, "x": x, "sel": sel, "w": w, "seqB": seqB, "u5": u5, "tot": tot,
           "calc2": calc2, "waste": waste, "ge_used": ge_used, "peak": peak, "ex12": ex12,
           "om": sum(om), "s4": tot[SUMMER4], "s3": tot[SUMMER3], "win": sum(tot[t] for t in WINTER),
           "spread": hi_ce - lo_ce}
    return m, ctx


def extract(solver, ctx, opt, cfg, bucket):
    C = ctx["C"]
    plan = {tn: [] for tn in TERMS}
    for (c, t, l), v in ctx["x"].items():
        if solver.Value(v): plan[TERMS[t]].append([c, l])
    for k in plan: plan[k].sort()
    fs_t = [2, 4, 6, 8, 10, 12, 14, 16]
    tot_t = [sum(C[c]["pl"][(t, l)][0] for c, l in plan[TERMS[t]]) for t in range(NT)]
    used_fs = [tot_t[t] for t in fs_t if tot_t[t] > 0]
    used_ce = [tot_t[t] for t in (8, 10, 12, 14, 16) if tot_t[t] > 0]
    ge_list = sorted(c for t in range(NT) for c, _ in plan[TERMS[t]] if c in GE_IDS)
    xfer = BASE_CR + sum(C[c]["pl"][(t, l)][0] for t in range(NT) for c, l in plan[TERMS[t]] if l == "S")
    tot_cr = BASE_CR + sum(tot_t)
    courses_json = {cid: {"label": c["label"], "waste": c["waste"], "qual": c["qual"],
                          "pl": {f"{t}|{l}": list(v) for (t, l), v in c["pl"].items()},
                          "ese_w": {str(t): v for t, v in c["ese_w"].items()}} for cid, c in C.items()}
    return {
        "config": cfg, "bucket": bucket, "plan": plan, "waiver": bool(solver.Value(ctx["w"])),
        "phys_b": bool(solver.Value(ctx["seqB"])), "last_term": TERMS[max(t for t in range(NT) if plan[TERMS[t]])],
        "used_f5": tot_t[16] > 0, "s3_cr": tot_t[SUMMER3], "s4_cr": tot_t[SUMMER4], "sp2_cr": tot_t[SPRING2],
        "winter_cr": sum(tot_t[t] for t in WINTER), "summer_cr": sum(tot_t[t] for t in SUMMER),
        "fs_loads": {TERMS[t]: tot_t[t] for t in fs_t if tot_t[t] > 0},
        "peak_fs": max(used_fs), "excess_over_12": sum(max(0, v - 12) for v in used_fs),
        "spread_ce": max(used_ce) - min(used_ce), "total_cr": tot_cr, "transfer_cr": xfer, "sbu_cr": tot_cr - xfer,
        "sbu_qual": sum(C[c]["pl"][(t, l)][0] for t in range(SPRING2 + 1) for c, l in plan[TERMS[t]] if C[c]["qual"] and l == "B"),
        "waste_cr": sum(C[c]["pl"][(t, l)][0] for t in range(NT) for c, l in plan[TERMS[t]] if C[c]["waste"]),
        "ge_used": len(ge_list), "ge_list": ge_list,
        "extra_electives": sorted(c for t in range(NT) for c, _ in plan[TERMS[t]] if c in EXTRA_IDS),
        "pre_ese": sorted({c for t in range(6) for c, l in plan[TERMS[t]] if c.startswith("ESE") and l == "B"}),
        "ese124": next(f"{TERMS[t]}@{l}" for t in range(NT) for c, l in plan[TERMS[t]] if c == "ESE 124"),
        "calc2_sbu": any(c == "MAT 132" and loc == "B" for c, loc in plan["Summer 1"]),
        "tent_118_summer": any(c == "ESE 118" and SEAS[t] == "Summer" for t in range(NT) for c, _ in plan[TERMS[t]]),
        "options": {k: (list(v) if isinstance(v, (set, tuple, frozenset)) else v) for k, v in opt.items()},
        "courses": courses_json,
    }


def plan_sig(r):
    ti = {n: i for i, n in enumerate(TERMS)}
    return tuple(sorted((c, ti[tn], l) for tn in TERMS for c, l in r["plan"][tn]))


def x_sig(solver, x):
    return tuple(sorted(k for k, v in x.items() if solver.Value(v)))


def solve_opt(data, opt, mode, cfg, limit_s=20, num_workers=1):
    m, ctx = build_model(data, opt)
    stages = ([("Calc2@SBU", ctx["calc2"]), ("S4", ctx["s4"]), ("waste", ctx["waste"]), ("peak", ctx["peak"]),
               ("ex12", ctx["ex12"]), ("spread", ctx["spread"]), ("math_ov", ctx["om"]), ("GE", ctx["ge_used"]),
               ("win", ctx["win"]), ("S3", ctx["s3"]), ("F5", ctx["u5"])]
              if mode == "balanced" else
              [("Calc2@SBU", ctx["calc2"]), ("S4", ctx["s4"]), ("F5", ctx["u5"]), ("waste", ctx["waste"]),
               ("peak", ctx["peak"]), ("ex12", ctx["ex12"]), ("spread", ctx["spread"]), ("math_ov", ctx["om"]),
               ("GE", ctx["ge_used"]), ("S3", ctx["s3"])])
    sv = cp_model.CpSolver()
    sv.parameters.max_time_in_seconds, sv.parameters.num_workers = limit_s, num_workers
    log = []
    for nm, expr in stages:
        if isinstance(expr, int):
            log.append((nm, expr, True)); continue
        m.Minimize(expr)
        st = sv.Solve(m)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): return None
        val = round(sv.ObjectiveValue())
        log.append((nm, val, st == cp_model.OPTIMAL))
        m.Add(expr <= val)
    res = extract(sv, ctx, opt, cfg, mode)
    res["stages"] = log
    return res


_G_DATA = None
_G_BASE = None
_G_BUCKETS = None
_G_PRIOR_BY_PAIR = None
_G_OFF = None
_G_UG = None


def _opt_worker(args_t):
    key, mode, opt = args_t
    return key, mode, solve_opt(_G_DATA, opt, mode, key, 18, 1)


def _pair_worker(pair):
    """GIL-free worker: owns ONE disjoint extra-elective pair across ALL buckets (zero locks, zero cross-pair dups)."""
    data, base, buckets = _G_DATA, _G_BASE, _G_BUCKETS
    seen_p = set(_G_PRIOR_BY_PAIR.get(pair, ()))
    per_b = {}
    stats_p = {}
    for bi, (ckey, blab, bex, quota) in enumerate(buckets):
        # Oversample slightly per pair so buckets still hit 100% quota even when some pairs are infeasible
        per = max(4, (quota + 17) // 18)
        s_opt = {**base, **bex, "force_pair": pair}
        m, ctx = build_model(data, s_opt)
        x = ctx["x"]
        xkeys = set(x.keys())
        for sig in seen_p:
            if all(k in xkeys for k in sig):
                s_set = set(sig)
                m.AddBoolOr([v.Not() if k in s_set else v for k, v in x.items()])
        sv = cp_model.CpSolver()
        sv.parameters.num_workers = 1
        local, done_all, timed_out = [], False, False
        deadline = time.time() + 1.5
        while len(local) < per:
            rem_t = deadline - time.time()
            if rem_t <= 0.02:
                timed_out = True; break
            sv.parameters.max_time_in_seconds = max(0.2, min(1.0, rem_t))
            st = sv.Solve(m)
            if st == cp_model.INFEASIBLE:
                done_all = True; break
            if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                timed_out = True; break
            sig = x_sig(sv, x)
            seen_p.add(sig)
            local.append((sig, extract(sv, ctx, s_opt, ckey, blab)))
            s_set = set(sig)
            m.AddBoolOr([v.Not() if k in s_set else v for k, v in x.items()])
        if local:
            per_b[bi] = local
        stats_p[bi] = (done_all, timed_out)
    return pair, per_b, stats_p


def _verify_chunk_mp(args_t):
    chunk, start_idx = args_t
    return _verify_chunk(_G_OFF, _G_UG, chunk, start_idx)


def enum_all_buckets_parallel(data, base, buckets, cap_extra, seen_sigs, seen_by_pair, pair_counts, workers):
    """36-way pair-partitioned ProcessPoolExecutor: true 100% multi-core saturation, zero GIL, zero locks."""
    global _G_DATA, _G_BASE, _G_BUCKETS, _G_PRIOR_BY_PAIR
    all_pairs = [tuple(sorted((EXTRA_IDS[i], EXTRA_IDS[j]))) for i in range(len(EXTRA_IDS)) for j in range(i + 1, len(EXTRA_IDS))]
    _G_DATA, _G_BASE, _G_BUCKETS = data, base, buckets
    _G_PRIOR_BY_PAIR = {p: frozenset(seen_by_pair[p]) for p in all_pairs}
    ctx = mp.get_context("fork")
    by_b_by_p = [collections.defaultdict(list) for _ in range(len(buckets))]
    ex_b = [True] * len(buckets)
    to_b = [False] * len(buckets)
    with ProcessPoolExecutor(max_workers=workers, mp_context=ctx) as pool:
        for pair, per_b, stats_p in pool.map(_pair_worker, all_pairs):
            for bi, items in per_b.items():
                by_b_by_p[bi][pair] = items
            for bi, (done_all, timed_out) in stats_p.items():
                if not done_all: ex_b[bi] = False
                if timed_out: to_b[bi] = True

    # Deterministic round-robin merge across all 36 pairs for each bucket
    all_out, bstats, total_acc = [], [], 0
    for bi, (ckey, blab, _bx, quota) in enumerate(buckets):
        out_b = []
        p_lists = [by_b_by_p[bi][p] for p in sorted(by_b_by_p[bi], key=lambda pp: (pair_counts.get(pp, 0), pp))]
        max_len = max((len(lst) for lst in p_lists), default=0)
        for j in range(max_len):
            if len(out_b) >= quota or total_acc >= cap_extra: break
            for lst in p_lists:
                if len(out_b) >= quota or total_acc >= cap_extra: break
                if j >= len(lst): continue
                sig, rec = lst[j]
                if sig in seen_sigs: continue
                seen_sigs.add(sig)
                sp = tuple(sorted(c for c, _, _ in sig if c in EXTRA_IDS))
                seen_by_pair[sp].add(sig)
                pair_counts[sp] += 1
                out_b.append(rec)
                total_acc += 1
        all_out.extend(out_b)
        status = "capped" if len(out_b) >= quota else ("exhausted" if (ex_b[bi] and not to_b[bi]) else "timeout")
        bstats.append((ckey, blab, len(out_b), quota, status))
    return all_out, bstats


def _verify_chunk(off, ug, chunk, start_idx):
    bad, local_sigs, err_msgs = 0, [], []
    manual = {"MAT 132": (["MAT 131"], False), "MAT 200": (["MAT 132"], False), "MAT 203": (["MAT 132"], False),
              "MAT 211": (["MAT 131"], False), "MAT 303": (["MAT 132"], False), "PHY 131": (["MAT 131"], True),
              "PHY 132": (["PHY 131"], False), "PHY 125": (["MAT 131"], True), "PHY 127": (["PHY 125"], False),
              "PHY 126": (["PHY 127"], False)}
    for offset, r in enumerate(chunk):
        idx = start_idx + offset
        errs, P, spec, opt = [], r["plan"], r["courses"], r["options"]
        local_sigs.append(plan_sig(r))
        pl = {}
        for t, tn in enumerate(TERMS):
            for c, l in P[tn]:
                if c in pl: errs.append(f"{c} dup")
                pl[c] = (t, l)
        cr = lambda c: spec[c]["pl"][f"{pl[c][0]}|{pl[c][1]}"][0]
        cnt = lambda c: spec[c]["pl"][f"{pl[c][0]}|{pl[c][1]}"][1]
        pb = r["phys_b"]
        need = REQ_ESE + ["MAT 131", "MAT 132", "MAT 203", "MAT 211", "MAT 303", "CHE 131"]
        need += ["PHY 125", "PHY 126", "PHY 127", "PHY 133", "PHY 134"] if pb else ["PHY 131", "PHY 132"]
        for c in need:
            if c not in pl: errs.append(f"missing {c}")
        el = [c for c in pl if c.startswith("ESE") and c not in REQ_ESE]
        if len(el) != 7 or not all(f"ESE {n}" in el for n in REQ_EL): errs.append("electives")
        if pl.get("MAT 131") != (2, "S") or pl.get("MAT 132", (9,))[0] != 3: errs.append("MAT131/132")
        if opt.get("no_calc2_sbu") and pl.get("MAT 132") == (3, "B"): errs.append("calc2@SBU")
        if opt.get("force_calc2_sbu") and pl.get("MAT 132") != (3, "B"): errs.append("force_calc2_sbu")
        ce = opt.get("cross_ese", ())
        for c, (t, l) in pl.items():
            if f"{t}|{l}" not in spec[c]["pl"]: errs.append(f"bad slot {c}")
            if c.startswith("ESE"):
                if l != "B" or SEAS[t] not in off.get(c, set()): errs.append(f"ESE off {c}")
                if opt.get("no_tentative") and c == "ESE 118" and SEAS[t] == "Summer": errs.append("118sum")
                if t < 6 and not (ce == "all" or c in ce): errs.append(f"preSp2 {c}")
                if 6 <= t < 8 and c in ug and ug[c]["major_restricted"] and not (c == "ESE 124" and opt.get("allow_124_tsm")):
                    errs.append(f"TSM restr {c}")
            if opt.get("no_cross") and ((PHASE[t] == "SCCC") == (l == "B")): errs.append(f"cross {c}")
        wvr = "ESE 300" in pl and "ESE 280" in pl and pl["ESE 300"][0] <= pl["ESE 280"][0]
        if wvr and opt.get("no_waiver"): errs.append("waiver forbidden")
        if wvr and not (pl["ESE 280"][0] == pl["ESE 440"][0] and pl["ESE 300"][0] < pl["ESE 440"][0]): errs.append("waiver")
        if pb and (pl["PHY 133"][0] != pl["PHY 125"][0] or pl["PHY 134"][0] != pl["PHY 126"][0]): errs.append("labs")
        if opt.get("force_phys_b") is True and not pb: errs.append("force_phys_b=True")
        if opt.get("force_phys_b") is False and pb: errs.append("force_phys_b=False")
        for c, (t, l) in pl.items():
            dn = {p for p, (s, _) in pl.items() if s < t}
            sm = {p for p, (s, _) in pl.items() if s <= t}
            if c in manual:
                for p in manual[c][0]:
                    if p not in (sm if manual[c][1] else dn): errs.append(f"{c} pre {p}")
            if c in ug or c in USER_PRE:
                ex = USER_PRE.get(c) or ug[c]["prereq"]
                if not ev(TRUE if (c == "ESE 300" and wvr) else ex, dn): errs.append(f"{c} ug pre")
            if c in ug and not ev(ug[c]["coreq"], sm): errs.append(f"{c} coreq")
            if c in ug and ug[c]["standing"] and BASE_CR + sum(cr(p) for p in dn) < STANDING[ug[c]["standing"]]:
                errs.append(f"{c} stand")
            if c == "ESE 440" and sum(1 for p in dn if p in el) < 2: errs.append("440 el")
        eu = 0
        tot_by_t = [0] * NT
        for t, tn in enumerate(TERMS):
            cs = [c for c, _ in P[tn]]
            tot_t = sum(cr(c) for c in cs)
            tot_by_t[t] = tot_t
            cap = opt.get("spring2_cap", FS_CAP) if t == SPRING2 else FS_CAP if t in FS else SUM_CAP if t in SUMMER else WIN_CAP
            if t and tot_t > cap: errs.append(f"{tn} cap")
            if t in WINTER and len(cs) > 1: errs.append(f"{tn} >1 win")
            if t in SUMMER and sum(1 for c in cs if c in set(opt.get("hard_set", ()))) > 1: errs.append(f"{tn} hard")
            n = sum(cnt(c) for c in cs if not (t in (6, 7) and spec[c]["ese_w"]))
            if t in (6, 7):
                ese = sum(spec[c]["ese_w"].get(str(t), 0) for c in cs if spec[c]["ese_w"])
                eu += ese; n += min(ese, max(0, opt.get("ese_tsm", ESE_TSM_MAX) - (eu - ese)))
            if t in MIN12 and not (t == SPRING2 and opt.get("spring2_zero")) and n < 12: errs.append(f"{tn} <12")
            if t == OPT_FS and cs and n < 12: errs.append("F5 <12")
        if opt.get("visit_caps"):
            if sum(cr(c) for c, (t, l) in pl.items() if l == "B" and t < 6) > 24: errs.append("vc24")
            for tfs in (2, 4):
                if sum(cr(c) for c, (t, l) in pl.items() if l == "B" and t == tfs) > 9: errs.append(f"vc9 {tfs}")
        # Bucket option constraints & stored-metric consistency
        fs_act = [t for t in (2, 4, 6, 8, 10, 12, 14, 16) if not (opt.get("no_f5") and t == 16)]
        calc_peak = max(tot_by_t[t] for t in fs_act)
        calc_ex12 = sum(max(0, tot_by_t[t] - 12) for t in fs_act)
        used_ce = [tot_by_t[t] for t in (8, 10, 12, 14, 16) if tot_by_t[t] > 0]
        calc_sprd = max(used_ce) - min(used_ce)
        calc_waste = sum(cr(c) for c in pl if spec[c]["waste"])
        ge_used_list = [c for c in pl if c in GE_IDS]
        ge_out = sum(1 for c in ge_used_list if not (pl[c][1] == "S" and pl[c][0] in (2, 3, 4)))
        if opt.get("max_fs_load") is not None:
            for t in fs_act:
                if (t != SPRING2 or opt.get("cap_includes_spring2")) and tot_by_t[t] > opt["max_fs_load"]:
                    errs.append(f"max_fs_load {t}")
        if opt.get("min_peak") is not None and calc_peak < opt["min_peak"]: errs.append("min_peak")
        if opt.get("max_peak") is not None and calc_peak > opt["max_peak"]: errs.append("max_peak")
        if opt.get("min_excess12") is not None and calc_ex12 < opt["min_excess12"]: errs.append("min_excess12")
        if opt.get("max_excess12") is not None and calc_ex12 > opt["max_excess12"]: errs.append("max_excess12")
        if opt.get("force_f5") is True and tot_by_t[OPT_FS] == 0: errs.append("force_f5=True")
        if opt.get("force_f5") is False and tot_by_t[OPT_FS] > 0: errs.append("force_f5=False")
        if opt.get("force_s4_free") and tot_by_t[SUMMER4] != 0: errs.append("force_s4_free")
        if opt.get("force_s4_used") and tot_by_t[SUMMER4] == 0: errs.append("force_s4_used")
        if opt.get("force_s3_free") and tot_by_t[SUMMER3] != 0: errs.append("force_s3_free")
        if opt.get("force_s3_used") and tot_by_t[SUMMER3] == 0: errs.append("force_s3_used")
        if opt.get("min_spring2") is not None and tot_by_t[SPRING2] < opt["min_spring2"]: errs.append("min_spring2")
        if opt.get("zero_waste") and calc_waste != 0: errs.append("zero_waste")
        if opt.get("force_waste") and calc_waste == 0: errs.append("force_waste")
        if opt.get("no_extra_ge") and ge_used_list: errs.append("no_extra_ge")
        if opt.get("min_ge") and len(ge_used_list) < opt["min_ge"]: errs.append("min_ge")
        if opt.get("no_ge_outside_sccc_main") and ge_out > 0: errs.append("no_ge_outside_sccc_main")
        if opt.get("min_ge_outside_sccc") and ge_out < opt["min_ge_outside_sccc"]: errs.append("min_ge_outside_sccc")
        if opt.get("force_pair") is not None and sorted(c for c in pl if c in EXTRA_IDS) != sorted(opt["force_pair"]):
            errs.append("force_pair")
        qual = sum(cr(c) for c, (t, l) in pl.items() if spec[c]["qual"] and l == "B" and t <= SPRING2)
        tot_cr = BASE_CR + sum(cr(c) for c in pl)
        xfer = BASE_CR + sum(cr(c) for c, (_, l) in pl.items() if l == "S")
        if qual < ADM_MIN or tot_cr < TOT_MIN or xfer > MAX_XFER or tot_cr - xfer < SBU_MIN: errs.append("deg")
        # Stored metadata consistency
        if (r["peak_fs"], r["excess_over_12"], r["spread_ce"], r["waste_cr"], r["ge_used"],
            r["s3_cr"], r["s4_cr"], r["total_cr"], r["transfer_cr"], r["sbu_cr"], r["sbu_qual"],
            r["waiver"], r["used_f5"], r["calc2_sbu"], r["tent_118_summer"], r["phys_b"]) != (
            calc_peak, calc_ex12, calc_sprd, calc_waste, len(ge_used_list),
            tot_by_t[SUMMER3], tot_by_t[SUMMER4], tot_cr, xfer, tot_cr - xfer, qual,
            wvr, tot_by_t[OPT_FS] > 0, pl.get("MAT 132") == (3, "B"),
            "ESE 118" in pl and SEAS[pl["ESE 118"][0]] == "Summer", "PHY 125" in pl):
            errs.append("stored metric mismatch")
        if errs:
            bad += len(errs)
            if len(err_msgs) < 15: err_msgs.append(f"VERIFY ERR #{idx} [{r['config']}] {r['bucket']}: {errs[:5]}")
    return bad, local_sigs, err_msgs


def verify_all(data, plans, workers=1):
    global _G_OFF, _G_UG
    off, ug = data["offered"], data["ug"]
    if workers <= 1 or len(plans) < 200:
        bad, sigs, msgs = _verify_chunk(off, ug, plans, 1)
    else:
        _G_OFF, _G_UG = off, ug
        step = max(100, (len(plans) + workers - 1) // workers)
        chunks = [(plans[i:i + step], i + 1) for i in range(0, len(plans), step)]
        with ProcessPoolExecutor(max_workers=workers, mp_context=mp.get_context("fork")) as pool:
            res = list(pool.map(_verify_chunk_mp, chunks))
        bad = sum(b for b, _, _ in res)
        sigs = [s for _, ss, _ in res for s in ss]
        msgs = [m for _, _, ms in res for m in ms]
    for m in msgs[:15]: print(m)
    seen, dups = set(), 0
    for s in sigs:
        if s in seen: dups += 1
        seen.add(s)
    return bad + dups, dups


def audit_bugs(data, base, plans, bstats):
    """Verify all three AMS/v4 bugs are genuinely fixed."""
    # Bug 1: lock x to a single valid solution & confirm enumerate_all_solutions emits EXACTLY 1 callback!
    opt = {**base, "no_cross": True, "force_f5": True, "force_s4_free": True, "max_fs_load": 13,
           "cap_includes_spring2": True, "max_excess12": 1, "zero_waste": True, "no_extra_ge": True}
    m, ctx = build_model(data, opt)
    sv = cp_model.CpSolver(); st = sv.Solve(m)
    assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE)
    for v in ctx["x"].values(): m.Add(v == sv.Value(v))
    sv.parameters.enumerate_all_solutions = True
    class OneCB(cp_model.CpSolverSolutionCallback):
        def __init__(self): super().__init__(); self.n = 0
        def on_solution_callback(self):
            self.n += 1
            if self.n >= 50: self.StopSearch()
    cb = OneCB(); sv.Solve(m, cb)
    # Bug 3: check every previously omitted region is populated!
    regions = {
        "S4_used (s4_cr>0)": sum(1 for r in plans if r["s4_cr"] > 0),
        "3sem_phys (phys_b==True)": sum(1 for r in plans if r["phys_b"]),
        "peak_16_19": sum(1 for r in plans if r["peak_fs"] >= 16),
        "waste_gt_0": sum(1 for r in plans if r["waste_cr"] > 0),
        "124_with_GE": sum(1 for r in plans if r["config"].startswith("124") and r["ge_used"] > 0),
        "physB_with_GE": sum(1 for r in plans if r["config"].startswith("physB") and r["ge_used"] > 0),
        "hard_with_GE": sum(1 for r in plans if r["config"].startswith("hard") and r["ge_used"] > 0),
        "GE_outside_SCCC_main": sum(1 for r in plans if any(c in GE_IDS and not (l == "S" and t in (2, 3, 4)) for t, tn in enumerate(TERMS) for c, l in r["plan"][tn])),
        "noT_pk13_ex12_gt_4": sum(1 for r in plans if "noT" in r["config"] and r["peak_fs"] == 13 and r["excess_over_12"] > 4),
    }
    zero_buckets = [(c, b, g, q, st) for c, b, g, q, st in bstats if g == 0]
    pairs_check = [tuple(sorted((EXTRA_IDS[i], EXTRA_IDS[j]))) for i in range(len(EXTRA_IDS)) for j in range(i + 1, len(EXTRA_IDS))]
    unsorted_pairs = sum(1 for p in pairs_check if p != tuple(sorted(p)))
    extra_pairs_seen = len({tuple(sorted(r["extra_electives"])) for r in plans})
    regions["calc2_at_SBU"] = sum(1 for r in plans if r["calc2_sbu"])
    regions["MAT211_Su1_SBU"] = sum(1 for r in plans if any(c == "MAT 211" and l == "B" for c, l in r["plan"]["Summer 1"]))
    regions["physB_0GE_waste"] = sum(1 for r in plans if r["phys_b"] and r["ge_used"] == 0 and r["waste_cr"] > 0)
    regions["F5_pk15"] = sum(1 for r in plans if r["used_f5"] and r["peak_fs"] == 15)
    regions["Sp2_gt13_CompE_pk13"] = sum(1 for r in plans if r["sp2_cr"] > 13 and max(v for k, v in r["fs_loads"].items() if k != "Spring 2") <= 13)
    return {"bug1_callbacks_for_fixed_x": cb.n, "unsorted_pairs": unsorted_pairs,
            "extra_pairs_covered": f"{extra_pairs_seen}/36", "bug2_zero_buckets": zero_buckets, "bug3_regions": regions}


def fmt_detail(r, idx):
    C, opt = r["courses"], r["options"]
    fs = "/".join(f"{k.replace('Spring ', 'Sp').replace('Fall ', 'F')}:{v}" for k, v in r["fs_loads"].items())
    out = [f"--- #{idx} [{r['config']}] ({r['bucket']}) | last={r['last_term']} | peak={r['peak_fs']} cr | ex12={r['excess_over_12']} | sprd={r['spread_ce']} | S3={r['s3_cr']} S4={r['s4_cr']} | GE={r['ge_used']} | waste={r['waste_cr']} | wvr={'Y' if r['waiver'] else 'N'} | 118s={'Y' if r['tent_118_summer'] else 'N'} | physB={'Y' if r['phys_b'] else 'N'} | {fs} ---",
           "  Fall 1    [SCCC done] 14 cr: SPN 111, COM 100, WRT 102, MAT 120X, TCE 100"]
    cum, ese_rem = BASE_CR, opt.get("ese_tsm", ESE_TSM_MAX)
    for t in range(1, NT):
        cs = r["plan"][TERMS[t]]
        if not cs:
            if SEAS[t] in ("Fall", "Spring") or t == SUMMER4: out.append(f"  {TERMS[t]:9s} [{PHASE[t]:9s}]  - (free)")
            continue
        tt = sum(C[c]["pl"][f"{t}|{l}"][0] for c, l in cs)
        ct = sum(C[c]["pl"][f"{t}|{l}"][1] for c, l in cs if not (t in (6, 7) and C[c]["ese_w"]))
        if t in (6, 7):
            term_ese = sum(C[c]["ese_w"].get(str(t), 0) for c, _ in cs)
            used_ese = min(ese_rem, term_ese)
            ese_rem -= used_ese
            ct += used_ese
        cum += tt
        lab = {"SCCC": "SCCC", "TSM": "SBU-TSM", "COMPE": "SBU-CompE"}[PHASE[t]]
        items = [f"opt-GE {c[3:]} ({GE_NAME[c[3:]]}, {'SBU' if l=='B' else 'SCCC'})" if c.startswith("GE-")
                 else C[c]["label"] + (" @SBU" if l == "B" and PHASE[t] == "SCCC" else " @SCCC" if l == "S" and PHASE[t] != "SCCC" else "") + (" *" if C[c]["waste"] else "")
                 for c, l in cs]
        out.append(f"  {TERMS[t]:9s} [{lab:9s}] {tt:2d} cr ({ct:2d} cnt) cum {cum:3d}: " + ", ".join(items))
    out.append(f"  Totals: {r['total_cr']} cr (SCCC {r['transfer_cr']}, SBU {r['sbu_cr']}, qual@SBU<=Sp2 {r['sbu_qual']}, ESE124={r['ese124']}, extra=[{', '.join(r['extra_electives'])}])\n")
    return "\n".join(out) + "\n"


def fmt_compact(r, idx):
    fs = " ".join(f"{k.replace('Spring ', 'Sp').replace('Fall ', 'F')}={v}" for k, v in r["fs_loads"].items())
    C, parts = r["courses"], []
    for t in range(1, NT):
        cs = r["plan"][TERMS[t]]
        if not cs: continue
        tn = TERMS[t].replace("Spring ", "Sp").replace("Summer ", "Su").replace("Fall ", "F").replace("Winter ", "Wi")
        tt = sum(C[c]["pl"][f"{t}|{l}"][0] for c, l in cs)
        sn = lambda c, l: (f"GE:{c[3:]}@{'B' if l=='B' else 'S'}" if c.startswith("GE-")
                           else f"E{c[4:]}" if c.startswith("ESE ")
                           else (f"M{c[4:]}" if c.startswith("MAT ") else f"P{c[4:]}" if c.startswith("PHY ") else "CHE" if c == "CHE 131" else c.replace(" ", ""))
                           + ("@B" if l == "B" and PHASE[t] == "SCCC" else "@S" if l == "S" and PHASE[t] != "SCCC" else "") + ("*" if C[c]["waste"] else ""))
        parts.append(f"{tn}({tt}):" + ",".join(sn(c, l) for c, l in cs))
    return (f"#{idx:04d} [{r['config']}] {r['bucket']} | last={r['last_term']} pk={r['peak_fs']} ex12={r['excess_over_12']} sprd={r['spread_ce']} "
            f"S3={r['s3_cr']} S4={r['s4_cr']} W={r['winter_cr']} GE={r['ge_used']} wst={r['waste_cr']} wvr={'Y' if r['waiver'] else 'N'} "
            f"118s={'Y' if r['tent_118_summer'] else 'N'} pb={'Y' if r['phys_b'] else 'N'} tot={r['total_cr']} | {fs}\n  " + " | ".join(parts) + "\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cap", type=int, default=5000)
    ap.add_argument("--workers", type=int, default=os.cpu_count() or 4)
    args = ap.parse_args()
    t0, cpu0, data = time.time(), os.times(), load_data()
    base = dict(cse101_done=False, no_f5=False, no_waiver=False, no_tentative=False, cross_ese=(),
                ese_tsm=3, spring2_zero=True, hard_set=HARD_DEF, optional_ge=True, no_calc2_sbu=True)
    configs = [
        ("nocross",     dict(no_cross=True)),
        ("nocross-noT", dict(no_cross=True, no_tentative=True)),
        ("S",           {}),
        ("S-noT",       dict(no_tentative=True)),
        ("S-VC",        dict(visit_caps=True)),
        ("S-noT-VC",    dict(visit_caps=True, no_tentative=True)),
        ("124c",        dict(cross_ese=("ESE 124",))),
        ("124c-noT",    dict(cross_ese=("ESE 124",), no_tentative=True)),
        ("124t",        dict(allow_124_tsm=True)),
        ("124t-noT",    dict(allow_124_tsm=True, no_tentative=True)),
        ("124b",        dict(cross_ese=("ESE 124",), allow_124_tsm=True)),
        ("124b-noT",    dict(cross_ese=("ESE 124",), allow_124_tsm=True, no_tentative=True)),
        ("physB",       dict(phy_b=True, force_phys_b=True)),
        ("physB-noT",   dict(phy_b=True, force_phys_b=True, no_tentative=True)),
        ("hardN",       dict(hard_set=HARD_CORE)),
        ("hardN-noT",   dict(hard_set=HARD_CORE, no_tentative=True)),
        ("hardW",       dict(hard_set=HARD_WIDE)),
        ("hardW-noT",   dict(hard_set=HARD_WIDE, no_tentative=True)),
        ("calc2-SBU",   dict(no_calc2_sbu=False, force_calc2_sbu=True)),
    ]

    global _G_DATA
    _G_DATA = data
    print(f"PHASE 1: Multiprocess optimal matrix ({len(configs)*2} solves on {args.workers} processes)...", flush=True)
    seen, seen_by_pair, pair_counts, opt_plans, all_opt_plans, matrix = set(), collections.defaultdict(set), collections.Counter(), [], [], []
    opt_jobs = [(key, mode, {**base, **extra}) for key, extra in configs for mode in ("balanced", "fastest")]
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=mp.get_context("fork")) as pool:
        for key, mode, r in pool.map(_opt_worker, opt_jobs):
            row = {"config": key, "mode": mode, "feasible": r is not None}
            if r:
                # Section 3 shows ONE entry per (config, mode) — never silently drop matching configs!
                all_opt_plans.append(r)
                sg = plan_sig(r)
                if sg not in seen:
                    seen.add(sg)
                    sp = tuple(sorted(r["extra_electives"]))
                    seen_by_pair[sp].add(sg)
                    pair_counts[sp] += 1
                    opt_plans.append(r)
                row.update(last=r["last_term"], peak=r["peak_fs"], ex12=r["excess_over_12"], spread=r["spread_ce"],
                           S3=r["s3_cr"], S4=r["s4_cr"], Sp2=r["sp2_cr"], W=r["winter_cr"], GE=r["ge_used"],
                           waste=r["waste_cr"], waiver=r["waiver"], tent118=r["tent_118_summer"], phys_b=r["phys_b"],
                           qual=r["sbu_qual"], ese124=r["ese124"], fs=r["fs_loads"])
                print(f"[{time.time()-t0:5.1f}s] {key:12s} {mode:8s} | {r['last_term']:8s} pk={r['peak_fs']} ex12={r['excess_over_12']:2d} S3={r['s3_cr']} S4={r['s4_cr']} GE={r['ge_used']} pb={'Y' if r['phys_b'] else '-'} wvr={'Y' if r['waiver'] else '-'}", flush=True)
            matrix.append(row)

    print(f"\nPHASE 2: Parallel pair-filtered exact enumeration (cap={args.cap}, workers={args.workers})...", flush=True)
    all_plans = list(opt_plans)
    buckets = [
        # Core no-cross (balanced Fall 5 + peak 15 + heavier Spring 2 + fastest Spring 4 + omitted regions)
        ("nocross",     "F5-pk13-ex1-0GE-noW", dict(no_cross=True, no_waiver=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=1, zero_waste=True, no_extra_ge=True), 140),
        ("nocross",     "F5-pk13-ex1-0GE",     dict(no_cross=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=1, zero_waste=True, no_extra_ge=True), 120),
        ("nocross",     "F5-pk13-ex3-0GE",     dict(no_cross=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=3, zero_waste=True, no_extra_ge=True), 150),
        ("nocross",     "F5-pk13-optGE",       dict(no_cross=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=3, zero_waste=True, no_ge_outside_sccc_main=True, min_ge=1), 150),
        ("nocross",     "F5-pk14-0GE",         dict(no_cross=True, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 130),
        ("nocross",     "F5-pk14-optGE",       dict(no_cross=True, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, no_ge_outside_sccc_main=True, min_ge=1), 110),
        ("nocross",     "F5-pk15-0GE",         dict(no_cross=True, force_f5=True, force_s4_free=True, min_peak=15, max_peak=15, zero_waste=True, no_extra_ge=True), 90),
        ("nocross",     "F5-CEpk13-Sp2gt13",   dict(no_cross=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=False, min_spring2=14, zero_waste=True), 90),
        ("nocross",     "Sp4-pk15-0GE",        dict(no_cross=True, force_f5=False, force_s4_free=True, max_fs_load=15, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 120),
        ("nocross",     "Sp4-pk15-optGE",      dict(no_cross=True, force_f5=False, force_s4_free=True, max_fs_load=15, cap_includes_spring2=True, zero_waste=True, no_ge_outside_sccc_main=True, min_ge=1), 110),
        ("nocross",     "S4used-pk13-0GE",     dict(no_cross=True, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 90),
        ("nocross",     "pk16-19-S4free",      dict(no_cross=True, force_s4_free=True, min_peak=16, max_peak=19, zero_waste=True), 90),
        ("nocross",     "waste-gt0-pk14",      dict(no_cross=True, force_s4_free=True, force_waste=True, max_fs_load=14, cap_includes_spring2=True), 80),
        ("nocross",     "GE-outside-SCCC",     dict(no_cross=True, force_s4_free=True, zero_waste=True, min_ge_outside_sccc=1, max_fs_load=14, cap_includes_spring2=True), 100),
        # No-tentative-118 no-cross
        ("nocross-noT", "F5-pk13-ex2-0GE",     dict(no_cross=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=2, zero_waste=True, no_extra_ge=True), 120),
        ("nocross-noT", "F5-pk13-ex4-0GE",     dict(no_cross=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=4, zero_waste=True, no_extra_ge=True), 100),
        ("nocross-noT", "F5-pk13-ex5+-optGE",  dict(no_cross=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, min_excess12=5, zero_waste=True, min_ge=1), 80),
        ("nocross-noT", "F5-pk13-optGE",       dict(no_cross=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_ge_outside_sccc_main=True, min_ge=1), 100),
        ("nocross-noT", "F5-pk14-0GE",         dict(no_cross=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 90),
        # Cross-enroll strict + visiting caps (incl. MAT 211 Su1@SBU, S/S-noT 0GE/Sp4/S4used)
        ("S-VC",        "F5-pk13-ex2-0GE",     dict(visit_caps=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=2, zero_waste=True, no_extra_ge=True), 100),
        ("S-VC",        "F5-pk13-optGE",       dict(visit_caps=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_ge_outside_sccc_main=True, min_ge=1), 100),
        ("S-VC",        "Sp4-pk15-0GE",        dict(visit_caps=True, force_f5=False, force_s4_free=True, max_fs_load=15, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 80),
        ("S-VC",        "S4used-pk13",         dict(visit_caps=True, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 60),
        ("S-noT-VC",    "F5-pk13-ex3-0GE",     dict(visit_caps=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=3, zero_waste=True, no_extra_ge=True), 100),
        ("S-noT-VC",    "F5-pk13-ex5+-optGE",  dict(visit_caps=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, min_excess12=5, zero_waste=True, min_ge=1), 70),
        ("S-noT-VC",    "F5-pk13-optGE",       dict(visit_caps=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_ge_outside_sccc_main=True, min_ge=1), 90),
        ("S-noT-VC",    "S4used-pk13",         dict(visit_caps=True, no_tentative=True, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 60),
        ("S",           "F5-pk13-0GE",         dict(force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 90),
        ("S",           "F5-pk14-optGE",       dict(force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, no_ge_outside_sccc_main=True, min_ge=1), 80),
        ("S",           "Sp4-pk15-0GE",        dict(force_f5=False, force_s4_free=True, max_fs_load=15, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 70),
        ("S",           "S4used-pk13",         dict(force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 60),
        ("S-noT",       "F5-pk13-0GE",         dict(no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 80),
        ("S-noT",       "F5-pk14-optGE",       dict(no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, no_ge_outside_sccc_main=True, min_ge=1), 80),
        ("S-noT",       "S4used-pk13",         dict(no_tentative=True, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 60),
        # ESE 124 early overrides (S3free, S3used, Sp4, optGE, S4used for ALL 124 configs)
        ("124c",        "F5-pk13-S3S4free",    dict(cross_ese=("ESE 124",), force_f5=True, force_s3_free=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 80),
        ("124c",        "F5-pk13-S3used",      dict(cross_ese=("ESE 124",), force_f5=True, force_s3_used=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 60),
        ("124c",        "Sp4-pk14-0GE",        dict(cross_ese=("ESE 124",), force_f5=False, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 80),
        ("124c",        "optGE-S4free",        dict(cross_ese=("ESE 124",), force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, min_ge=1), 70),
        ("124c",        "S4used-pk13",         dict(cross_ese=("ESE 124",), force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 60),
        ("124c-noT",    "F5-pk13-S3S4free",    dict(cross_ese=("ESE 124",), no_tentative=True, force_f5=True, force_s3_free=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 60),
        ("124c-noT",    "F5-pk13-S3used",      dict(cross_ese=("ESE 124",), no_tentative=True, force_f5=True, force_s3_used=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 60),
        ("124c-noT",    "S4used-pk13",         dict(cross_ese=("ESE 124",), no_tentative=True, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 50),
        ("124t",        "F5-pk13-0GE",         dict(allow_124_tsm=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 80),
        ("124t",        "Sp4-pk14-0GE",        dict(allow_124_tsm=True, force_f5=False, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 70),
        ("124t",        "optGE-S4free",        dict(allow_124_tsm=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, min_ge=1), 60),
        ("124t",        "S4used-pk13",         dict(allow_124_tsm=True, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 50),
        ("124t-noT",    "F5-pk13-0GE",         dict(allow_124_tsm=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 60),
        ("124t-noT",    "S4used-pk13",         dict(allow_124_tsm=True, no_tentative=True, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 50),
        ("124b",        "F5-pk13-S3S4free",    dict(cross_ese=("ESE 124",), allow_124_tsm=True, force_f5=True, force_s3_free=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 60),
        ("124b",        "F5-pk13-S3used",      dict(cross_ese=("ESE 124",), allow_124_tsm=True, force_f5=True, force_s3_used=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 50),
        ("124b",        "Sp4-pk14-0GE",        dict(cross_ese=("ESE 124",), allow_124_tsm=True, force_f5=False, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 50),
        ("124b",        "optGE-S4free",        dict(cross_ese=("ESE 124",), allow_124_tsm=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, min_ge=1), 50),
        ("124b",        "S4used-pk13",         dict(cross_ese=("ESE 124",), allow_124_tsm=True, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 50),
        ("124b-noT",    "F5-pk13-S3S4free",    dict(cross_ese=("ESE 124",), allow_124_tsm=True, no_tentative=True, force_f5=True, force_s3_free=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 50),
        ("124b-noT",    "F5-pk13-S3used",      dict(cross_ese=("ESE 124",), allow_124_tsm=True, no_tentative=True, force_f5=True, force_s3_used=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 50),
        ("124b-noT",    "optGE-S4free",        dict(cross_ese=("ESE 124",), allow_124_tsm=True, no_tentative=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, min_ge=1), 50),
        ("124b-noT",    "S4used-pk13",         dict(cross_ese=("ESE 124",), allow_124_tsm=True, no_tentative=True, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 50),
        # 3-semester physics (incl. 0-GE with CSE 101 filler!)
        ("physB",       "F5-seqB-optGE",       dict(phy_b=True, force_phys_b=True, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, min_ge=1), 70),
        ("physB",       "F5-seqB-0GE-waste",   dict(phy_b=True, force_phys_b=True, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, force_waste=True, no_extra_ge=True), 60),
        ("physB",       "Sp4-seqB-optGE",      dict(phy_b=True, force_phys_b=True, force_f5=False, force_s4_free=True, max_fs_load=16, cap_includes_spring2=True, zero_waste=True, min_ge=1), 60),
        ("physB",       "S4used-seqB-optGE",   dict(phy_b=True, force_phys_b=True, force_s4_used=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, min_ge=1), 50),
        ("physB-noT",   "F5-seqB-optGE",       dict(phy_b=True, force_phys_b=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, min_ge=1), 60),
        ("physB-noT",   "S4used-seqB-optGE",   dict(phy_b=True, force_phys_b=True, no_tentative=True, force_s4_used=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, min_ge=1), 50),
        # Hard sets + optGE + S4used + Calc2@SBU comparison
        ("hardW",       "F5-pk13-0GE",         dict(hard_set=HARD_WIDE, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 60),
        ("hardW",       "F5-pk14-optGE",       dict(hard_set=HARD_WIDE, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, min_ge=1), 50),
        ("hardW",       "S4used-pk13",         dict(hard_set=HARD_WIDE, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 50),
        ("hardW-noT",   "F5-pk13-0GE",         dict(hard_set=HARD_WIDE, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 60),
        ("hardN",       "F5-pk13-0GE",         dict(hard_set=HARD_CORE, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 60),
        ("hardN",       "S4used-pk13",         dict(hard_set=HARD_CORE, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 50),
        ("hardN-noT",   "F5-pk13-0GE",         dict(hard_set=HARD_CORE, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 50),
        ("calc2-SBU",   "F5-pk13-0GE",         dict(no_calc2_sbu=False, force_calc2_sbu=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 60),
    ]
    cap_extra = max(0, args.cap - len(all_plans))
    found_all, bstats = enum_all_buckets_parallel(data, base, buckets, cap_extra, seen, seen_by_pair, pair_counts, workers=args.workers)
    all_plans.extend(found_all)
    for ckey, blab, got, quota, status in bstats:
        print(f"  {ckey:12s} {blab:18s} -> +{got:3d}/{quota:3d} ({status})", flush=True)
    print(f"[{time.time()-t0:5.1f}s] Phase 2 complete: +{len(found_all)} unique plans -> tot={len(all_plans)}", flush=True)

    cfg_rk = {k: i for i, (k, _) in enumerate(configs)}
    all_plans.sort(key=lambda r: (int(r["calc2_sbu"]), r["s4_cr"] > 0, r["s4_cr"], r["waste_cr"], r["peak_fs"],
                                  r["excess_over_12"], r["spread_ce"], r["ge_used"], r["winter_cr"], r["s3_cr"],
                                  cfg_rk.get(r["config"], 99), r["config"]))

    print(f"\nPHASE 3: Parallel independent verification ({args.workers} workers) & bug audit...", flush=True)
    bad, dups = verify_all(data, all_plans, workers=args.workers)
    audit = audit_bugs(data, base, all_plans, bstats)
    print(f"Verify: {len(all_plans)} schedules | errors={bad} | dups={dups}")
    print(f"Audit Bug 1 (callbacks for 1 fixed x): {audit['bug1_callbacks_for_fixed_x']} (target: 1) | unsorted_pairs={audit['unsorted_pairs']} | extra_pairs={audit['extra_pairs_covered']}")
    print(f"Audit Bug 2 (zero-result buckets): {len(audit['bug2_zero_buckets'])} {audit['bug2_zero_buckets']}")
    print("Audit Bug 3 (previously omitted regions):", audit["bug3_regions"])
    if bad or dups: sys.exit(1)

    OUT_DIR.mkdir(exist_ok=True)
    txt_p = HERE / "all_available_schedules.txt"
    with open(txt_p, "w") as f:
        f.write("TSM_REWRITE: SCCC -> SBU TSM -> SBU CompE SCHEDULER (ALL 3 BUGS FIXED)\n" + "=" * 108 + "\n")
        f.write(f"Unique verified schedules: {len(all_plans)} (cap {args.cap}) | errors={bad} | dups={dups}\n")
        f.write(f"Bug 1 audit (callbacks per fixed x): {audit['bug1_callbacks_for_fixed_x']} | unsorted_pairs={audit['unsorted_pairs']} | extra_pairs={audit['extra_pairs_covered']}\n")
        f.write(f"Bug 2 audit (0-result buckets): {len(audit['bug2_zero_buckets'])}\n")
        f.write("Bug 3 audit (previously omitted regions): " + ", ".join(f"{k}={v}" for k, v in audit["bug3_regions"].items()) + "\n\n")
        f.write("SECTION 1: CONFIGURATION MATRIX\n" + "-" * 108 + "\n")
        f.write(f"{'config':12s}{'mode':9s}{'ok':4s}{'last':9s}{'pk':3s}{'ex':4s}{'S3':3s}{'S4':3s}{'Sp2':4s}{'W':3s}{'GE':3s}{'pb':3s}{'wvr':4s}{'FS loads'}\n")
        for r in matrix:
            if not r["feasible"]: f.write(f"{r['config']:12s}{r['mode']:9s}NO\n"); continue
            f.write(f"{r['config']:12s}{r['mode']:9s}{'yes':4s}{r['last']:9s}{r['peak']:<3d}{r['ex12']:<4d}{r['S3']:<3d}{r['S4']:<3d}{r['Sp2']:<4d}{r['W']:<3d}{r['GE']:<3d}{'Y' if r['phys_b'] else '-':3s}{'Y' if r['waiver'] else '-':4s}{'/'.join(str(v) for v in r['fs'].values())}\n")
        f.write("\nSECTION 2: BUCKET COUNTS (EXACT x-ONLY NO-GOOD CUTS, PAIR-FILTERED)\n" + "-" * 108 + "\n")
        for ckey, blab, g, q, st in bstats:
            f.write(f"  {ckey:12s} {blab:18s}: {g:4d} / {q:4d}  [{st}]\n")
        f.write("\n\nSECTION 3: DETAILED BEST PLANS (ONE PER CONFIG + MODE)\n" + "=" * 108 + "\n\n")
        for i, r in enumerate(all_opt_plans, 1): f.write(fmt_detail(r, i) + "\n")
        f.write("\nSECTION 4: ALL UNIQUE VERIFIED SCHEDULES (SORTED BEST-FIRST)\n" + "=" * 108 + "\n\n")
        for i, r in enumerate(all_plans, 1): f.write(fmt_compact(r, i))

    # Deduplicate course catalogs for compact JSON matching browse_schedules.py
    cats, cidx, slim = [], {}, []
    for p in all_plans:
        ck = json.dumps(p["courses"], sort_keys=True, separators=(",", ":"))
        cid = cidx.get(ck)
        if cid is None: cid = len(cats); cidx[ck] = cid; cats.append(p["courses"])
        e = {k: v for k, v in p.items() if k != "courses"}; e["catalog_id"] = cid; slim.append(e)
    (OUT_DIR / "schedules_v4.json").write_text(json.dumps({"format": "v4-compact", "catalogs": cats, "schedules": slim}, separators=(",", ":")))
    (OUT_DIR / "matrix_v4.json").write_text(json.dumps({"matrix": matrix, "buckets": bstats, "audit": audit}, indent=2))
    wall = time.time() - t0
    cpu1 = os.times()
    cpu_used = (cpu1.user - cpu0.user) + (cpu1.system - cpu0.system) + (cpu1.children_user - cpu0.children_user) + (cpu1.children_system - cpu0.children_system)
    eff_cores = cpu_used / max(0.01, wall)
    print(f"\nDONE in {wall:.1f}s wall | {cpu_used:.1f}s CPU ({eff_cores:.2f}x effective cores on {args.workers} threads, {eff_cores/args.workers*100:.1f}% utilization) -> {txt_p.name} ({txt_p.stat().st_size/1024/1024:.2f} MB), schedules_v4.json ({(OUT_DIR/'schedules_v4.json').stat().st_size/1024/1024:.2f} MB)")


if __name__ == "__main__":
    main()
