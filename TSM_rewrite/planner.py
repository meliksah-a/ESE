#!/usr/bin/env python3
"""Self-contained SCCC -> SBU TSM -> SBU CompE schedule planner (updated specs, 12-core multiprocess).

Reads ONLY inside ./inputs/:
  ./inputs/rosters/ESE_ROSTER.txt
  ./inputs/majors/ESE_PROGRAM.txt
  ./inputs/undergrad_restrictions/{ESE,MAT,SCIENCE}.txt (11-field schema per TABLE_RULES.txt / NOTE_RULES.txt)
Writes ONLY inside this folder:
  ./all_available_schedules.txt
  ./logs.txt (overwritten on every run)
  ./transfer_results_v4/{schedules_v4.json,matrix_v4.json}
(JSON maps the 13 winter-free terms onto the 17-slot timeline expected by ./browse_schedules.py.)
"""
import argparse, collections, json, multiprocessing as mp, os, re, sys, time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from ortools.sat.python import cp_model

HERE = Path(__file__).resolve().parent
INP = HERE / "inputs"
OUT_DIR = HERE / "transfer_results_v4"

# Winter terms completely removed (13 terms total)
TERMS = ["Fall 1", "Spring 1", "Summer 1", "Fall 2", "Spring 2", "Summer 2",
         "Fall 3", "Spring 3", "Summer 3", "Fall 4", "Spring 4", "Summer 4", "Fall 5"]
SEAS = ["Fall", "Spring", "Summer", "Fall", "Spring", "Summer",
        "Fall", "Spring", "Summer", "Fall", "Spring", "Summer", "Fall"]
PHASE = ["SCCC"] * 4 + ["TSM"] * 2 + ["COMPE"] * 7
NT = len(TERMS)
# Mapping from 13 winter-free indices -> 17-slot browse_schedules.py indices (for unedited browser compat)
BROWSER_TERMS = ["Fall 1", "Winter 1", "Spring 1", "Summer 1", "Fall 2", "Winter 2", "Spring 2", "Summer 2",
                 "Fall 3", "Winter 3", "Spring 3", "Summer 3", "Fall 4", "Winter 4", "Spring 4", "Summer 4", "Fall 5"]
TO_BROWSER_IDX = [BROWSER_TERMS.index(n) for n in TERMS]

SUMMER = [t for t in range(NT) if SEAS[t] == "Summer"]
FS = [t for t in range(NT) if SEAS[t] in ("Fall", "Spring")]
MIN12 = [1, 3, 6, 7, 9, 10]       # Spring 1, Fall 2, Fall 3, Spring 3, Fall 4, Spring 4 (Spring 2 = 0 min)
SPRING1, SUMMER1, FALL2, SPRING2, SUMMER2, FALL3, SUMMER3, SUMMER4, OPT_FS = 1, 2, 3, 4, 5, 6, 8, 11, 12

BASE_CR, FS_CAP, SUM_CAP = 14, 19, 10
ADM_MIN, ESE_TSM_MAX = 10, 3
VISIT_TOT_CAP, VISIT_FS_CAP = 24, 9
STANDING = {3: 35, 4: 64}
HARD_DEF = ("MAT 132", "PHY 131", "MAT 203", "MAT 303", "PHY 132", "PHY 125", "PHY 126", "PHY 127", "ESE 305")
REQ_ESE = ["ESE 123", "ESE 118", "ESE 271", "ESE 272", "ESE 305", "ESE 280", "ESE 345", "ESE 382", "ESE 440",
           "ESE 441", "ESE 122", "ESE 306", "ESE 124", "ESE 224", "ESE 333", "ESE 344", "ESE 301", "ESE 300"]
REQ_EL = [355, 375, 381, 356, 323]
EXTRA_EL = sorted([327, 337, 342, 343, 346, 358, 360, 388, 457])
EXTRA_IDS = [f"ESE {n}" for n in EXTRA_EL]
EL_IDS = [f"ESE {n}" for n in REQ_EL + EXTRA_EL]
ROSTER_PATH = INP / "rosters" / "ESE_ROSTER.txt"
PROGRAM_PATH = INP / "majors" / "ESE_PROGRAM.txt"
RESTRICTION_PATHS = [
    INP / "undergrad_restrictions" / "ESE.txt",
    INP / "undergrad_restrictions" / "MAT.txt",
    INP / "undergrad_restrictions" / "SCIENCE.txt",
]
# Exact 11-field schema & order specified in inputs/undergrad_restrictions/{TABLE_RULES,NOTE_RULES}.txt
TABLE_FIELDS = (
    "credits", "prerequisite", "corequisite", "major restriction", "required major",
    "standing restriction", "not for credit", "prior credit exclusion",
    "elective restriction", "hd/ca restriction", "repeatable",
)
TABLE_FIELD_RE = re.compile(rf"(?:^|;\s*)({'|'.join(re.escape(k) for k in TABLE_FIELDS)}):\s*")
OMITTED_LABS = {"PHY 133", "PHY 134"}
# Explicit overrides where catalog tables reference courses outside our degree path:
# - MAT 123 (precalc prereq on MAT 131) is satisfied by Fall 1 MAT 120X.
# - MAT 211 lists corequisite MAT 126 (only applicable for the MAT 125 track, not MAT 131).
# Note: ESE 346's ESE 306 requirement is now read directly from ESE.txt (corequisite: ESE 306).
USER_PRE = {}
USER_CO = {"MAT 211": ("true",)}
ALIASES = {"ESE 218": "ESE 118", "MAT 123": "MAT 120X"}
DONE0 = {"WRT 102", "SPN 111", "COM 100", "MAT 120X", "TCE 100"}
GE = ["HUM", "GLO", "USA", "ARTS", "SBS"]
GE_IDS = [f"GE-{g}" for g in GE]
GE_NAME = {"HUM": "ENG 102", "GLO": "HIS 101/102", "USA": "HIS 103/104", "ARTS": "Arts elective", "SBS": "SOC 101"}
CODE_RE = re.compile(r"\b([A-Z]{3})\s*(\d{3})\b")
TRUE = ("true",)

# Process-pool fork globals
_G_DATA = None
_G_BASE = None
_G_BUCKETS = None
_G_PRIOR_BY_PAIR = None
_G_OFF = None
_G_UG = None


def parse_clause(c):
    c = re.sub(r"\s*(?:,\s*)?or\s+(?:similar\s+or\s+)?equivalent\b", "", c, flags=re.I)
    s = re.sub(r",\s*or\s+", " or ", re.sub(r",\s*and\s+", " and ", c)).replace(",", " and ")
    alts = []
    for a in re.split(r"\s+or\s+", s):
        if re.search(r"permission|approval", a, re.I):
            continue
        atoms = []
        for p in re.split(r"\s+and\s+", a):
            raw_cs = [f"{x} {y}" for x, y in CODE_RE.findall(p)]
            cs = [z for z in raw_cs if z not in OMITTED_LABS]
            if raw_cs and not cs:
                continue  # standalone omitted lab (e.g., PHY 133/134)
            atoms.append(TRUE if not cs else ("course", cs[0]) if len(cs) == 1 else ("and", [("course", z) for z in cs]))
        if atoms:
            alts.append(("and", atoms))
    return ("or", alts) if alts else TRUE


def parse_req(txt):
    t = (txt or "").strip()
    return TRUE if not t or t.lower() == "none" else ("and", [parse_clause(c) for c in t.split(";") if c.strip()])


def parse_restriction_table(path, target):
    """Parse an 11-field restriction table strictly following TABLE_RULES.txt / NOTE_RULES.txt."""
    for lineno, raw in enumerate(path.read_text().splitlines(), 1):
        ln = raw.strip()
        if not ln:
            continue
        m_head = re.match(r"^([A-Z]{3}\s+\d{3})\s*:\s*(.*)$", ln)
        if not m_head:
            raise ValueError(f"{path.name}:{lineno}: expected 'COURSE CODE: fields...'")
        cid, rest = re.sub(r"\s+", " ", m_head.group(1)), m_head.group(2)
        if cid in target:
            raise ValueError(f"{path.name}:{lineno}: duplicate course code {cid}")
        matches = list(TABLE_FIELD_RE.finditer(rest))
        found_keys = tuple(m.group(1) for m in matches)
        if found_keys != TABLE_FIELDS:
            raise ValueError(f"{path.name}:{lineno} ({cid}): fields {found_keys} != required {TABLE_FIELDS}")
        f = {}
        for i, m in enumerate(matches):
            end = matches[i + 1].start() if i + 1 < len(matches) else len(rest)
            val = rest[m.end():end].strip().rstrip(";").strip()
            if not val:
                raise ValueError(f"{path.name}:{lineno} ({cid}): empty field {m.group(1)!r}")
            f[m.group(1)] = val
        mr = f["major restriction"].lower()
        if mr not in ("yes", "no"):
            raise ValueError(f"{path.name}:{lineno} ({cid}): major restriction must be yes/no, got {mr!r}")
        if (mr == "yes") != (f["required major"].lower() != "none"):
            raise ValueError(f"{path.name}:{lineno} ({cid}): major restriction={mr!r} inconsistent with required major={f['required major']!r}")
        mc = re.match(r"^(\d+)(?:\s*-\s*(\d+))?\s*credits?$", f["credits"], re.I)
        if not mc:
            raise ValueError(f"{path.name}:{lineno} ({cid}): invalid credits {f['credits']!r}")
        sm = re.search(r"U(\d)", f["standing restriction"])
        target[cid] = {
            "credits": int(mc.group(2) or mc.group(1)),
            "credits_raw": f["credits"],
            "prereq": parse_req(f["prerequisite"]),
            "coreq": parse_req(f["corequisite"]),
            "major_restricted": mr == "yes",
            "required_major": f["required major"],
            "standing": int(sm.group(1)) if sm else 0,
            "not_for_credit": f["not for credit"],
            "prior_exclusion": f["prior credit exclusion"],
            "elective_restriction": f["elective restriction"],
            "hdca": f["hd/ca restriction"].lower() != "none",
            "repeatable": f["repeatable"],
        }


def load_data():
    off = {}
    for ln in ROSTER_PATH.read_text().splitlines():
        m = re.match(r"\s*(Summer|Fall|Spring)\s*:\s*(.*)", ln)
        if m:
            for a, b in CODE_RE.findall(m.group(2)):
                off.setdefault(f"{a} {b}", set()).add(m.group(1))
    ug = {}
    for rp in RESTRICTION_PATHS:
        parse_restriction_table(rp, ug)
    pt = PROGRAM_PATH.read_text()
    body = pt[pt.find("Degree Requirements"):pt.find("\nGrading") if "\nGrading" in pt else None]
    cred = {}
    for m in re.finditer(r"^([A-Z]{3}) (\d{3}) - .+? (\d+) credits?\s*$", body, re.M):
        cid, cr = f"{m.group(1)} {m.group(2)}", int(m.group(3))
        cred.setdefault(cid, cr)
        if cid in ug and ug[cid]["credits"] != cr:
            raise ValueError(f"Credit mismatch for {cid}: ESE_PROGRAM={cr} vs restriction table={ug[cid]['credits']}")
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
    SCCC_T = [SPRING1, SUMMER1, FALL2]            # 1, 2, 3
    TSM_T = [SPRING2, SUMMER2]                    # 4, 5
    COMPE_T = list(range(FALL3, NT))              # 6..12 (every Fall, Spring, Summer)
    ALL_T = list(range(1, NT))                    # 1..12 (every term after Fall 1)
    C = {}

    def put(cid, terms, loc, cr, cnt):
        for t in terms: C[cid]["pl"][(t, loc)] = (cr, cnt)

    def add(cid, kind="req", label=None, qual=False, prereq=None, coreq=None, same=False):
        C[cid] = {"id": cid, "kind": kind, "label": label or cid, "waste": False, "qual": qual,
                  "prereq": prereq, "coreq": coreq if coreq is not None else [[]], "same": same,
                  "pl": {}, "standing": 0, "ese_w": {}}
        return cid

    # --- Mathematics (credits & prereq/coreq read directly from MAT.txt / ESE_PROGRAM.txt; MAT @SBU allowed during SCCC) ---
    pool = REQ_ESE + EL_IDS
    non_ese_pool = ["MAT 131", "MAT 132", "MAT 203", "MAT 211", "MAT 303", "PHY 131", "PHY 132", "CHE 131"]
    if opt.get("phy_b"): non_ese_pool += ["PHY 125", "PHY 126", "PHY 127"]
    pids = set(non_ese_pool) | set(pool) | set(GE_IDS)

    def req_dnf(cid, field):
        if field == "prereq":
            ex = USER_PRE.get(cid) or (ug[cid]["prereq"] if cid in ug else TRUE)
        else:
            ex = USER_CO.get(cid) or (ug[cid]["coreq"] if cid in ug else TRUE)
        return [sorted(a) for a in dnf(ex, pids)]

    def sbu_cr(cid):
        return cred[cid] if cid in cred else ug[cid]["credits"]

    add("MAT 131", qual=True, prereq=req_dnf("MAT 131", "prereq"), coreq=req_dnf("MAT 131", "coreq"))
    put("MAT 131", [SPRING1], "S", 4, 4)
    if cross: put("MAT 131", [SPRING1], "B", sbu_cr("MAT 131"), 0)

    add("MAT 132", qual=True, prereq=req_dnf("MAT 132", "prereq"), coreq=req_dnf("MAT 132", "coreq"))
    put("MAT 132", [SUMMER1], "S", 4, 4)
    if cross: put("MAT 132", [SUMMER1], "B", sbu_cr("MAT 132"), 0)

    for m in ("MAT 203", "MAT 211", "MAT 303"):
        crb = sbu_cr(m)
        add(m, qual=True, prereq=req_dnf(m, "prereq"), coreq=req_dnf(m, "coreq"))
        put(m, SCCC_T, "S", 4, 4)
        if cross: put(m, SCCC_T, "B", crb, 0)
        put(m, TSM_T, "B", crb, 0)
        put(m, COMPE_T, "B", crb, crb)

    # --- Physics (credits & prereq/coreq read directly from SCIENCE.txt / ESE_PROGRAM.txt; no PHY 133/134 labs) ---
    # physA: PHY 131 (4 cr), PHY 132 (4 cr)
    for pid in ("PHY 131", "PHY 132"):
        crp = sbu_cr(pid)
        add(pid, "physA", qual=True, prereq=req_dnf(pid, "prereq"), coreq=req_dnf(pid, "coreq"))
        put(pid, SCCC_T, "S", crp, crp)
        if cross: put(pid, SCCC_T, "B", crp, 0)
        put(pid, TSM_T, "B", crp, crp)
        put(pid, COMPE_T, "B", crp, crp)

    # physB: PHY 125 (3 cr), PHY 126 (4 cr), PHY 127 (4 cr) — updated per ESE_PROGRAM.txt & SCIENCE.txt
    if opt.get("phy_b"):
        for pid in ("PHY 125", "PHY 126", "PHY 127"):
            crp = sbu_cr(pid)
            add(pid, "physB", qual=True, prereq=req_dnf(pid, "prereq"), coreq=req_dnf(pid, "coreq"))
            if cross: put(pid, SCCC_T, "B", crp, 0)
            put(pid, TSM_T, "B", crp, crp)
            put(pid, COMPE_T, "B", crp, crp)

    # --- Chemistry (available every term; SCCC only during SCCC phase — only MAT/PHY allowed @SBU during SCCC) ---
    add("CHE 131", label="CHE 131 (Suffolk: e.g. CHE 133)", prereq=req_dnf("CHE 131", "prereq"), coreq=req_dnf("CHE 131", "coreq"))
    put("CHE 131", SCCC_T, "S", sbu_cr("CHE 131"), sbu_cr("CHE 131"))
    put("CHE 131", TSM_T, "B", sbu_cr("CHE 131"), sbu_cr("CHE 131"))
    put("CHE 131", COMPE_T, "B", sbu_cr("CHE 131"), sbu_cr("CHE 131"))

    # --- Optional Gen Eds (HUM, GLO, USA, ARTS, SBS = 15 cr total; no requirements; usable any term to hit 12 cr) ---
    for g in GE:
        gid = f"GE-{g}"
        add(gid, "opt", label=GE_NAME[g], prereq=[[]])
        put(gid, SCCC_T, "S", 3, 3)
        put(gid, TSM_T + COMPE_T, "B", 3, 3)

    # --- ESE Courses ---
    # Every ESE course only at SBU, only in its roster seasons.
    # Exception: ESE 124 is NOT subject to roster season or major restriction; allowed after Fall 1 except non-CompE summers (Su1, Su2).
    # ESE/ECE-restricted courses (major_restricted=True, except ESE 124) cannot be taken before Fall 3.
    for code in pool:
        cr = sbu_cr(code)
        restr = bool(code in ug and ug[code]["major_restricted"]) if code != "ESE 124" else False
        seas = off.get(code, set()) - ({"Summer"} if opt.get("no_tentative") and code == "ESE 118" else set())
        add(code, "req" if code in REQ_ESE else "elective",
            prereq=req_dnf(code, "prereq"),
            coreq=req_dnf(code, "coreq"),
            qual=(code in REQ_ESE and code not in ("ESE 300", "ESE 301")))
        C[code]["standing"] = ug[code]["standing"] if code in ug else 0
        for t in ALL_T:
            if code == "ESE 124":
                if t in (SUMMER1, SUMMER2): continue     # blocked in non-CompE summers
                if not cross and t < SPRING2: continue   # nocross forbids SBU during SCCC phase
                C[code]["pl"][(t, "B")] = (cr, 0 if t < FALL3 else cr)
                continue
            if SEAS[t] not in seas: continue
            if t < SPRING2: continue                     # other ESE courses start Spring 2+
            if t < FALL3 and restr: continue             # ESE/ECE-restricted courses cannot be taken before Fall 3
            if t in TSM_T:
                C[code]["pl"][(t, "B")] = (cr, 0)
                if int(code[4:]) >= 300 and cr == 3:
                    C[code]["ese_w"][t] = cr
            else:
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

    def reify_pos(expr, tag):
        b = m.NewBoolVar(tag)
        m.Add(expr >= 1).OnlyEnforceIf(b)
        m.Add(expr <= 0).OnlyEnforceIf(b.Not())
        return b

    # Exact term variables for ESE 300 and ESE 280 -> deterministic waiver variable w (ZERO slack!)
    t300 = sum(s * v for (s, _, v) in by_c.get("ESE 300", []))
    t280 = sum(s * v for (s, _, v) in by_c.get("ESE 280", []))
    w = m.NewBoolVar("w")
    m.Add(t300 <= t280).OnlyEnforceIf(w)         # waiver used: ESE 300 before OR same term as ESE 280 (NOT after)
    m.Add(t300 > t280).OnlyEnforceIf(w.Not())    # no waiver: ESE 300 strictly after ESE 280
    if opt.get("no_waiver"): m.Add(w == 0)
    if opt.get("force_waiver"): m.Add(w == 1)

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

    m.Add(here("MAT 131", SPRING1) == 1)
    m.Add(here("MAT 132", SUMMER1) == 1)
    if opt.get("no_calc2_sbu") and ("MAT 132", SUMMER1, "B") in x: m.Add(x["MAT 132", SUMMER1, "B"] == 0)
    if opt.get("force_calc2_sbu"):
        if ("MAT 132", SUMMER1, "B") in x: m.Add(x["MAT 132", SUMMER1, "B"] == 1)
        else: m.Add(0 == 1)

    p_cache = {}
    def p_ok(p, t, inc):
        key = (p, t, inc)
        if key not in p_cache:
            d = done(p, t, inc)
            p_cache[key] = 0 if isinstance(d, int) else reify_pos(d, f"po_{p}_{t}{int(inc)}")
        return p_cache[key]

    def add_req(cid, t, l, xv, req_dnf, inc, tag):
        if req_dnf == []:
            m.Add(xv == 0)
        elif req_dnf not in (None, [[]]):
            if len(req_dnf) == 1:
                for p in req_dnf[0]: m.Add(done(p, t, inc) >= xv)
            else:
                alts = []
                for ai, alt in enumerate(req_dnf):
                    oks = [p_ok(p, t, inc) for p in alt]
                    if any(isinstance(o, int) and o == 0 for o in oks): continue
                    if not oks: alts = None; break
                    b = m.NewBoolVar(f"{tag}_{cid}_{t}{l}_{ai}")
                    m.AddBoolAnd(oks).OnlyEnforceIf(b)
                    m.AddBoolOr([o.Not() for o in oks]).OnlyEnforceIf(b.Not())
                    alts.append(b)
                if alts is not None: m.Add(sum(alts) >= 1).OnlyEnforceIf(xv)

    for (cid, t, l), xv in x.items():
        c = C[cid]
        if cid != "ESE 300":
            add_req(cid, t, l, xv, c["prereq"], c["same"], "alt")
        add_req(cid, t, l, xv, c["coreq"], True, "calt")   # corequisite = SAME term OR BEFORE
        if c["standing"]:
            earned = BASE_CR + sum(C[p]["pl"][(s, ll)][0] * vv for (p, s, ll), vv in x.items() if s < t)
            m.Add(earned >= STANDING[c["standing"]] * xv)
        if cid == "ESE 440":
            m.Add(sum(done(e, t) for e in EL_IDS if e in C) >= 2 * xv)

    # Term loads + counting credits (MIN12 excludes Spring 2 / Summer 2, so no dead ec4/ec5 vars are built)
    tot = [sum(C[c]["pl"][(tt, l)][0] * v for (c, tt, l), v in x.items() if tt == t) for t in range(NT)]
    cnt = {t: sum(C[c]["pl"][(tt, l)][1] * v for (c, tt, l), v in x.items() if tt == t)
           for t in MIN12 + [OPT_FS]}

    for t in range(1, NT):
        cap = opt.get("spring2_cap", FS_CAP) if t == SPRING2 else FS_CAP if t in FS else SUM_CAP
        m.Add(tot[t] <= cap)
    hard = set(opt.get("hard_set", ()))
    if hard:
        for t in SUMMER: m.Add(sum(v for (c, tt, l), v in x.items() if tt == t and c in hard) <= 1)
    for t in MIN12:
        m.Add(cnt[t] >= 12)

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
    if opt.get("no_extra_ge"):
        for (c, t, l), v in x.items():
            if c in GE_IDS: m.Add(v == 0)
    if opt.get("min_ge"):
        m.Add(sum(v for (c, t, l), v in x.items() if c in GE_IDS) >= opt["min_ge"])
    if opt.get("force_pair") is not None:
        ps = set(opt["force_pair"])
        for eid, sv in sel.items(): m.Add(sv == (1 if eid in ps else 0))

    # Admission requirement (degree/residency totals section intentionally deleted per spec)
    m.Add(sum(C[c]["pl"][(t, l)][0] * v for (c, t, l), v in x.items() if C[c]["qual"] and l == "B" and t <= SPRING2) >= ADM_MIN)

    # Cross-enrollment visiting caps (SBU visiting <= 24 total before Spring 2, <= 9 per SCCC Fall/Spring term)
    if opt.get("visit_caps"):
        m.Add(sum(C[c]["pl"][(tt, l)][0] * v for (c, tt, l), v in x.items() if l == "B" and tt < SPRING2) <= VISIT_TOT_CAP)
        for tfs in (SPRING1, FALL2):
            m.Add(sum(C[c]["pl"][(tt, l)][0] * v for (c, tt, l), v in x.items() if l == "B" and tt == tfs) <= VISIT_FS_CAP)

    # Exactly bound metric vars (AddMaxEquality / AddMinEquality — ZERO floating slack)
    fs_act = [t for t in FS if t > 0 and not (opt.get("no_f5") and t == OPT_FS)]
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
        mc = sum(v for (c, tt, l), v in x.items() if tt == t and c in ("MAT 203", "MAT 211", "MAT 303"))
        if not isinstance(mc, int):
            o = m.NewIntVar(0, 4, f"om_{t}")
            m.AddMaxEquality(o, [0, mc - 2])
            om.append(o)

    hi_ce, lo_ce = m.NewIntVar(0, 30, "hi_ce"), m.NewIntVar(0, 30, "lo_ce")
    ce_base = [tot[6], tot[7], tot[9], tot[10]]
    if opt.get("no_f5"):
        ce_list = ce_base
    else:
        f5_m = m.NewIntVar(0, 30, "f5_m")
        m.Add(f5_m == tot[OPT_FS]).OnlyEnforceIf(u5)
        m.Add(f5_m == tot[FALL3]).OnlyEnforceIf(u5.Not())
        ce_list = ce_base + [f5_m]
    m.AddMaxEquality(hi_ce, ce_list)
    m.AddMinEquality(lo_ce, ce_list)

    calc2 = x["MAT 132", SUMMER1, "B"] if ("MAT 132", SUMMER1, "B") in x else 0
    ge_used = sum(v for (c, t, l), v in x.items() if c in GE_IDS)
    ctx = {"C": C, "x": x, "sel": sel, "w": w, "seqB": seqB, "u5": u5, "tot": tot,
           "calc2": calc2, "ge_used": ge_used, "peak": peak, "ex12": ex12,
           "om": sum(om), "s4": tot[SUMMER4], "s3": tot[SUMMER3], "spread": hi_ce - lo_ce}
    return m, ctx


def extract(solver, ctx, opt, cfg, bucket):
    C = ctx["C"]
    plan = {tn: [] for tn in TERMS}
    for (c, t, l), v in ctx["x"].items():
        if solver.Value(v): plan[TERMS[t]].append([c, l])
    for k in plan: plan[k].sort()
    fs_t = [t for t in FS if t > 0]
    tot_t = [sum(C[c]["pl"][(t, l)][0] for c, l in plan[TERMS[t]]) for t in range(NT)]
    used_fs = [tot_t[t] for t in fs_t if tot_t[t] > 0]
    used_ce = [tot_t[t] for t in (6, 7, 9, 10, 12) if tot_t[t] > 0]
    ge_list = sorted(c for t in range(NT) for c, _ in plan[TERMS[t]] if c in GE_IDS)
    xfer = BASE_CR + sum(C[c]["pl"][(t, l)][0] for t in range(NT) for c, l in plan[TERMS[t]] if l == "S")
    tot_cr = BASE_CR + sum(tot_t)
    # Build browser-compatible 17-slot plan + course pl mapping (Winter lists stay empty)
    b_plan = {tn: (plan[tn] if tn in plan else []) for tn in BROWSER_TERMS}
    b_courses = {cid: {"label": c["label"], "waste": False, "qual": c["qual"],
                       "pl": {f"{TO_BROWSER_IDX[t]}|{l}": list(v) for (t, l), v in c["pl"].items()},
                       "ese_w": {str(TO_BROWSER_IDX[t]): v for t, v in c["ese_w"].items()}}
                 for cid, c in C.items()}
    return {
        "config": cfg, "bucket": bucket, "plan": b_plan, "waiver": bool(solver.Value(ctx["w"])),
        "phys_b": bool(solver.Value(ctx["seqB"])), "last_term": TERMS[max(t for t in range(NT) if plan[TERMS[t]])],
        "used_f5": tot_t[OPT_FS] > 0, "s3_cr": tot_t[SUMMER3], "s4_cr": tot_t[SUMMER4], "sp2_cr": tot_t[SPRING2],
        "winter_cr": 0, "summer_cr": sum(tot_t[t] for t in SUMMER),
        "fs_loads": {TERMS[t]: tot_t[t] for t in fs_t if tot_t[t] > 0},
        "peak_fs": max(used_fs), "excess_over_12": sum(max(0, v - 12) for v in used_fs),
        "spread_ce": max(used_ce) - min(used_ce), "total_cr": tot_cr, "transfer_cr": xfer, "sbu_cr": tot_cr - xfer,
        "sbu_qual": sum(C[c]["pl"][(t, l)][0] for t in range(SPRING2 + 1) for c, l in plan[TERMS[t]] if C[c]["qual"] and l == "B"),
        "waste_cr": 0, "ge_used": len(ge_list), "ge_list": ge_list,
        "extra_electives": sorted(c for t in range(NT) for c, _ in plan[TERMS[t]] if c in EXTRA_IDS),
        "pre_ese": sorted({c for t in range(SPRING2) for c, l in plan[TERMS[t]] if c.startswith("ESE") and l == "B"}),
        "ese124": next(f"{TERMS[t]}@{l}" for t in range(NT) for c, l in plan[TERMS[t]] if c == "ESE 124"),
        "calc2_sbu": any(c == "MAT 132" and loc == "B" for c, loc in plan["Summer 1"]),
        "tent_118_summer": any(c == "ESE 118" and SEAS[t] == "Summer" for t in range(NT) for c, _ in plan[TERMS[t]]),
        "options": {k: (list(v) if isinstance(v, (set, tuple, frozenset)) else v) for k, v in opt.items()},
        "courses": b_courses,
    }


def plan_sig(r):
    ti = {n: i for i, n in enumerate(BROWSER_TERMS)}
    return tuple(sorted((c, ti[tn], l) for tn in BROWSER_TERMS for c, l in r["plan"][tn]))


def x_sig(solver, x):
    return tuple(sorted((c, TO_BROWSER_IDX[t], l) for (c, t, l), v in x.items() if solver.Value(v)))


def solve_opt(data, opt, mode, cfg, limit_s=20, num_workers=1):
    m, ctx = build_model(data, opt)
    stages = ([("Calc2@SBU", ctx["calc2"]), ("S4", ctx["s4"]), ("peak", ctx["peak"]),
               ("ex12", ctx["ex12"]), ("spread", ctx["spread"]), ("math_ov", ctx["om"]),
               ("GE", ctx["ge_used"]), ("S3", ctx["s3"]), ("F5", ctx["u5"])]
              if mode == "balanced" else
              [("Calc2@SBU", ctx["calc2"]), ("S4", ctx["s4"]), ("F5", ctx["u5"]),
               ("peak", ctx["peak"]), ("ex12", ctx["ex12"]), ("spread", ctx["spread"]),
               ("math_ov", ctx["om"]), ("GE", ctx["ge_used"]), ("S3", ctx["s3"])])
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


def _opt_worker(args_t):
    key, mode, opt = args_t
    return key, mode, solve_opt(_G_DATA, opt, mode, key, 18, 1)


def _wave_pair_worker(args_t):
    """GIL-free single-bucket, single-pair wave worker (never mutates global seen state)."""
    pair, s_opt, per, budget, prior_sigs, ckey, blab = args_t
    from_browser = {b: i for i, b in enumerate(TO_BROWSER_IDX)}
    m, ctx = build_model(_G_DATA, s_opt)
    x = ctx["x"]
    for sig in prior_sigs:
        loc_sig = tuple((c, from_browser[bt], l) for c, bt, l in sig if bt in from_browser)
        if len(loc_sig) == len(sig) and all(k in x for k in loc_sig):
            s_set = set(loc_sig)
            m.AddBoolOr([v.Not() if k in s_set else v for k, v in x.items()])
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = 1
    local, done_all, hit_cap, timed_out = [], False, False, False
    deadline = time.time() + budget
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
        sig_b = x_sig(sv, x)
        local.append((sig_b, extract(sv, ctx, s_opt, ckey, blab)))
        raw_set = {k for k, v in x.items() if sv.Value(v)}
        m.AddBoolOr([v.Not() if k in raw_set else v for k, v in x.items()])
    if not done_all and not timed_out and len(local) >= per:
        hit_cap = True
    return pair, local, done_all, hit_cap, timed_out


def enum_all_buckets_parallel(data, base, buckets, cap_extra, seen_sigs, seen_by_pair, pair_counts, workers):
    """Wave-based 12-core ProcessPoolExecutor:
    - Only ACCEPTED schedules enter seen_sigs / seen_by_pair (never bans discarded candidates).
    - True Wave 2+ top-up across open pairs when a subset of pairs is infeasible.
    - Reports 'timeout' ONLY on an actual solver timeout (not when a pair hits per-wave cap).
    """
    global _G_DATA
    _G_DATA = data
    all_pairs = [tuple(sorted((EXTRA_IDS[i], EXTRA_IDS[j]))) for i in range(len(EXTRA_IDS)) for j in range(i + 1, len(EXTRA_IDS))]
    all_out, bstats, total_acc = [], [], 0
    ctx = mp.get_context("fork")

    with ProcessPoolExecutor(max_workers=workers, mp_context=ctx) as pool:
        for ckey, blab, bex, quota in buckets:
            if total_acc >= cap_extra:
                bstats.append((ckey, blab, 0, quota, "global_cap")); continue
            out_b, any_timeout, exhausted_pairs = [], False, set()
            open_pairs = sorted(all_pairs, key=lambda p: (pair_counts.get(p, 0), p))
            # Up to 4 parallel waves per bucket to fill quota cleanly with zero wasted banning
            for wave_idx in range(4):
                rem = min(quota - len(out_b), cap_extra - total_acc)
                if rem <= 0 or not open_pairs:
                    break
                # Wave 1 uses tight per so almost zero candidates are discarded; later waves top up from open pairs
                per = max(1, (rem + len(open_pairs) - 1) // len(open_pairs)) if wave_idx == 0 else max(2, (rem + len(open_pairs) - 1) // len(open_pairs))
                budget = 1.2 if wave_idx == 0 else 1.8
                jobs = [(p, {**base, **bex, "force_pair": p}, per, budget, frozenset(seen_by_pair[p]), ckey, blab)
                        for p in open_pairs]
                results = list(pool.map(_wave_pair_worker, jobs))
                # Round-robin merge so no single pair monopolizes quota; ONLY accepted schedules enter seen_sigs/seen_by_pair!
                next_open = []
                added_wave = 0
                max_len = max((len(items) for _, items, _, _, _ in results), default=0)
                for j in range(max_len):
                    if len(out_b) >= quota or total_acc >= cap_extra: break
                    for p, items, _da, _hc, _to in results:
                        if len(out_b) >= quota or total_acc >= cap_extra: break
                        if j >= len(items): continue
                        sig, rec = items[j]
                        if sig in seen_sigs: continue
                        seen_sigs.add(sig)
                        seen_by_pair[p].add(sig)
                        pair_counts[p] += 1
                        out_b.append(rec)
                        total_acc += 1
                        added_wave += 1
                for p, _items, da, hc, to in results:
                    if to: any_timeout = True
                    if da:
                        exhausted_pairs.add(p)
                    elif hc or to:
                        next_open.append(p)
                open_pairs = sorted(next_open, key=lambda p: (pair_counts.get(p, 0), p))
                if added_wave == 0 and not any(to for _, _, _, _, to in results):
                    break
            all_out.extend(out_b)
            if len(out_b) >= quota:
                status = "capped"
            elif not open_pairs and not any_timeout:
                status = "exhausted"
            elif any_timeout:
                status = "timeout"
            else:
                status = "partial"
            bstats.append((ckey, blab, len(out_b), quota, status))
    return all_out, bstats


def _verify_chunk(off, ug, chunk, start_idx):
    b_to_l = {b: i for i, b in enumerate(TO_BROWSER_IDX)}
    bad, local_sigs, err_msgs = 0, [], []
    # Independent manual prereq/coreq table matching the NEW specifications
    manual_pre = {"MAT 132": ["MAT 131"], "MAT 203": ["MAT 132"], "MAT 211": ["MAT 131"], "MAT 303": ["MAT 132"],
                  "PHY 132": ["PHY 131"], "PHY 126": ["PHY 125"], "PHY 127": ["PHY 125"]}
    manual_co = {"PHY 131": ["MAT 131"], "PHY 125": ["MAT 131"],
                 "PHY 132": ["MAT 132"], "PHY 126": ["MAT 132"], "PHY 127": ["MAT 132"],
                 "ESE 123": ["MAT 131"], "ESE 305": ["ESE 271"], "ESE 346": ["ESE 306"], "ESE 360": ["ESE 346"]}
    for offset, r in enumerate(chunk):
        idx = start_idx + offset
        errs, P, spec, opt = [], r["plan"], r["courses"], r["options"]
        local_sigs.append(plan_sig(r))
        # Ensure zero courses placed in any Winter term
        for wn in ("Winter 1", "Winter 2", "Winter 3", "Winter 4"):
            if P.get(wn): errs.append(f"winter used {wn}")
        pl = {}
        for bt, tn in enumerate(BROWSER_TERMS):
            for c, l in P[tn]:
                if bt not in b_to_l: errs.append(f"bad term {tn}"); continue
                if c in pl: errs.append(f"{c} dup")
                pl[c] = (b_to_l[bt], l)
        cr = lambda c: spec[c]["pl"][f"{TO_BROWSER_IDX[pl[c][0]]}|{pl[c][1]}"][0]
        cnt = lambda c: spec[c]["pl"][f"{TO_BROWSER_IDX[pl[c][0]]}|{pl[c][1]}"][1]
        pb = r["phys_b"]
        need = REQ_ESE + ["MAT 131", "MAT 132", "MAT 203", "MAT 211", "MAT 303", "CHE 131"]
        need += ["PHY 125", "PHY 126", "PHY 127"] if pb else ["PHY 131", "PHY 132"]
        for c in need:
            if c not in pl: errs.append(f"missing {c}")
        if pb and any(c in pl for c in ("PHY 131", "PHY 132", "PHY 133", "PHY 134")): errs.append("mixed phys")
        if not pb and any(c in pl for c in ("PHY 125", "PHY 126", "PHY 127", "PHY 133", "PHY 134")): errs.append("mixed phys")
        el = [c for c in pl if c.startswith("ESE") and c not in REQ_ESE]
        if len(el) != 7 or not all(f"ESE {n}" in el for n in REQ_EL): errs.append("electives")
        if pl.get("MAT 131", (9,))[0] != SPRING1 or pl.get("MAT 132", (9,))[0] != SUMMER1: errs.append("MAT131/132 term")
        if opt.get("no_calc2_sbu") and pl.get("MAT 132") == (SUMMER1, "B"): errs.append("calc2@SBU")
        if opt.get("force_calc2_sbu") and pl.get("MAT 132") != (SUMMER1, "B"): errs.append("force_calc2_sbu")
        for c, (t, l) in pl.items():
            if f"{TO_BROWSER_IDX[t]}|{l}" not in spec[c]["pl"]: errs.append(f"bad slot {c}")
            if c.startswith("ESE"):
                if l != "B": errs.append(f"ESE@S {c}")
                if c == "ESE 124":
                    if t in (SUMMER1, SUMMER2): errs.append("124 non-CompE summer")
                    if opt.get("no_cross") and t < SPRING2: errs.append("124 cross")
                else:
                    if SEAS[t] not in off.get(c, set()): errs.append(f"ESE off {c}")
                    if opt.get("no_tentative") and c == "ESE 118" and SEAS[t] == "Summer": errs.append("118sum")
                    if t < SPRING2: errs.append(f"preSp2 {c}")
                    if t < FALL3 and c in ug and ug[c]["major_restricted"]: errs.append(f"restr<F3 {c}")
            if opt.get("no_cross") and ((PHASE[t] == "SCCC") == (l == "B")): errs.append(f"cross {c}")
        wvr = "ESE 300" in pl and "ESE 280" in pl and pl["ESE 300"][0] <= pl["ESE 280"][0]
        if wvr and opt.get("no_waiver"): errs.append("waiver forbidden")
        if not wvr and opt.get("force_waiver"): errs.append("waiver required")
        if "CHE 131" in pl and pl["CHE 131"][0] < SPRING2 and pl["CHE 131"][1] == "B":
            errs.append("CHE 131 @SBU during SCCC forbidden")
        if opt.get("force_phys_b") is True and not pb: errs.append("force_phys_b=True")
        if opt.get("force_phys_b") is False and pb: errs.append("force_phys_b=False")
        for c, (t, l) in pl.items():
            dn = {p for p, (s, _) in pl.items() if s < t}
            sm = {p for p, (s, _) in pl.items() if s <= t}
            for p in manual_pre.get(c, ()):
                if p not in dn: errs.append(f"{c} pre {p}")
            for p in manual_co.get(c, ()):
                if p not in sm: errs.append(f"{c} co {p}")
            if c in ug or c in USER_PRE:
                ex = USER_PRE.get(c) or ug[c]["prereq"]
                if not ev(TRUE if (c == "ESE 300" and wvr) else ex, dn): errs.append(f"{c} ug pre")
            if c in ug or c in USER_CO:
                co_ex = USER_CO.get(c) or ug[c]["coreq"]
                if not ev(co_ex, sm): errs.append(f"{c} ug co")
            if c in ug and l == "B" and cr(c) != ug[c]["credits"]:
                errs.append(f"{c} credits {cr(c)}!={ug[c]['credits']}")
            if c == "ESE 271" and not (("PHY 127" in sm) or ("PHY 132" in sm)):
                errs.append("ESE 271 co PHY127/132")
            if c in ug and ug[c]["standing"] and BASE_CR + sum(cr(p) for p in dn) < STANDING[ug[c]["standing"]]:
                errs.append(f"{c} stand")
            if c == "ESE 440" and sum(1 for p in dn if p in el) < 2: errs.append("440 el")
        eu = 0
        tot_by_t = [0] * NT
        for t in range(NT):
            cs = [c for c, _ in P[TERMS[t]]]
            tot_t = sum(cr(c) for c in cs)
            tot_by_t[t] = tot_t
            cap = opt.get("spring2_cap", FS_CAP) if t == SPRING2 else FS_CAP if t in FS else SUM_CAP
            if t and tot_t > cap: errs.append(f"{TERMS[t]} cap")
            if t in SUMMER and sum(1 for c in cs if c in set(opt.get("hard_set", ()))) > 1: errs.append(f"{TERMS[t]} hard")
            n = sum(cnt(c) for c in cs if not (t in (SPRING2, SUMMER2) and spec[c]["ese_w"]))
            if t in (SPRING2, SUMMER2):
                ese = sum(spec[c]["ese_w"].get(str(TO_BROWSER_IDX[t]), 0) for c in cs if spec[c]["ese_w"])
                eu += ese; n += min(ese, max(0, opt.get("ese_tsm", ESE_TSM_MAX) - (eu - ese)))
            if t in MIN12 and n < 12: errs.append(f"{TERMS[t]} <12")
            if t == OPT_FS and cs and n < 12: errs.append("F5 <12")
        if opt.get("visit_caps"):
            if sum(cr(c) for c, (t, l) in pl.items() if l == "B" and t < SPRING2) > VISIT_TOT_CAP: errs.append("vc24")
            for tfs in (SPRING1, FALL2):
                if sum(cr(c) for c, (t, l) in pl.items() if l == "B" and t == tfs) > VISIT_FS_CAP: errs.append(f"vc9 {tfs}")
        fs_act = [t for t in FS if t > 0 and not (opt.get("no_f5") and t == OPT_FS)]
        calc_peak = max(tot_by_t[t] for t in fs_act)
        calc_ex12 = sum(max(0, tot_by_t[t] - 12) for t in fs_act)
        used_ce = [tot_by_t[t] for t in (6, 7, 9, 10, 12) if tot_by_t[t] > 0]
        calc_sprd = max(used_ce) - min(used_ce)
        ge_used_list = [c for c in pl if c in GE_IDS]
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
        if opt.get("no_extra_ge") and ge_used_list: errs.append("no_extra_ge")
        if opt.get("min_ge") and len(ge_used_list) < opt["min_ge"]: errs.append("min_ge")
        if opt.get("force_pair") is not None and sorted(c for c in pl if c in EXTRA_IDS) != sorted(opt["force_pair"]):
            errs.append("force_pair")
        qual = sum(cr(c) for c, (t, l) in pl.items() if spec[c]["qual"] and l == "B" and t <= SPRING2)
        if qual < ADM_MIN: errs.append("qual<10")
        tot_cr = BASE_CR + sum(cr(c) for c in pl)
        xfer = BASE_CR + sum(cr(c) for c, (_, l) in pl.items() if l == "S")
        if (r["peak_fs"], r["excess_over_12"], r["spread_ce"], r["ge_used"],
            r["s3_cr"], r["s4_cr"], r["total_cr"], r["transfer_cr"], r["sbu_cr"], r["sbu_qual"],
            r["waiver"], r["used_f5"], r["calc2_sbu"], r["tent_118_summer"], r["phys_b"]) != (
            calc_peak, calc_ex12, calc_sprd, len(ge_used_list),
            tot_by_t[SUMMER3], tot_by_t[SUMMER4], tot_cr, xfer, tot_cr - xfer, qual,
            wvr, tot_by_t[OPT_FS] > 0, pl.get("MAT 132") == (SUMMER1, "B"),
            "ESE 118" in pl and SEAS[pl["ESE 118"][0]] == "Summer", "PHY 125" in pl):
            errs.append("stored metric mismatch")
        if errs:
            bad += len(errs)
            if len(err_msgs) < 15: err_msgs.append(f"VERIFY ERR #{idx} [{r['config']}] {r['bucket']}: {errs[:5]}")
    return bad, local_sigs, err_msgs


def _verify_chunk_mp(args_t):
    chunk, start_idx = args_t
    return _verify_chunk(_G_OFF, _G_UG, chunk, start_idx)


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
    opt = {**base, "visit_caps": True, "force_f5": True, "force_s4_free": True, "max_fs_load": 13,
           "cap_includes_spring2": True, "no_extra_ge": True}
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
    pairs_check = [tuple(sorted((EXTRA_IDS[i], EXTRA_IDS[j]))) for i in range(len(EXTRA_IDS)) for j in range(i + 1, len(EXTRA_IDS))]
    regions = {
        "S4_used": sum(1 for r in plans if r["s4_cr"] > 0),
        "3sem_phys_125_127": sum(1 for r in plans if r["phys_b"]),
        "ESE124_early_SCCC": sum(1 for r in plans if r["ese124"].startswith(("Spring 1", "Fall 2"))),
        "ESE124_TSM": sum(1 for r in plans if r["ese124"].startswith("Spring 2")),
        "PHY_in_CompE_summer": sum(1 for r in plans if any(c.startswith("PHY ") for tn in ("Summer 3", "Summer 4") for c, _ in r["plan"][tn])),
        "GE_used_any": sum(1 for r in plans if r["ge_used"] > 0),
        "GE_0": sum(1 for r in plans if r["ge_used"] == 0),
        "MAT211_Su1_SBU": sum(1 for r in plans if any(c == "MAT 211" and l == "B" for c, l in r["plan"]["Summer 1"])),
        "MAT_PHY_at_SBU_SCCC": sum(1 for r in plans if any(c.startswith(("MAT ", "PHY ")) and l == "B" for tn in ("Spring 1", "Summer 1", "Fall 2") for c, l in r["plan"][tn])),
        "calc2_at_SBU": sum(1 for r in plans if r["calc2_sbu"]),
        "waiver_used": sum(1 for r in plans if r["waiver"]),
        "waiver_no_same_term_440": sum(1 for r in plans if r["waiver"] and any(c == "ESE 280" for tn in TERMS for c, _ in r["plan"][tn]) and
                                       next(t for t, tn in enumerate(TERMS) for c, _ in r["plan"][tn] if c == "ESE 280") !=
                                       next(t for t, tn in enumerate(TERMS) for c, _ in r["plan"][tn] if c == "ESE 440")),
        "summer_10cr": sum(1 for r in plans if any(sum(r["courses"][c]["pl"][f"{TO_BROWSER_IDX[t]}|{l}"][0] for c, l in r["plan"][TERMS[t]]) == 10 for t in SUMMER)),
        "winter_used": sum(1 for r in plans if any(r["plan"][wn] for wn in ("Winter 1", "Winter 2", "Winter 3", "Winter 4"))),
        "CHE_at_SBU_SCCC": sum(1 for r in plans if any(c == "CHE 131" and l == "B" for tn in ("Spring 1", "Summer 1", "Fall 2") for c, l in r["plan"][tn])),
        "wvr_bucket_no_waiver": sum(1 for r in plans if r["bucket"].endswith("-wvr") and not r["waiver"]),
    }
    return {
        "bug1_callbacks_for_fixed_x": cb.n,
        "unsorted_pairs": sum(1 for p in pairs_check if p != tuple(sorted(p))),
        "extra_pairs_covered": f"{len({tuple(sorted(r['extra_electives'])) for r in plans})}/36",
        "zero_buckets": [(c, b, g, q, st) for c, b, g, q, st in bstats if g == 0],
        "regions": regions,
    }


def fmt_detail(r, idx):
    C, opt = r["courses"], r["options"]
    fs = "/".join(f"{k.replace('Spring ', 'Sp').replace('Fall ', 'F')}:{v}" for k, v in r["fs_loads"].items())
    out = [f"--- #{idx} [{r['config']}] ({r['bucket']}) | last={r['last_term']} | peak={r['peak_fs']} cr | ex12={r['excess_over_12']} | sprd={r['spread_ce']} | S3={r['s3_cr']} S4={r['s4_cr']} | GE={r['ge_used']} | wvr={'Y' if r['waiver'] else 'N'} | 118s={'Y' if r['tent_118_summer'] else 'N'} | physB={'Y' if r['phys_b'] else 'N'} | {fs} ---",
           "  Fall 1    [SCCC done] 14 cr: SPN 111, COM 100, WRT 102, MAT 120X, TCE 100"]
    cum, ese_rem = BASE_CR, opt.get("ese_tsm", ESE_TSM_MAX)
    for t in range(1, NT):
        bt = TO_BROWSER_IDX[t]
        cs = r["plan"][TERMS[t]]
        if not cs:
            if SEAS[t] in ("Fall", "Spring") or t == SUMMER4: out.append(f"  {TERMS[t]:9s} [{PHASE[t]:9s}]  - (free)")
            continue
        tt = sum(C[c]["pl"][f"{bt}|{l}"][0] for c, l in cs)
        ct = sum(C[c]["pl"][f"{bt}|{l}"][1] for c, l in cs if not (t in (SPRING2, SUMMER2) and C[c]["ese_w"]))
        if t in (SPRING2, SUMMER2):
            used_ese = min(ese_rem, sum(C[c]["ese_w"].get(str(bt), 0) for c, _ in cs))
            ese_rem -= used_ese; ct += used_ese
        cum += tt
        lab = {"SCCC": "SCCC", "TSM": "SBU-TSM", "COMPE": "SBU-CompE"}[PHASE[t]]
        items = [f"opt-GE {c[3:]} ({GE_NAME[c[3:]]}, {'SBU' if l=='B' else 'SCCC'})" if c.startswith("GE-")
                 else C[c]["label"] + (" @SBU" if l == "B" and PHASE[t] == "SCCC" else " @SCCC" if l == "S" and PHASE[t] != "SCCC" else "")
                 for c, l in cs]
        out.append(f"  {TERMS[t]:9s} [{lab:9s}] {tt:2d} cr ({ct:2d} cnt) cum {cum:3d}: " + ", ".join(items))
    out.append(f"  Totals: {r['total_cr']} cr (SCCC {r['transfer_cr']}, SBU {r['sbu_cr']}, qual@SBU<=Sp2 {r['sbu_qual']}, ESE124={r['ese124']}, extra=[{', '.join(r['extra_electives'])}])\n")
    return "\n".join(out) + "\n"


def fmt_compact(r, idx):
    fs = " ".join(f"{k.replace('Spring ', 'Sp').replace('Fall ', 'F')}={v}" for k, v in r["fs_loads"].items())
    C, parts = r["courses"], []
    for t in range(1, NT):
        bt = TO_BROWSER_IDX[t]
        cs = r["plan"][TERMS[t]]
        if not cs: continue
        tn = TERMS[t].replace("Spring ", "Sp").replace("Summer ", "Su").replace("Fall ", "F")
        tt = sum(C[c]["pl"][f"{bt}|{l}"][0] for c, l in cs)
        sn = lambda c, l: (f"GE:{c[3:]}@{'B' if l=='B' else 'S'}" if c.startswith("GE-")
                           else f"E{c[4:]}" if c.startswith("ESE ")
                           else (f"M{c[4:]}" if c.startswith("MAT ") else f"P{c[4:]}" if c.startswith("PHY ") else "CHE" if c == "CHE 131" else c.replace(" ", ""))
                           + ("@B" if l == "B" and PHASE[t] == "SCCC" else "@S" if l == "S" and PHASE[t] != "SCCC" else ""))
        parts.append(f"{tn}({tt}):" + ",".join(sn(c, l) for c, l in cs))
    return (f"#{idx:04d} [{','.join(r.get('configs', [r['config']]))}] {r['bucket']} | last={r['last_term']} pk={r['peak_fs']} ex12={r['excess_over_12']} sprd={r['spread_ce']} "
            f"S3={r['s3_cr']} S4={r['s4_cr']} GE={r['ge_used']} wvr={'Y' if r['waiver'] else 'N'} "
            f"118s={'Y' if r['tent_118_summer'] else 'N'} pb={'Y' if r['phys_b'] else 'N'} tot={r['total_cr']} | {fs}\n  " + " | ".join(parts) + "\n")


def matching_configs(rec):
    """Return every named config satisfied by this unique schedule (fixes global-seen config hiding)."""
    P, spec = rec["plan"], rec["courses"]
    pl = {}
    for bt, tn in enumerate(BROWSER_TERMS):
        for c, l in P[tn]:
            pl[c] = (bt, l)
    has_cross = any((PHASE[TO_BROWSER_IDX.index(t)] == "SCCC") == (l == "B") for c, (t, l) in pl.items())
    uses_118_sum = "ESE 118" in pl and BROWSER_TERMS[pl["ESE 118"][0]].startswith("Summer")
    pb = rec["phys_b"]
    calc2_b = pl.get("MAT 132") == (BROWSER_TERMS.index("Summer 1"), "B")
    cr = lambda c: spec[c]["pl"][f"{pl[c][0]}|{pl[c][1]}"][0]
    sp1, f2, sp2 = BROWSER_TERMS.index("Spring 1"), BROWSER_TERMS.index("Fall 2"), BROWSER_TERMS.index("Spring 2")
    vc_ok = (sum(cr(c) for c, (t, l) in pl.items() if l == "B" and t < sp2) <= VISIT_TOT_CAP
             and sum(cr(c) for c, (t, l) in pl.items() if l == "B" and t == sp1) <= VISIT_FS_CAP
             and sum(cr(c) for c, (t, l) in pl.items() if l == "B" and t == f2) <= VISIT_FS_CAP)
    cfgs = []
    if not pb and vc_ok:
        cfgs.append("S")
        if not uses_118_sum: cfgs.append("S-noT")
    if not pb and not has_cross:
        cfgs.append("nocross")
        if not uses_118_sum: cfgs.append("nocross-noT")
    if pb and vc_ok:
        cfgs.append("physB")
        if not uses_118_sum: cfgs.append("physB-noT")
    if vc_ok and calc2_b:
        cfgs.append("calc2-SBU")
    return cfgs


class _TeeStream:
    """Mirror stdout to logs.txt (overwritten on every run)."""
    def __init__(self, stream, log_file):
        self._stream, self._log = stream, log_file

    def write(self, data):
        self._stream.write(data)
        self._log.write(data)
        return len(data)

    def flush(self):
        self._stream.flush()
        self._log.flush()


def main():
    global _G_DATA
    ap = argparse.ArgumentParser()
    ap.add_argument("--cap", type=int, default=5500)
    ap.add_argument("--workers", type=int, default=os.cpu_count() or 4)
    args = ap.parse_args()
    log_path = HERE / "logs.txt"
    orig_stdout = sys.stdout
    with open(log_path, "w") as log_fh:
        sys.stdout = _TeeStream(orig_stdout, log_fh)
        try:
            _run_main(args)
        finally:
            sys.stdout.flush()
            sys.stdout = orig_stdout


def _run_main(args):
    global _G_DATA
    t0, cpu0, data = time.time(), os.times(), load_data()
    _G_DATA = data
    # Keep no_calc2_sbu=True on standard S/S-noT/physB/physB-noT so MAT 132 @SBU doesn't crowd out
    # SCCC-Calc-2 cross-enrollment plans; dedicated calc2-SBU buckets explicitly set no_calc2_sbu=False, force_calc2_sbu=True.
    base = dict(no_f5=False, no_waiver=False, no_tentative=False, ese_tsm=ESE_TSM_MAX,
                hard_set=HARD_DEF, no_calc2_sbu=True)
    # hardN/hardW removed; ESE 305 is now inside HARD_DEF; ESE 124 allowed after Fall 1 (except non-CompE summers) in all cross configs
    configs = [
        ("S",           dict(visit_caps=True)),
        ("S-noT",       dict(visit_caps=True, no_tentative=True)),
        ("nocross",     dict(no_cross=True)),
        ("nocross-noT", dict(no_cross=True, no_tentative=True)),
        ("physB",       dict(visit_caps=True, phy_b=True, force_phys_b=True)),
        ("physB-noT",   dict(visit_caps=True, phy_b=True, force_phys_b=True, no_tentative=True)),
        ("calc2-SBU",   dict(visit_caps=True, no_calc2_sbu=False, force_calc2_sbu=True)),
    ]

    print(f"PHASE 1: Multiprocess optimal matrix ({len(configs)*2} solves on {args.workers} processes)...", flush=True)
    seen, seen_by_pair, pair_counts, opt_plans, all_opt_plans, matrix = set(), collections.defaultdict(set), collections.Counter(), [], [], []
    opt_jobs = [(key, mode, {**base, **extra}) for key, extra in configs for mode in ("balanced", "fastest")]
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=mp.get_context("fork")) as pool:
        for key, mode, r in pool.map(_opt_worker, opt_jobs):
            row = {"config": key, "mode": mode, "feasible": r is not None}
            if r:
                all_opt_plans.append(r)
                sg = plan_sig(r)
                if sg not in seen:
                    seen.add(sg)
                    sp = tuple(sorted(r["extra_electives"]))
                    seen_by_pair[sp].add(sg); pair_counts[sp] += 1; opt_plans.append(r)
                row.update(last=r["last_term"], peak=r["peak_fs"], ex12=r["excess_over_12"], spread=r["spread_ce"],
                           S3=r["s3_cr"], S4=r["s4_cr"], Sp2=r["sp2_cr"], GE=r["ge_used"],
                           waiver=r["waiver"], tent118=r["tent_118_summer"], phys_b=r["phys_b"],
                           qual=r["sbu_qual"], ese124=r["ese124"], fs=r["fs_loads"])
                print(f"[{time.time()-t0:5.1f}s] {key:12s} {mode:8s} | {r['last_term']:8s} pk={r['peak_fs']} ex12={r['excess_over_12']:2d} S3={r['s3_cr']:2d} S4={r['s4_cr']:2d} GE={r['ge_used']} pb={'Y' if r['phys_b'] else '-'} wvr={'Y' if r['waiver'] else '-'} 124={r['ese124']}", flush=True)
            matrix.append(row)

    print(f"\nPHASE 2: 36-way pair-partitioned multiprocess enumeration (cap={args.cap}, workers={args.workers})...", flush=True)
    all_plans = list(opt_plans)
    # Main configs (balanced + fastest); dedicated calc2-SBU explicitly unlocks MAT 132 @SBU
    buckets = [
        # Main visiting-capped S (Calc 2 @SCCC; any OTHER MAT/PHY @SBU allowed during SCCC)
        ("S",           "F5-pk13-0GE-noW",     dict(visit_caps=True, no_waiver=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, no_extra_ge=True), 140),
        ("S",           "F5-pk13-0GE-wvr",     dict(visit_caps=True, force_waiver=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, no_extra_ge=True), 140),
        ("S",           "F5-pk13-S3free-0GE",  dict(visit_caps=True, force_f5=True, force_s3_free=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, no_extra_ge=True), 130),
        ("S",           "F5-pk13-optGE",       dict(visit_caps=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, min_ge=1), 130),
        ("S",           "F5-pk14-0GE",         dict(visit_caps=True, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, no_extra_ge=True), 120),
        ("S",           "F5-pk15-0GE",         dict(visit_caps=True, force_f5=True, force_s4_free=True, min_peak=15, max_peak=15, no_extra_ge=True), 100),
        ("S",           "F5-CEpk13-Sp2gt13",   dict(visit_caps=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=False, min_spring2=14), 100),
        ("S",           "Sp4-pk14-0GE",        dict(visit_caps=True, force_f5=False, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, no_extra_ge=True), 130),
        ("S",           "Sp4-pk15-optGE",      dict(visit_caps=True, force_f5=False, force_s4_free=True, max_fs_load=15, cap_includes_spring2=True, min_ge=1), 110),
        ("S",           "S4used-pk13-0GE",     dict(visit_caps=True, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, no_extra_ge=True), 110),
        ("S",           "pk16-19-S4free",      dict(visit_caps=True, force_s4_free=True, min_peak=16, max_peak=19), 100),
        # S-noT (incl. pk16-19 & F5-CEpk13-Sp2gt13)
        ("S-noT",       "F5-pk13-0GE-wvr",     dict(visit_caps=True, no_tentative=True, force_waiver=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, no_extra_ge=True), 130),
        ("S-noT",       "F5-pk13-S3free-0GE",  dict(visit_caps=True, no_tentative=True, force_f5=True, force_s3_free=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, no_extra_ge=True), 120),
        ("S-noT",       "F5-pk13-optGE",       dict(visit_caps=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, min_ge=1), 120),
        ("S-noT",       "F5-pk14-0GE",         dict(visit_caps=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, no_extra_ge=True), 110),
        ("S-noT",       "F5-pk15-0GE",         dict(visit_caps=True, no_tentative=True, force_f5=True, force_s4_free=True, min_peak=15, max_peak=15, no_extra_ge=True), 90),
        ("S-noT",       "F5-CEpk13-Sp2gt13",   dict(visit_caps=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=False, min_spring2=14), 80),
        ("S-noT",       "S4used-pk13-0GE",     dict(visit_caps=True, no_tentative=True, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, no_extra_ge=True), 100),
        ("S-noT",       "pk16-19-S4free",      dict(visit_caps=True, no_tentative=True, force_s4_free=True, min_peak=16, max_peak=19), 80),
        # No cross-enrollment (incl. S3free, Sp2gt13, pk16-19 on nocross-noT)
        ("nocross",     "F5-pk13-0GE-noW",     dict(no_cross=True, no_waiver=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, no_extra_ge=True), 120),
        ("nocross",     "F5-pk13-0GE-wvr",     dict(no_cross=True, force_waiver=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, no_extra_ge=True), 120),
        ("nocross",     "F5-pk13-optGE",       dict(no_cross=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, min_ge=1), 110),
        ("nocross",     "F5-pk14-0GE",         dict(no_cross=True, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, no_extra_ge=True), 100),
        ("nocross",     "F5-pk15-0GE",         dict(no_cross=True, force_f5=True, force_s4_free=True, min_peak=15, max_peak=15, no_extra_ge=True), 80),
        ("nocross",     "F5-CEpk13-Sp2gt13",   dict(no_cross=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=False, min_spring2=14), 80),
        ("nocross",     "Sp4-pk14-0GE",        dict(no_cross=True, force_f5=False, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, no_extra_ge=True), 120),
        ("nocross",     "Sp4-pk15-optGE",      dict(no_cross=True, force_f5=False, force_s4_free=True, max_fs_load=15, cap_includes_spring2=True, min_ge=1), 90),
        ("nocross",     "S4used-pk13-0GE",     dict(no_cross=True, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, no_extra_ge=True), 90),
        ("nocross",     "pk16-19-S4free",      dict(no_cross=True, force_s4_free=True, min_peak=16, max_peak=19), 80),
        ("nocross-noT", "F5-pk13-0GE",         dict(no_cross=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, no_extra_ge=True), 110),
        ("nocross-noT", "F5-pk13-S3free-0GE",  dict(no_cross=True, no_tentative=True, force_f5=True, force_s3_free=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, no_extra_ge=True), 90),
        ("nocross-noT", "F5-pk13-optGE",       dict(no_cross=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, min_ge=1), 100),
        ("nocross-noT", "F5-pk14-0GE",         dict(no_cross=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, no_extra_ge=True), 90),
        ("nocross-noT", "F5-pk15-0GE",         dict(no_cross=True, no_tentative=True, force_f5=True, force_s4_free=True, min_peak=15, max_peak=15, no_extra_ge=True), 80),
        ("nocross-noT", "F5-CEpk13-Sp2gt13",   dict(no_cross=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=False, min_spring2=14), 70),
        ("nocross-noT", "S4used-pk13-0GE",     dict(no_cross=True, no_tentative=True, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, no_extra_ge=True), 80),
        ("nocross-noT", "pk16-19-S4free",      dict(no_cross=True, no_tentative=True, force_s4_free=True, min_peak=16, max_peak=19), 70),
        # 3-semester physics (PHY 125/126/127, Calc 2 @SCCC; incl. physB-noT F5-pk14 & pk16-19)
        ("physB",       "F5-pk13-optGE",       dict(visit_caps=True, phy_b=True, force_phys_b=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, min_ge=1), 120),
        ("physB",       "F5-pk13-noW-optGE",   dict(visit_caps=True, phy_b=True, force_phys_b=True, no_waiver=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, min_ge=1), 90),
        ("physB",       "F5-pk14-optGE",       dict(visit_caps=True, phy_b=True, force_phys_b=True, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, min_ge=1), 90),
        ("physB",       "Sp4-pk15-optGE",      dict(visit_caps=True, phy_b=True, force_phys_b=True, force_f5=False, force_s4_free=True, max_fs_load=15, cap_includes_spring2=True, min_ge=1), 90),
        ("physB",       "S4used-pk13-optGE",   dict(visit_caps=True, phy_b=True, force_phys_b=True, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, min_ge=1), 80),
        ("physB",       "pk16-19-optGE",       dict(visit_caps=True, phy_b=True, force_phys_b=True, force_s4_free=True, min_peak=16, max_peak=19, min_ge=1), 80),
        ("physB-noT",   "F5-pk13-optGE",       dict(visit_caps=True, phy_b=True, force_phys_b=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, min_ge=1), 100),
        ("physB-noT",   "F5-pk14-optGE",       dict(visit_caps=True, phy_b=True, force_phys_b=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, min_ge=1), 80),
        ("physB-noT",   "S4used-pk13-optGE",   dict(visit_caps=True, phy_b=True, force_phys_b=True, no_tentative=True, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, min_ge=1), 80),
        ("physB-noT",   "pk16-19-optGE",       dict(visit_caps=True, phy_b=True, force_phys_b=True, no_tentative=True, force_s4_free=True, min_peak=16, max_peak=19, min_ge=1), 70),
        # Dedicated Calc 2 at SBU buckets (incl. physB-calc2-SBU!)
        ("calc2-SBU",   "F5-pk13-0GE",         dict(visit_caps=True, no_calc2_sbu=False, force_calc2_sbu=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, no_extra_ge=True), 110),
        ("calc2-SBU",   "F5-pk13-optGE",       dict(visit_caps=True, no_calc2_sbu=False, force_calc2_sbu=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, min_ge=1), 100),
        ("calc2-SBU",   "Sp4-pk14-0GE",        dict(visit_caps=True, no_calc2_sbu=False, force_calc2_sbu=True, force_f5=False, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, no_extra_ge=True), 90),
        ("calc2-SBU",   "S4used-pk13-0GE",     dict(visit_caps=True, no_calc2_sbu=False, force_calc2_sbu=True, force_s4_used=True, max_fs_load=13, cap_includes_spring2=True, no_extra_ge=True), 80),
        ("calc2-SBU",   "noT-F5-pk13-0GE",     dict(visit_caps=True, no_calc2_sbu=False, force_calc2_sbu=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, no_extra_ge=True), 80),
        ("calc2-SBU",   "physB-F5-pk13-optGE", dict(visit_caps=True, no_calc2_sbu=False, force_calc2_sbu=True, phy_b=True, force_phys_b=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, min_ge=1), 90),
    ]
    quota_sum = sum(q for _, _, _, q in buckets)
    cap_extra = max(0, args.cap - len(all_plans))
    if len(opt_plans) + quota_sum > args.cap:
        print(f"WARNING: --cap {args.cap} is below opt ({len(opt_plans)}) + sum(quotas) ({quota_sum}) = {len(opt_plans) + quota_sum}; honoring --cap strictly.", flush=True)
    found_all, bstats = enum_all_buckets_parallel(data, base, buckets, cap_extra, seen, seen_by_pair, pair_counts, workers=args.workers)
    all_plans.extend(found_all)
    for r in all_plans:
        r["configs"] = matching_configs(r)
    for ckey, blab, got, quota, status in bstats:
        print(f"  {ckey:12s} {blab:18s} -> +{got:3d}/{quota:3d} ({status})", flush=True)
    print(f"[{time.time()-t0:5.1f}s] Phase 2 complete: +{len(found_all)} unique plans -> tot={len(all_plans)}", flush=True)

    cfg_rk = {k: i for i, (k, _) in enumerate(configs)}
    all_plans.sort(key=lambda r: (r["s4_cr"] > 0, r["s4_cr"], r["peak_fs"],
                                  r["excess_over_12"], r["spread_ce"], r["ge_used"], r["s3_cr"],
                                  int(r["calc2_sbu"]), cfg_rk.get(r["config"], 99), r["config"]))

    print(f"\nPHASE 3: Parallel independent verification ({args.workers} workers) & audit...", flush=True)
    bad, dups = verify_all(data, all_plans, workers=args.workers)
    audit = audit_bugs(data, base, all_plans, bstats)
    print(f"Verify: {len(all_plans)} schedules | errors={bad} | dups={dups}")
    print(f"Audit Bug 1: callbacks_for_fixed_x={audit['bug1_callbacks_for_fixed_x']} | unsorted_pairs={audit['unsorted_pairs']} | extra_pairs={audit['extra_pairs_covered']}")
    print(f"Zero buckets: {audit['zero_buckets']}")
    print("Regions:", audit["regions"])
    if bad or dups: sys.exit(1)

    OUT_DIR.mkdir(exist_ok=True)
    txt_p = HERE / "all_available_schedules.txt"
    with open(txt_p, "w") as f:
        f.write("TSM_REWRITE: UPDATED SPECS (NO WINTERS, SUM<=10, NEW PHY/WAIVER/GE/ESE124/STANDING)\n" + "=" * 108 + "\n")
        f.write(f"Unique verified schedules: {len(all_plans)} (cap {args.cap}, quota_sum {quota_sum}) | errors={bad} | dups={dups}\n")
        f.write(f"Audit: callbacks_per_fixed_x={audit['bug1_callbacks_for_fixed_x']} | unsorted_pairs={audit['unsorted_pairs']} | extra_pairs={audit['extra_pairs_covered']}\n")
        f.write("Regions: " + ", ".join(f"{k}={v}" for k, v in audit["regions"].items()) + "\n\n")
        f.write("SECTION 1: CONFIGURATION MATRIX\n" + "-" * 108 + "\n")
        f.write(f"{'config':12s}{'mode':9s}{'ok':4s}{'last':9s}{'pk':3s}{'ex':4s}{'S3':3s}{'S4':3s}{'Sp2':4s}{'GE':3s}{'pb':3s}{'wvr':4s}{'ESE124':14s}{'FS loads'}\n")
        for r in matrix:
            if not r["feasible"]: f.write(f"{r['config']:12s}{r['mode']:9s}NO\n"); continue
            f.write(f"{r['config']:12s}{r['mode']:9s}{'yes':4s}{r['last']:9s}{r['peak']:<3d}{r['ex12']:<4d}{r['S3']:<3d}{r['S4']:<3d}{r['Sp2']:<4d}{r['GE']:<3d}{'Y' if r['phys_b'] else '-':3s}{'Y' if r['waiver'] else '-':4s}{r['ese124']:14s}{'/'.join(str(v) for v in r['fs'].values())}\n")
        f.write("\nSECTION 2: BUCKET COUNTS\n" + "-" * 108 + "\n")
        for ckey, blab, g, q, st in bstats:
            f.write(f"  {ckey:12s} {blab:18s}: {g:4d} / {q:4d}  [{st}]\n")
        f.write("\n\nSECTION 3: DETAILED BEST PLANS (ONE PER CONFIG + MODE)\n" + "=" * 108 + "\n\n")
        for i, r in enumerate(all_opt_plans, 1): f.write(fmt_detail(r, i) + "\n")
        f.write("\nSECTION 4: ALL UNIQUE VERIFIED SCHEDULES (SORTED BEST-FIRST)\n" + "=" * 108 + "\n\n")
        for i, r in enumerate(all_plans, 1): f.write(fmt_compact(r, i))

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
    print(f"\nDONE in {wall:.1f}s wall | {cpu_used:.1f}s CPU ({eff_cores:.2f}x effective cores) -> {txt_p.name} ({txt_p.stat().st_size/1024/1024:.2f} MB), schedules_v4.json ({(OUT_DIR/'schedules_v4.json').stat().st_size/1024/1024:.2f} MB)")


if __name__ == "__main__":
    main()
