#!/usr/bin/env python3
"""
Suffolk (SCCC) -> SBU Technological Systems Management (TSM) -> SBU Computer Engineering planner, v2.

Every course placement is (course, term, location) with location S = taught at SCCC, B = taught at SBU.
Cross-enrollment is allowed: SBU courses while still at SCCC, SCCC courses while at SBU.

Timeline (Fall 1 done: SPN 111, COM 100, WRT 102, MAT 120X, TCE 100 = 14 cr)
  SCCC phase  : Winter 1, Spring 1, Summer 1, Fall 2, Winter 2
  SBU as TSM  : Spring 2, Summer 2
  SBU as CompE: Fall 3 ... Fall 5   (Summer 4 should stay free, Fall 5 is the cap)

The "12 credits that count toward the current major" rule is checked per term:
  SCCC phase -> SCCC courses on the Major X list;  TSM -> SBU courses on the TSM list (+ at most
  ESE_TSM_ELECTIVE_CREDITS of 300-level ESE as TSM electives);  CompE -> CompE requirement courses.
"""
import argparse, json, sys
from pathlib import Path
from ortools.sat.python import cp_model
import schedule_builder as sb

TERMS = ["Fall 1", "Winter 1", "Spring 1", "Summer 1", "Fall 2", "Winter 2", "Spring 2", "Summer 2",
         "Fall 3", "Winter 3", "Spring 3", "Summer 3", "Fall 4", "Winter 4", "Spring 4", "Summer 4", "Fall 5"]
SEAS = ["Fall", "Winter", "Spring", "Summer", "Fall", "Winter", "Spring", "Summer",
        "Fall", "Winter", "Spring", "Summer", "Fall", "Winter", "Spring", "Summer", "Fall"]
PHASE = ["SCCC"] * 6 + ["TSM"] * 2 + ["COMPE"] * 9
NT = len(TERMS)
WINTER = [t for t in range(NT) if SEAS[t] == "Winter"]
SUMMER = [t for t in range(NT) if SEAS[t] == "Summer"]
FS = [t for t in range(NT) if SEAS[t] in ("Fall", "Spring")]
MIN12 = [2, 4, 6, 8, 10, 12, 14]
OPT_FS = 16
SPRING2, SUMMER3, SUMMER4 = 6, 11, 15
BASE_CREDITS = 14
FS_CAP, SUMMER_CAP, WINTER_CAP = 19, 9, 4           # SBU: 12-19 normal; >19 / >9 in a summer is an overload
TOTAL_DEGREE_CREDITS, MAX_TRANSFER, SBU_RESIDENCY = 120, 84, 36
ADMISSION_CREDITS = 10                                # qualifying credits taken AT SBU before Summer 2
STANDING = {3: 56, 4: 85}
ESE_TSM_ELECTIVE_CREDITS = 3                          # ESE (300-level) counts toward TSM only as leftover elective credits
# "Hard" courses: a summer may contain at most ONE of them (request).  MAT 132 and PHY 131 are named by the user;
# the rest of the calculus/physics sequence is my reading of "etc."  ESE 305 (43/50 in the difficulty report) is the
# only ESE course >= 39 that is offered in summer, so it is added in the "wide" set.
HARD_CORE = ("MAT 132", "PHY 131")
HARD_DEFAULT = HARD_CORE + ("MAT 203", "MAT 303", "PHY 132", "PHY 125", "PHY 126", "PHY 127")
HARD_WIDE = HARD_DEFAULT + ("ESE 305",)
SUFFOLK_MAT211_CR = 4                                 # implied by the user's "MAT 303 + PHY 132 + MAT 211 = 12 cr"

REQ_ESE = ["ESE 123", "ESE 118", "ESE 271", "ESE 272", "ESE 305", "ESE 280", "ESE 345", "ESE 382", "ESE 440",
           "ESE 441", "ESE 122", "ESE 306", "ESE 124", "ESE 224", "ESE 333", "ESE 344", "ESE 301", "ESE 300"]
REQUESTED_ELECTIVES = [355, 375, 381, 356, 323]
EXTRA_ELECTIVE_POOL = [337, 342, 346, 343, 358, 360, 388, 457, 327]
N_ELECTIVES = 7
ELECTIVE_CREDITS = {355: 4, 381: 4}
USER_PREREQ = {"ESE 346": ("course", "ESE 306")}
ASSUMED_DONE = {"WRT 102", "SPN 111", "COM 100", "MAT 120X", "TCE 100"}
GE = ["HUM", "GLO", "USA", "ARTS", "SBS"]
GE_NAME = {"HUM": "ENG 102", "GLO": "HIS 101/102", "USA": "HIS 103/104", "ARTS": "Arts elective", "SBS": "SOC 101"}
# SBU courses that count toward TSM (specialization CS, EST core/electives) - any of them can be a filler
TSM_FILLERS = {"CSE 114": 4, "ISE 218": 3, "EST 194": 3, "EST 202": 3, "EST 100": 3, "EST 106": 3, "EST 291": 3,
               "EST 305": 3}


class Course:
    def __init__(self, cid, kind, label=None, waste=False, qual=False, prereq=None, same_term_ok=False):
        self.id, self.kind, self.label, self.waste, self.qual = cid, kind, label or cid, waste, qual
        self.prereq, self.same_term_ok = prereq, same_term_ok
        self.pl, self.standing, self.ese_w = {}, 0, {}      # pl[(t, loc)] = (credits, counted)

    def put(self, terms, loc, cr, cnt):
        for t in terms:
            self.pl[(t, loc)] = (cr, cnt)


def dnf(expr, plan, assumed):
    k = expr[0]
    if k == "true":
        return [frozenset()]
    if k == "false":
        return []
    if k == "course":
        c = sb.ALIASES.get(expr[1], expr[1])
        if c in plan:
            return [frozenset([c])]
        return [frozenset()] if c in assumed else []
    if k == "or":
        res = []
        for e in expr[1]:
            res += dnf(e, plan, assumed)
        return list(dict.fromkeys(res))
    res = [frozenset()]
    for e in expr[1]:
        sub = dnf(e, plan, assumed)
        res = list({a | b for a in res for b in sub})
    return res


def build_courses(data, opt):
    off, ug, credits = data["offered"], data["ug"], data["credits"]
    C = {}
    S_MAIN, S_WIN, TSMT = [2, 3, 4], [1, 5], [6, 7]
    CNW = [t for t in range(8, NT) if SEAS[t] != "Winter"]
    CFS = [t for t in CNW if SEAS[t] in ("Fall", "Spring")]
    cross = not opt.get("no_cross", False)
    SX = [6, 7, 11] if cross else []                       # SCCC courses while at SBU
    BX = [2, 3, 4] if cross else []                        # SBU courses while at SCCC

    def new(cid, kind="req", **kw):
        C[cid] = Course(cid, kind, **kw)
        return C[cid]
    # ---- math -----------------------------------------------------------------------------------------
    c = new("MAT 131", prereq=[[]], qual=True); c.put([2], "S", 4, 4)
    c = new("MAT 132", prereq=[["MAT 131"]], qual=True); c.put([3], "S", 4, 4)
    if cross:
        c.put([3], "B", 4, 0)                              # Calc 2 at SBU in Summer 1 (penalized)
    c = new("MAT 200", "opt", prereq=[["MAT 132"]], waste=True); c.put([4], "S", 3, 3)
    for m, crs, crb in (("MAT 203", 4, 4), ("MAT 211", SUFFOLK_MAT211_CR, 3), ("MAT 303", 4, 4)):
        c = new(m, prereq=[["MAT 131"]] if m == "MAT 211" else [["MAT 132"]], qual=True)
        c.put([4], "S", crs, crs); c.put(SX[:2], "S", crs, 0)
        c.put(BX[2:], "B", crb, 0); c.put(TSMT, "B", crb, 0); c.put(CNW, "B", crb, crb)
    # ---- sciences ---------------------------------------------------------------------------------------
    c = new("PHY 131", "physA", prereq=[["MAT 131"]], same_term_ok=True, qual=True)
    c.put(S_MAIN, "S", 4, 4); c.put(SX[:2], "S", 4, 0); c.put(BX, "B", 4, 0); c.put(TSMT, "B", 4, 3); c.put(CFS, "B", 4, 4)
    c = new("PHY 132", "physA", prereq=[["PHY 131"]], qual=True)
    c.put([3, 4], "S", 4, 4); c.put(SX[:2], "S", 4, 0); c.put([3, 4], "B", 4, 0) if cross else None
    c.put(TSMT, "B", 4, 3); c.put(CFS, "B", 4, 4)
    c = new("CHE 131", prereq=[[]], label="CHE 131 (Suffolk: e.g. CHE 133)")
    c.put(S_MAIN, "S", 4, 4); c.put(SX[:2], "S", 4, 0); c.put(BX, "B", 4, 0); c.put(TSMT, "B", 4, 4); c.put(CNW, "B", 4, 4)
    if opt.get("phy_b"):
        for pid, crd, pre, lab in (("PHY 125", 3, [["MAT 131"]], False), ("PHY 127", 3, [["PHY 125"]], False),
                                   ("PHY 126", 3, [["PHY 127"]], False), ("PHY 133", 1, [[]], True), ("PHY 134", 1, [[]], True)):
            c = new(pid, "physB", prereq=pre, same_term_ok=(pid == "PHY 125"), qual=True)
            c.put(BX, "B", crd, 0)
            c.put(TSMT, "B", crd, 0 if lab else crd)
            c.put(CFS, "B", crd, crd)
    # ---- general education: one course per SBC category, at either school --------------------------------------
    for g in GE:
        c = new(f"GE-{g}", prereq=[[]], label=GE_NAME[g])
        c.put(S_WIN, "S", 3, 0); c.put(S_MAIN, "S", 3, 3)
        c.put(SX + [9, 13] if cross else [], "S", 3, 0)
        c.put(TSMT + list(range(8, NT)), "B", 3, 0)
        c.put(BX + S_WIN if cross else [], "B", 3, 0)
    # ---- fillers --------------------------------------------------------------------------------------------
    if not opt["cse101_done"]:
        c = new("CSE 101", "opt", prereq=[[]], waste=True)
        c.put(S_MAIN, "S", 4, 4); c.put(TSMT, "B", 4, 4); c.put(BX, "B", 4, 0)
    for i in (1, 2):
        c = new(f"TCE PE {i}", "opt", prereq=[[]], waste=True); c.put(S_MAIN, "S", 1, 1)
    for f, crd in TSM_FILLERS.items():
        c = new(f, "opt", prereq=[[]], waste=True); c.put(TSMT, "B", crd, crd)
    # ---- ESE -------------------------------------------------------------------------------------------------
    pool = list(REQ_ESE) + [f"ESE {n}" for n in REQUESTED_ELECTIVES + EXTRA_ELECTIVE_POOL]
    plan_ids = set(C) | set(pool)
    for code in pool:
        expr = USER_PREREQ.get(code) or (ug[code]["prereq"] if code in ug else sb.TRUE)
        alts = [sorted(a) for a in dnf(expr, plan_ids, ASSUMED_DONE)]
        elective = code not in REQ_ESE
        cr = credits[code] if code in credits else ELECTIVE_CREDITS.get(int(code[4:]), 3)
        restricted = bool(code in ug and ug[code]["major_restricted"])
        if opt.get("allow_124_tsm") and code == "ESE 124":
            restricted = False
        seasons = off.get(code, set())
        if opt["no_tentative"] and code == "ESE 118":
            seasons = seasons - {"Summer"}
        c = new(code, "elective" if elective else "req", prereq=alts,
                qual=(code in REQ_ESE and code not in ("ESE 300", "ESE 301")))
        c.standing = ug[code]["standing"] if code in ug else 0
        for t in range(2, NT):
            if SEAS[t] not in seasons:
                continue
            if t in (2, 3, 4):
                ce = opt.get("cross_ese", ())
                if cross and ((ce == "all" and not restricted) or (ce != "all" and code in ce)):
                    c.pl[(t, "B")] = (cr, 0)
            elif t in TSMT:
                if not restricted:
                    c.pl[(t, "B")] = (cr, 0)
                    c.ese_w[t] = cr if (opt.get("ese_tsm", 3) >= 99 or (int(code[4:]) >= 300 and cr == 3)) else 0
            elif t >= 8:
                c.pl[(t, "B")] = (cr, cr)
    return C


def solve(data, opt):
    C = build_courses(data, opt)
    m = cp_model.CpModel()
    x = {}
    for c in C.values():
        for (t, l) in c.pl:
            if opt["no_f5"] and t == OPT_FS:
                continue
            x[c.id, t, l] = m.NewBoolVar(f"x_{c.id}_{t}{l}")
    by_c = {}
    for (cid, t, l), v in x.items():
        by_c.setdefault(cid, []).append((t, l, v))

    def done(p, t, incl=False):
        return sum(v for (s, l, v) in by_c.get(p, []) if (s <= t if incl else s < t))

    def here(p, t):
        return sum(v for (s, l, v) in by_c.get(p, []) if s == t)
    w = m.NewBoolVar("waiver")
    if opt["no_waiver"]:
        m.Add(w == 0)
    elective_ids = [f"ESE {n}" for n in REQUESTED_ELECTIVES + EXTRA_ELECTIVE_POOL]
    sel = {}
    seqB = m.NewBoolVar("physics_sequence_B")
    if not opt.get("phy_b"):
        m.Add(seqB == 0)
    for c in C.values():
        tot = sum(v for (_, _, v) in by_c.get(c.id, []))
        if c.kind == "physA":
            m.Add(tot == 1 - seqB)
        elif c.kind == "physB":
            m.Add(tot == seqB)
        elif c.kind == "req":
            m.Add(tot == 1)
        elif c.kind == "opt":
            m.Add(tot <= 1)
        else:
            n = int(c.id[4:])
            if n in REQUESTED_ELECTIVES:
                m.Add(tot == 1); sel[c.id] = 1
            else:
                s = m.NewBoolVar(""); m.Add(tot == s); sel[c.id] = s
    m.Add(sum(s for s in sel.values() if not isinstance(s, int)) == N_ELECTIVES - len(REQUESTED_ELECTIVES))
    m.Add(here("MAT 131", 2) == 1)
    m.Add(here("MAT 132", 3) == 1)
    # prerequisites
    for (cid, t, l), xv in x.items():
        c = C[cid]
        if cid == "ESE 300":
            m.Add(done("ESE 280", t) + w >= xv)
        elif c.prereq == []:
            m.Add(xv == 0)
        elif c.prereq not in (None, [[]]):
            alts = []
            for alt in c.prereq:
                b = m.NewBoolVar("")
                for p in alt:
                    m.Add(done(p, t, c.same_term_ok) >= 1).OnlyEnforceIf(b)
                alts.append(b)
            m.Add(sum(alts) >= 1).OnlyEnforceIf(xv)
        if c.standing:
            earned = BASE_CREDITS + sum(C[p].pl[(s, ll)][0] * vv for (p, s, ll), vv in x.items() if s < t)
            m.Add(earned >= STANDING[c.standing] * xv)
        if cid == "ESE 440":
            m.Add(sum(done(e, t) for e in elective_ids if e in C) >= 2 * xv)
        if cid == "ESE 122":
            m.Add(xv <= done("ESE 123", t) + here("ESE 123", t))
    if opt.get("phy_b"):
        for t in range(NT):                      # labs are taken with their lectures
            m.Add(here("PHY 133", t) == here("PHY 125", t))
            m.Add(here("PHY 134", t) == here("PHY 126", t))
    for t in range(NT):
        a, b = here("ESE 280", t), here("ESE 440", t)
        if any(k[0] in ("ESE 280", "ESE 440") and k[1] == t for k in x):
            m.Add(a == b).OnlyEnforceIf(w)
    # term loads
    tot, cnt_plain = {}, {}
    for t in range(NT):
        tot[t] = sum(C[c].pl[(tt, l)][0] * v for (c, tt, l), v in x.items() if tt == t)
        cnt_plain[t] = 0
    ec = {t: m.NewIntVar(0, 40, f"ec{t}") for t in (6, 7)}
    for t in (6, 7):
        wsum = sum(C[c].ese_w.get(t, 0) * v for (c, tt, l), v in x.items() if tt == t and C[c].ese_w.get(t, 0))
        m.Add(ec[t] <= wsum)
    m.Add(ec[6] + ec[7] <= opt.get("ese_tsm", ESE_TSM_ELECTIVE_CREDITS))
    cnt = {}
    for t in range(NT):
        cnt[t] = sum(C[c].pl[(tt, l)][1] * v for (c, tt, l), v in x.items() if tt == t and not (t in (6, 7) and C[c].ese_w))
        if t in (6, 7):
            cnt[t] = cnt[t] + ec[t]
    for t in range(1, NT):
        cap = FS_CAP if t in FS else SUMMER_CAP if t in SUMMER else WINTER_CAP
        if t == SPRING2:
            cap = opt.get("spring2_cap", 19)
        m.Add(tot[t] <= cap)
    for t in WINTER:
        m.Add(sum(v for (c, tt, l), v in x.items() if tt == t) <= 1)
    hard = set(opt.get("hard_set", ()))
    for t in SUMMER:
        if hard:
            m.Add(sum(v for (c, tt, l), v in x.items() if tt == t and c in hard) <= 1)
    for t in MIN12:
        if t == SPRING2 and opt.get("spring2_zero"):
            continue                                  # request: Spring 2 has no 12-credit requirement
        m.Add(cnt[t] >= 12)
    if not opt["no_f5"]:
        u5 = m.NewBoolVar("used_f5")
        for (c, t, l), v in x.items():
            if t == OPT_FS:
                m.Add(v <= u5)
        m.Add(cnt[OPT_FS] >= 12 * u5)
        m.Add(tot[OPT_FS] <= FS_CAP * u5)
    else:
        u5 = 0
    # degree-level rules
    allc = lambda cond: sum(C[c].pl[(t, l)][0] * v for (c, t, l), v in x.items() if cond(t, l))
    m.Add(BASE_CREDITS + allc(lambda t, l: True) >= TOTAL_DEGREE_CREDITS)
    m.Add(BASE_CREDITS + allc(lambda t, l: l == "S") <= MAX_TRANSFER)
    m.Add(allc(lambda t, l: l == "B") >= SBU_RESIDENCY)
    # CompE entry: >= 10 qualifying credits taken AT SBU before Summer 2 (any SBU course in a term <= Spring 2)
    m.Add(sum(C[c].pl[(t, l)][0] * v for (c, t, l), v in x.items() if C[c].qual and l == "B" and t <= SPRING2) >= ADMISSION_CREDITS)
    if opt.get("visit_caps"):
        # SBU visiting/non-matriculated rules: <= 24 credits total, <= 9 per fall/spring semester
        pre = lambda t, tt: tt < 6 if t is None else tt == t
        m.Add(sum(C[c].pl[(tt, l)][0] * v for (c, tt, l), v in x.items() if l == "B" and tt < 6) <= 24)
        for tfs in (2, 4):
            m.Add(sum(C[c].pl[(tt, l)][0] * v for (c, tt, l), v in x.items() if l == "B" and tt == tfs) <= 9)
    if opt.get("sketch"):
        for (cid, t, l) in opt["sketch"]:
            m.Add(x[cid, t, l] == 1)
    # ---- objectives (lexicographic) -------------------------------------------------------------------------------
    calc2 = x["MAT 132", 3, "B"] if ("MAT 132", 3, "B") in x else 0
    s4 = tot[SUMMER4]
    waste = sum(C[c].pl[(t, l)][0] * v for (c, t, l), v in x.items() if C[c].waste)
    peak = m.NewIntVar(0, 30, "peak")
    for t in FS:
        if t in (2, 4) or t >= 6:
            m.Add(peak >= tot[t])
    over = []
    for t in range(1, NT):
        mc = sum(v for (c, tt, l), v in x.items() if tt == t and c in ("MAT 200", "MAT 203", "MAT 211", "MAT 303"))
        o = m.NewIntVar(0, 4, ""); m.Add(o >= mc - 2); over.append(o)
    hi, lo = m.NewIntVar(0, 30, ""), m.NewIntVar(0, 30, "")
    for t in (8, 10, 12, 14):
        m.Add(hi >= tot[t]); m.Add(lo <= tot[t])
    tentative = sum(v for (c, t, l), v in x.items() if c == "ESE 118" and t in SUMMER)
    stages = [("Calc 2 taken at SBU", calc2), ("Summer 4 credits", s4), ("Fall 5 used", u5), ("peak term load", peak),
              ("math overload", sum(over)), ("CompE load spread", hi - lo), ("relies on tentative summer ESE 118", tentative),
              ("Summer 3 credits", tot[SUMMER3]), ("wasted credits", waste)]
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 90
    solver.parameters.num_workers = 8
    result = {"stages": []}
    for name, expr in stages:
        m.Minimize(expr)
        status = solver.Solve(m)
        if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            return None
        val = round(solver.ObjectiveValue())
        result["stages"].append((name, val, status == cp_model.OPTIMAL))
        m.Add(expr <= val)
    plan = {name: [] for name in TERMS}
    for (c, t, l), v in x.items():
        if solver.Value(v):
            plan[TERMS[t]].append([c, l])
    for k in plan:
        plan[k].sort()
    result.update({"plan": plan, "waiver": bool(solver.Value(w)), "phys_b": bool(solver.Value(seqB)), "options": {k: (list(v) if isinstance(v, (set, tuple, frozenset)) else v) for k, v in opt.items() if k != "sketch"},
                   "courses": {c.id: {"label": c.label, "waste": c.waste, "qual": c.qual,
                                      "pl": {f"{t}|{l}": list(v) for (t, l), v in c.pl.items()},
                                      "ese_w": {str(t): v for t, v in c.ese_w.items()}} for c in C.values()}})
    return result


def show(res, out=sys.stdout):
    C = res["courses"]
    cum = BASE_CREDITS
    out.write("Fall 1  [SCCC, done] 14 cr: SPN 111, COM 100, WRT 102, MAT 120X, TCE 100\n")
    for t in range(1, NT):
        cs = res["plan"][TERMS[t]]
        if not cs:
            out.write(f"{TERMS[t]:9s} [{PHASE[t]}] -\n"); continue
        tot = sum(C[c]["pl"][f"{t}|{l}"][0] for c, l in cs)
        cnt = sum(C[c]["pl"][f"{t}|{l}"][1] for c, l in cs if not (t in (6, 7) and C[c]["ese_w"]))
        if t in (6, 7):
            cnt += min(ESE_TSM_ELECTIVE_CREDITS, sum(C[c]["ese_w"].get(str(t), 0) for c, l in cs))
        cum += tot
        lab = {"SCCC": "SCCC", "TSM": "SBU-TSM", "COMPE": "SBU-CompE"}[PHASE[t]]
        def nm(c, l):
            lab = f"gen-ed {c[3:]} ({GE_NAME[c[3:]]}, {'SBU' if l == 'B' else 'SCCC'})" if c.startswith("GE-") else C[c]["label"]
            tag = " @SBU" if (l == "B" and PHASE[t] == "SCCC") else " @SCCC" if (l == "S" and PHASE[t] != "SCCC") else ""
            return lab + (tag if not c.startswith("GE-") else "") + (" *" if C[c]["waste"] else "")
        items = ", ".join(nm(c, l) for c, l in cs)
        out.write(f"{TERMS[t]:9s} [{lab:9s}] {tot:2d} cr ({cnt:2d} count toward 12) cum {cum:3d}: {items}\n")
    out.write(f"(* = wasted/filler credit)  ESE 300 waiver used: {res['waiver']}\n")
    for n, v, o in res["stages"]:
        out.write(f"   {n}: {v}{'' if o else ' (not proven optimal)'}\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--inputs", default="inputs_transfer")
    ap.add_argument("--out", default="transfer_results")
    ap.add_argument("--only", default="")
    args = ap.parse_args()
    d = Path(args.inputs)
    data = {"offered": sb.parse_roster((d / "roster.txt").read_text()),
            "ug": sb.parse_undergrad((d / "undergrad_restrictions.txt").read_text()),
            "credits": sb.parse_program((d / "program.txt").read_text())[0]}
    base = dict(cse101_done=False, no_f5=False, no_waiver=False, no_tentative=False)
    v = lambda **kw: {**base, **kw}
    sketch = [("MAT 131", 2, "S"), ("CHE 131", 2, "S"), ("PHY 131", 2, "S"), ("GE-USA", 2, "S"), ("MAT 132", 3, "S"),
              ("MAT 211", 4, "S"), ("PHY 132", 4, "S"), ("CSE 101", 4, "S"), ("MAT 303", 4, "B"),
              ("ESE 123", 6, "B"), ("ESE 124", 6, "B"), ("GE-GLO", 6, "B"), ("GE-ARTS", 6, "B")]
    variants = [
        ("A  BASE (cross-enrollment, ESE counts toward TSM only up to 3 elective credits)", v()),
        ("B  CSE 101 marked completed", v(cse101_done=True)),
        ("C  ESE 118 NOT offered in summer", v(no_tentative=True)),
        ("D  ESE 300 waiver NOT used", v(no_waiver=True)),
        ("E  Fall 5 not allowed", v(no_f5=True)),
        ("F  NO cross-enrollment (SCCC only while at SCCC, SBU only while at SBU)", v(no_cross=True)),
        ("G  ESE 124 allowed as a TSM student in Spring 2 (your sketch idea), free optimization", v(allow_124_tsm=True)),
        ("H  YOUR SKETCH forced exactly (incl. ESE 123+124, HIS+ART in Spring 2)", v(allow_124_tsm=True, sketch=sketch)),
        ("I  no ESE credit counts toward TSM at all", v(ese_tsm=0)),
    ]
    if args.only:
        variants = [x for x in variants if x[0].startswith(args.only)]
    Path(args.out).mkdir(exist_ok=True)
    allres = []
    with open(Path(args.out) / "transfer_plans.txt", "w") as f:
        for name, opt in variants:
            res = solve(data, opt)
            for out in (f, sys.stdout):
                out.write(f"=== {name} ===\n")
                if res is None:
                    out.write("no feasible plan\n\n")
                else:
                    show(res, out); out.write("\n")
            if res:
                res["name"] = name
                allres.append(res)
    (Path(args.out) / "transfer_plans.json").write_text(json.dumps(allres, indent=1))


if __name__ == "__main__":
    main()
