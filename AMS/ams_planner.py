#!/usr/bin/env python3
"""
AMS CompE Schedule Planner (Summer 2 -> Fall 5).

Everything prior to Summer 2 is FIXED history (NOT validated and NOT counted in peak credits):
  Fall 1   [fixed] 14 cr: SPN 111, COM 100, WRT 102, MAT 120X, TCE 100
  Spring 1 [fixed] 15 cr: CHE 131, MAT 131, PHY 131, HIS 102
  Summer 1 [fixed]  4 cr: MAT 132
  Fall 2   [fixed] 14 cr: PHY 132, MAT 303, MAT 200 (3 cr, does not count for CompE), ANT 102
  Spring 2 [fixed] 13 cr: MAT 211 (3 cr SBU / 4 cr SCCC), MAT 203 (4 cr), TCE 100 (3 cr), ENG 102 (3 cr)
  Total prior credits: 60 cr (conservative; 61 cr if MAT 211 = 4 cr).

CompE requirements apply starting Summer 2:
  * Scheduled terms: Summer 2, Fall 3, Spring 3, Summer 3, Fall 4, Spring 4, Summer 4, Fall 5
  * Every used Fall/Spring semester (Fall 3..Fall 5) must have >= 12 credits minimum.
  * Summers are optional (no minimum, <= 9 cr, at most 1 hard course per summer).
  * Fall 5 is optional (if used, >= 12 cr).
  * Peak credits ONLY measures the scheduled Fall/Spring semesters (Fall 3 .. Fall 5)!
  * Special option: ESE 124 can be marked completed OR scheduled (both are generated).
  * ESE 300 waiver still applies (ESE 280 and ESE 440 taken together after ESE 300).
"""
import argparse
import json
import sys
import time
from pathlib import Path

from ortools.sat.python import cp_model

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import schedule_builder as sb

# Fixed pre-Summer-2 history (NOT validated; NOT included in peak/excess/spread calculations)
FIXED_HISTORY = [
    ("Fall 1",   14, ["SPN 111", "COM 100", "WRT 102", "MAT 120X", "TCE 100"]),
    ("Spring 1", 15, ["CHE 131", "MAT 131", "PHY 131", "HIS 102"]),
    ("Summer 1",  4, ["MAT 132"]),
    ("Fall 2",   14, ["PHY 132", "MAT 303", "MAT 200 (3cr, non-CompE)", "ANT 102"]),
    ("Spring 2", 13, ["MAT 211", "MAT 203", "TCE 100 (3cr)", "ENG 102 (3cr)"]),
]
PRE_CREDITS = sum(cr for _t, cr, _cs in FIXED_HISTORY)  # 60 cr (conservative; 61 if MAT 211 is 4 cr)
PRE_DONE_BASE = {
    "SPN 111", "COM 100", "WRT 102", "MAT 120X", "TCE 100",
    "CHE 131", "MAT 131", "PHY 131", "PHY 133", "HIS 102",
    "MAT 132", "PHY 132", "PHY 134", "MAT 303", "MAT 200", "ANT 102",
    "MAT 211", "MAT 203", "ENG 102",
}

# Scheduled timeline (Summer 2 .. Fall 5) — ONLY these terms are planned, validated, and measured for peak!
SCHED_TERMS = ["Summer 2", "Fall 3", "Spring 3", "Summer 3", "Fall 4", "Spring 4", "Summer 4", "Fall 5"]
SCHED_SEAS  = ["Summer",   "Fall",   "Spring",   "Summer",   "Fall",   "Spring",   "Summer",   "Fall"]
NT = len(SCHED_TERMS)
FS_INDICES = [1, 2, 4, 5, 7]            # Fall 3, Spring 3, Fall 4, Spring 4, Fall 5
MIN12_INDICES = [1, 2, 4, 5]            # Fall 3, Spring 3, Fall 4, Spring 4 (mandatory >= 12)
OPT_FS = 7                              # Fall 5 (optional; if used >= 12)
SUMMER_INDICES = [0, 3, 6]              # Summer 2, Summer 3, Summer 4
SUMMER2, SUMMER3, SUMMER4 = 0, 3, 6

FS_CAP = 19
SUMMER_CAP = 9
TOTAL_DEGREE_CREDITS = 120
STANDING = {3: 56, 4: 85}

HARD_DEFAULT = ("MAT 132", "PHY 131", "MAT 203", "MAT 303", "PHY 132", "PHY 125", "PHY 126", "PHY 127")
HARD_WIDE = HARD_DEFAULT + ("ESE 305",)

REQ_ESE = [
    "ESE 123", "ESE 118", "ESE 271", "ESE 272", "ESE 305", "ESE 280", "ESE 345",
    "ESE 382", "ESE 440", "ESE 441", "ESE 122", "ESE 306", "ESE 124", "ESE 224",
    "ESE 333", "ESE 344", "ESE 301", "ESE 300",
]
REQUESTED_ELECTIVES = [355, 375, 381, 356, 323]
EXTRA_ELECTIVE_POOL = [337, 342, 346, 343, 358, 360, 388, 457, 327]
EXTRA_ELECTIVE_IDS = [f"ESE {n}" for n in EXTRA_ELECTIVE_POOL]
ALL_ELECTIVE_IDS = [f"ESE {n}" for n in REQUESTED_ELECTIVES + EXTRA_ELECTIVE_POOL]
N_ELECTIVES = 7
ELECTIVE_CREDITS = {355: 4, 381: 4}
USER_PREREQ = {"ESE 346": ("course", "ESE 306")}


def dnf(expr, in_plan, assumed):
    k = expr[0]
    if k == "true":
        return [frozenset()]
    if k == "false":
        return []
    if k == "course":
        c = sb.ALIASES.get(expr[1], expr[1])
        if c in in_plan:
            return [frozenset([c])]
        return [frozenset()] if c in assumed else []
    if k == "or":
        res = []
        for e in expr[1]:
            res += dnf(e, in_plan, assumed)
        return list(dict.fromkeys(res))
    res = [frozenset()]
    for e in expr[1]:
        sub = dnf(e, in_plan, assumed)
        res = list({a | b for a in res for b in sub})
    return res


def load_data():
    d = SCRIPT_DIR / "inputs"
    return {
        "offered": sb.parse_roster((d / "roster.txt").read_text()),
        "ug": sb.parse_undergrad((d / "undergrad_restrictions.txt").read_text()),
        "credits": sb.parse_program((d / "program.txt").read_text())[0],
    }


def build_courses(data, opt):
    off, ug, credits = data["offered"], data["ug"], data["credits"]
    ese124_done = bool(opt.get("ese124_done", False))
    no_tentative = bool(opt.get("no_tentative", False))
    assumed = set(PRE_DONE_BASE)
    if ese124_done:
        assumed.add("ESE 124")

    req = [c for c in REQ_ESE if not (ese124_done and c == "ESE 124")]
    pool = req + ALL_ELECTIVE_IDS
    plan_ids = set(pool)
    courses = {}

    for code in pool:
        expr = USER_PREREQ.get(code) or (ug[code]["prereq"] if code in ug else sb.TRUE)
        alts = [sorted(a) for a in dnf(expr, plan_ids, assumed)]
        elective = code not in REQ_ESE
        cr = credits[code] if code in credits else ELECTIVE_CREDITS.get(int(code[4:]), 3)
        seasons = set(off.get(code, set()))
        if no_tentative and code == "ESE 118":
            seasons.discard("Summer")
        allowed_terms = [t for t in range(NT) if SCHED_SEAS[t] in seasons]
        courses[code] = {
            "id": code,
            "kind": "elective" if elective else "req",
            "credits": cr,
            "prereq": alts,
            "standing": ug[code]["standing"] if code in ug else 0,
            "terms": allowed_terms,
        }
    return courses, (PRE_CREDITS + (4 if ese124_done else 0))


def build_model(data, opt):
    courses, start_cr = build_courses(data, opt)
    m = cp_model.CpModel()
    x = {}
    for cid, c in courses.items():
        for t in c["terms"]:
            if opt.get("no_f5") and t == OPT_FS:
                continue
            x[cid, t] = m.NewBoolVar(f"x_{cid}_{t}")

    by_c = {}
    for (cid, t), v in x.items():
        by_c.setdefault(cid, []).append((t, v))

    def done(p, t):
        return sum(v for (s, v) in by_c.get(p, []) if s < t)

    def here(p, t):
        return sum(v for (s, v) in by_c.get(p, []) if s == t)

    w = m.NewBoolVar("waiver")
    if opt.get("no_waiver"):
        m.Add(w == 0)
    if opt.get("force_waiver") is True:
        m.Add(w == 1)

    sel = {}
    for cid, c in courses.items():
        tot_v = sum(v for (_, v) in by_c.get(cid, []))
        if c["kind"] == "req":
            m.Add(tot_v == 1)
        else:
            n = int(cid[4:])
            if n in REQUESTED_ELECTIVES:
                m.Add(tot_v == 1)
                sel[cid] = 1
            else:
                s = m.NewBoolVar(f"sel_{n}")
                m.Add(tot_v == s)
                sel[cid] = s
    m.Add(sum(s for s in sel.values() if not isinstance(s, int)) == N_ELECTIVES - len(REQUESTED_ELECTIVES))

    if opt.get("force_pair") is not None:
        pair = set(opt["force_pair"])
        for eid in EXTRA_ELECTIVE_IDS:
            if eid in sel and not isinstance(sel[eid], int):
                m.Add(sel[eid] == (1 if eid in pair else 0))

    # Prerequisites, standing, coreqs, ESE 440 rule
    for (cid, t), xv in x.items():
        c = courses[cid]
        if cid == "ESE 300":
            m.Add(done("ESE 280", t) + w >= xv)
        elif c["prereq"] == []:
            m.Add(xv == 0)
        elif c["prereq"] != [[]]:
            if len(c["prereq"]) == 1:
                for p in c["prereq"][0]:
                    m.Add(done(p, t) >= xv)
            else:
                alts = []
                for alt in c["prereq"]:
                    b = m.NewBoolVar("")
                    m.Add(b <= xv)
                    for p in alt:
                        m.Add(done(p, t) >= 1).OnlyEnforceIf(b)
                    # Bind b tightly to avoid redundant duplicate enumerations
                    m.Add(b >= sum(done(p, t) for p in alt) - len(alt) + 1).OnlyEnforceIf(xv)
                    alts.append(b)
                m.Add(sum(alts) >= 1).OnlyEnforceIf(xv)
        if c["standing"]:
            earned = start_cr + sum(courses[p]["credits"] * vv for (p, s), vv in x.items() if s < t)
            m.Add(earned >= STANDING[c["standing"]] * xv)
        if cid == "ESE 440":
            m.Add(sum(done(e, t) for e in ALL_ELECTIVE_IDS if e in courses) >= 2 * xv)
        if cid == "ESE 122":
            m.Add(xv <= done("ESE 123", t) + here("ESE 123", t))

    # Waiver constraint: ESE 280 and ESE 440 in the same term
    for t in range(NT):
        if any((k[0] in ("ESE 280", "ESE 440")) and k[1] == t for k in x):
            m.Add(here("ESE 280", t) == here("ESE 440", t)).OnlyEnforceIf(w)

    # Term loads (ONLY Summer 2 .. Fall 5!)
    # Materialize tot_var[t] so all derived vars (peak, lo, exc) are EXACTLY determined by x
    # (prevents unbound auxiliary vars from generating duplicate callbacks under enumerate_all_solutions).
    tot = {}
    for t in range(NT):
        cap = FS_CAP if t in FS_INDICES else SUMMER_CAP
        tv = m.NewIntVar(0, cap, f"tot_{t}")
        m.Add(tv == sum(courses[c]["credits"] * v for (c, tt), v in x.items() if tt == t))
        tot[t] = tv

    hard = set(opt.get("hard_set", HARD_DEFAULT))
    for t in SUMMER_INDICES:
        if hard:
            m.Add(sum(v for (c, tt), v in x.items() if tt == t and c in hard) <= 1)

    for t in MIN12_INDICES:
        m.Add(tot[t] >= 12)

    if not opt.get("no_f5"):
        u5 = m.NewBoolVar("used_f5")
        for (c, t), v in x.items():
            if t == OPT_FS:
                m.Add(v <= u5)
        m.Add(tot[OPT_FS] >= 12 * u5)
        m.Add(tot[OPT_FS] <= FS_CAP * u5)
        if opt.get("force_f5") is True:
            m.Add(u5 == 1)
        elif opt.get("force_f5") is False:
            m.Add(u5 == 0)
    else:
        u5 = 0

    if opt.get("force_s4_free"):
        m.Add(tot[SUMMER4] == 0)
    if opt.get("force_s4_used"):
        m.Add(tot[SUMMER4] >= 1)
    if opt.get("force_tent118"):
        sum118 = [v for (c, tt), v in x.items() if c == "ESE 118" and tt in SUMMER_INDICES]
        m.Add(sum(sum118) >= 1)
    if opt.get("force_s3_free"):
        m.Add(tot[SUMMER3] == 0)
    if opt.get("force_s2_free"):
        m.Add(tot[SUMMER2] == 0)
    if opt.get("max_summer_cr") is not None:
        for t in SUMMER_INDICES:
            m.Add(tot[t] <= opt["max_summer_cr"])

    # Peak credits: EXACT max over scheduled Fall/Spring semesters (Fall 3 .. Fall 5)!
    # When u5 == 0, tot[OPT_FS] == 0 while all MIN12 terms are >= 12, so max over all is exact.
    used_fs_terms = list(MIN12_INDICES) + ([OPT_FS] if not opt.get("no_f5") else [])
    peak = m.NewIntVar(0, FS_CAP, "peak_fs_sched")
    m.AddMaxEquality(peak, [tot[t] for t in used_fs_terms])

    if opt.get("max_peak") is not None:
        m.Add(peak <= opt["max_peak"])
    if opt.get("min_peak") is not None:
        m.Add(peak >= opt["min_peak"])

    # Excess over 12: EXACT sum of max(0, tot[t] - 12) over scheduled Fall/Spring semesters!
    # When u5 == 0, tot[OPT_FS] == 0 -> max(0, -12) == 0, exact.
    exc = []
    for t in used_fs_terms:
        diff = m.NewIntVar(-12, FS_CAP - 12, f"diff_{t}")
        m.Add(diff == tot[t] - 12)
        e = m.NewIntVar(0, FS_CAP - 12, f"exc_{t}")
        m.AddMaxEquality(e, [0, diff])
        exc.append(e)
    excess_over_12 = sum(exc)
    if opt.get("max_excess12") is not None:
        m.Add(excess_over_12 <= opt["max_excess12"])
    if opt.get("min_excess12") is not None:
        m.Add(excess_over_12 >= opt["min_excess12"])

    # Spread: EXACT peak - min over used Fall/Spring semesters!
    lo_terms = [tot[t] for t in MIN12_INDICES]
    if not opt.get("no_f5"):
        lo_f5 = m.NewIntVar(0, 30, "lo_f5")
        m.Add(lo_f5 == tot[OPT_FS]).OnlyEnforceIf(u5)
        m.Add(lo_f5 == 30).OnlyEnforceIf(u5.Not())
        lo_terms.append(lo_f5)
    lo = m.NewIntVar(0, FS_CAP, "lo_fs_sched")
    m.AddMinEquality(lo, lo_terms)
    spread = peak - lo

    # Total degree credits >= 120 (fixed pre-credits + scheduled CompE credits)
    sched_cr = sum(courses[c]["credits"] * v for (c, t), v in x.items())
    m.Add(start_cr + sched_cr >= TOTAL_DEGREE_CREDITS)

    ctx = {
        "courses": courses, "start_cr": start_cr, "x": x, "sel": sel, "w": w, "u5": u5,
        "tot": tot, "peak": peak, "excess_over_12": excess_over_12, "spread": spread,
        "s2": tot[SUMMER2], "s3": tot[SUMMER3], "s4": tot[SUMMER4],
        "sum_total": tot[SUMMER2] + tot[SUMMER3] + tot[SUMMER4],
    }
    return m, ctx


def extract_solution(solver, ctx, opt, config_key, bucket_label=""):
    courses, x = ctx["courses"], ctx["x"]
    plan = {name: [] for name in SCHED_TERMS}
    for (c, t), v in x.items():
        if solver.Value(v):
            plan[SCHED_TERMS[t]].append(c)
    for k in plan:
        plan[k].sort()

    tot_by_t = [sum(courses[c]["credits"] for c in plan[SCHED_TERMS[t]]) for t in range(NT)]
    used_fs_loads = {SCHED_TERMS[t]: tot_by_t[t] for t in FS_INDICES if tot_by_t[t] > 0}
    fs_vals = list(used_fs_loads.values())
    peak_fs = max(fs_vals) if fs_vals else 0
    spread_fs = (max(fs_vals) - min(fs_vals)) if fs_vals else 0
    excess_12 = sum(max(0, v - 12) for v in fs_vals)
    sched_cr = sum(tot_by_t)
    total_cr = ctx["start_cr"] + sched_cr
    extra_el = sorted(c for t in range(NT) for c in plan[SCHED_TERMS[t]] if c in EXTRA_ELECTIVE_IDS)
    last_t = max(t for t in range(NT) if plan[SCHED_TERMS[t]])
    uses_tent_118 = any(c == "ESE 118" and SCHED_SEAS[t] == "Summer" for t in range(NT) for c in plan[SCHED_TERMS[t]])
    e124_term = "PRE (done)" if opt.get("ese124_done") else next(
        (SCHED_TERMS[t] for t in range(NT) for c in plan[SCHED_TERMS[t]] if c == "ESE 124"), None
    )

    return {
        "config": config_key,
        "bucket": bucket_label,
        "plan": plan,
        "ese124_done": bool(opt.get("ese124_done", False)),
        "ese124_term": e124_term,
        "waiver": bool(solver.Value(ctx["w"])),
        "tent_118_summer": uses_tent_118,
        "last_term": SCHED_TERMS[last_t],
        "used_f5": tot_by_t[OPT_FS] > 0,
        "s2_cr": tot_by_t[SUMMER2],
        "s3_cr": tot_by_t[SUMMER3],
        "s4_cr": tot_by_t[SUMMER4],
        "summer_cr": tot_by_t[SUMMER2] + tot_by_t[SUMMER3] + tot_by_t[SUMMER4],
        "fs_loads": used_fs_loads,
        "peak_fs": peak_fs,               # STRICTLY Summer 2 .. Fall 5 Fall/Spring semesters!
        "excess_over_12": excess_12,
        "spread_fs": spread_fs,
        "start_cr": ctx["start_cr"],
        "sched_cr": sched_cr,
        "total_cr": total_cr,
        "extra_electives": extra_el,
        "options": {
            k: (list(v) if isinstance(v, (set, tuple, frozenset)) else v)
            for k, v in opt.items()
            if k != "force_pair"
        },
        "credits": {c: courses[c]["credits"] for c in sorted(courses)},
    }


def plan_sig(res):
    t_idx = {n: i for i, n in enumerate(SCHED_TERMS)}
    return (
        res["ese124_done"],
        tuple(sorted((c, t_idx[tn]) for tn in SCHED_TERMS for c in res["plan"][tn])),
    )


def fast_sig(solver, x, ese124_done):
    return (ese124_done, tuple(sorted(k for k, v in x.items() if solver.Value(v))))


def solve_optimal(data, opt, mode="balanced", config_key="", time_limit=20):
    m, ctx = build_model(data, opt)
    if mode == "balanced":
        stages = [
            ("Summer 4 credits", ctx["s4"]),
            ("peak FS credits (F3..F5)", ctx["peak"]),
            ("excess credits over 12 (F3..F5)", ctx["excess_over_12"]),
            ("FS load spread", ctx["spread"]),
            ("total summer credits", ctx["sum_total"]),
            ("Summer 3 credits", ctx["s3"]),
            ("Fall 5 used", ctx["u5"]),
        ]
    elif mode == "no_summer":
        stages = [
            ("total summer credits", ctx["sum_total"]),
            ("peak FS credits (F3..F5)", ctx["peak"]),
            ("excess credits over 12 (F3..F5)", ctx["excess_over_12"]),
            ("Fall 5 used", ctx["u5"]),
        ]
    else:  # fastest
        stages = [
            ("Summer 4 credits", ctx["s4"]),
            ("Fall 5 used", ctx["u5"]),
            ("peak FS credits (F3..F5)", ctx["peak"]),
            ("excess credits over 12 (F3..F5)", ctx["excess_over_12"]),
            ("total summer credits", ctx["sum_total"]),
        ]
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_workers = 8
    stage_log = []
    for name, expr in stages:
        if isinstance(expr, int):
            stage_log.append((name, expr, True))
            continue
        m.Minimize(expr)
        status = solver.Solve(m)
        if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            return None
        val = round(solver.ObjectiveValue())
        stage_log.append((name, val, status == cp_model.OPTIMAL))
        m.Add(expr <= val)
    res = extract_solution(solver, ctx, opt, config_key, bucket_label=mode)
    res["stages"] = stage_log
    return res


def enumerate_bucket(data, opt, config_key, bucket_label, limit, seen_sigs, time_limit=12):
    results = []
    t_start = time.time()
    e124_done = bool(opt.get("ese124_done", False))
    pairs = [
        (EXTRA_ELECTIVE_IDS[i], EXTRA_ELECTIVE_IDS[j])
        for i in range(len(EXTRA_ELECTIVE_IDS))
        for j in range(i + 1, len(EXTRA_ELECTIVE_IDS))
    ]
    def make_cb(pctx, p_opt, cap, max_skip):
        px = pctx["x"]

        class CB(cp_model.CpSolverSolutionCallback):
            def __init__(self):
                super().__init__()
                self.added = 0
                self.skipped = 0

            def on_solution_callback(self):
                if self.added >= cap or (time.time() - t_start) > time_limit:
                    self.StopSearch()
                    return
                sig = fast_sig(self, px, e124_done)
                if sig in seen_sigs:
                    self.skipped += 1
                    if self.skipped >= max_skip:
                        self.StopSearch()
                    return
                seen_sigs.add(sig)
                results.append(extract_solution(self, pctx, p_opt, config_key, bucket_label))
                self.added += 1
                if self.added >= cap:
                    self.StopSearch()

        return CB()

    pair_limit = max(12, (limit + len(pairs) - 1) // len(pairs))
    # Single clean sweep per extra-elective pair (each pair is disjoint, so zero cross-pair duplication!).
    # Because all auxiliary variables are now bound by exact equalities, each callback is a unique placement
    # within the pair; only cross-bucket overlap hits seen_sigs, so use a generous skip ceiling.
    for pair in pairs:
        if len(results) >= limit or (time.time() - t_start) > time_limit:
            break
        p_opt = {**opt, "force_pair": pair}
        pm, pctx = build_model(data, p_opt)
        ps = cp_model.CpSolver()
        ps.parameters.max_time_in_seconds = 1.0
        ps.parameters.num_workers = 1
        ps.parameters.enumerate_all_solutions = True
        take = min(pair_limit, limit - len(results))
        cb = make_cb(pctx, p_opt, take, max_skip=50000)
        ps.Solve(pm, cb)

    # One quick pass with randomized search if a bucket only had a few feasible pairs
    if len(results) < limit and (time.time() - t_start) <= time_limit:
        rem = limit - len(results)
        pm, pctx = build_model(data, opt)
        ps = cp_model.CpSolver()
        ps.parameters.max_time_in_seconds = max(1.0, time_limit - (time.time() - t_start))
        ps.parameters.num_workers = 1
        ps.parameters.enumerate_all_solutions = True
        ps.parameters.random_seed = 42
        cb = make_cb(pctx, opt, rem, max_skip=50000)
        ps.Solve(pm, cb)

    return results


def format_plan_detail(res, out, idx=None):
    hdr = f"#{idx} " if idx is not None else ""
    fs_str = "/".join(f"{k.replace('Spring ', 'Sp').replace('Fall ', 'F')}:{v}" for k, v in res["fs_loads"].items())
    out.write(
        f"--- {hdr}[{res['config']}] ({res['bucket']}) | ESE124={'DONE' if res['ese124_done'] else res['ese124_term']} | "
        f"last={res['last_term']} | peak(F3-F5)={res['peak_fs']} cr | ex12={res['excess_over_12']} | "
        f"S2={res['s2_cr']} S3={res['s3_cr']} S4={res['s4_cr']} | "
        f"waiver={'Y' if res['waiver'] else 'N'} | 118sum={'Y' if res['tent_118_summer'] else 'N'} | "
        f"extra=[{', '.join(res['extra_electives'])}] | {fs_str} ---\n"
    )
    out.write("  [Fixed history prior to Summer 2 — NOT validated, excluded from peak]\n")
    cum = 0
    for tn, cr, cs in FIXED_HISTORY:
        cum += cr
        out.write(f"    {tn:8s} [fixed] {cr:2d} cr cum {cum:3d}: {', '.join(cs)}\n")
    if res["ese124_done"]:
        cum += 4
        out.write(f"    (ESE 124 marked complete: +4 cr -> {cum} cr before Summer 2)\n")
    out.write("  [Scheduled Summer 2 .. Fall 5 — CompE rules apply]\n")
    for t in range(NT):
        tn = SCHED_TERMS[t]
        cs = res["plan"][tn]
        if not cs:
            out.write(f"    {tn:8s} [CompE]  - (free)\n")
            continue
        tot_t = sum(res["credits"][c] for c in cs)
        cum += tot_t
        out.write(f"    {tn:8s} [CompE] {tot_t:2d} cr cum {cum:3d}: {', '.join(cs)}\n")
    out.write(f"  Totals: {res['total_cr']} cr ({res['start_cr']} pre + {res['sched_cr']} scheduled)\n\n")


def format_plan_compact(res, out, idx):
    fs_str = " ".join(f"{k.replace('Spring ', 'Sp').replace('Fall ', 'F')}={v}" for k, v in res["fs_loads"].items())
    out.write(
        f"#{idx:04d} [{res['config']}] {res['bucket']} | E124={'DONE' if res['ese124_done'] else 'sched'} | "
        f"last={res['last_term']} | pk={res['peak_fs']} ex12={res['excess_over_12']} sprd={res['spread_fs']} "
        f"S2={res['s2_cr']} S3={res['s3_cr']} S4={res['s4_cr']} "
        f"wvr={'Y' if res['waiver'] else 'N'} 118s={'Y' if res['tent_118_summer'] else 'N'} "
        f"tot={res['total_cr']} ex=[{','.join(c[4:] for c in res['extra_electives'])}] | {fs_str}\n"
    )
    parts = []
    for t in range(NT):
        tn = SCHED_TERMS[t]
        cs = res["plan"][tn]
        if not cs:
            continue
        short_t = tn.replace("Spring ", "Sp").replace("Summer ", "Su").replace("Fall ", "F")
        tot_t = sum(res["credits"][c] for c in cs)
        parts.append(f"{short_t}({tot_t}):" + ",".join(f"E{c[4:]}" for c in cs))
    out.write("  " + " | ".join(parts) + "\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--probe", action="store_true")
    ap.add_argument("--cap", type=int, default=5000)
    args = ap.parse_args()

    data = load_data()
    t0 = time.time()

    configs = [
        ("std",           "ESE 124 scheduled; summer ESE 118 offered; default hard set",          dict(ese124_done=False, no_tentative=False, hard_set=HARD_DEFAULT)),
        ("std-noT",       "ESE 124 scheduled; summer ESE 118 NOT offered",                        dict(ese124_done=False, no_tentative=True,  hard_set=HARD_DEFAULT)),
        ("std-hardW",     "ESE 124 scheduled; wide hard set (includes ESE 305 in summer)",        dict(ese124_done=False, no_tentative=False, hard_set=HARD_WIDE)),
        ("124done",       "ESE 124 COMPLETE; summer ESE 118 offered; default hard set",           dict(ese124_done=True,  no_tentative=False, hard_set=HARD_DEFAULT)),
        ("124done-noT",   "ESE 124 COMPLETE; summer ESE 118 NOT offered",                         dict(ese124_done=True,  no_tentative=True,  hard_set=HARD_DEFAULT)),
        ("124done-hardW", "ESE 124 COMPLETE; wide hard set (includes ESE 305 in summer)",         dict(ese124_done=True,  no_tentative=False, hard_set=HARD_WIDE)),
    ]

    print("PHASE 1: Optimal BALANCED / FASTEST / NO_SUMMER plans (peak strictly over Fall 3..Fall 5)...", flush=True)
    matrix_rows = []
    optimal_plans = []
    seen_sigs = set()

    for ckey, desc, opt in configs:
        for mode in ("balanced", "fastest", "no_summer"):
            res = solve_optimal(data, opt, mode=mode, config_key=ckey, time_limit=20)
            row = {"config": ckey, "mode": mode, "desc": desc, "feasible": res is not None}
            if res:
                sig = plan_sig(res)
                if sig not in seen_sigs:
                    seen_sigs.add(sig)
                    optimal_plans.append(res)
                row.update({
                    "ese124_done": res["ese124_done"],
                    "last_term": res["last_term"],
                    "peak_fs": res["peak_fs"],
                    "excess_over_12": res["excess_over_12"],
                    "spread_fs": res["spread_fs"],
                    "s2_cr": res["s2_cr"],
                    "s3_cr": res["s3_cr"],
                    "s4_cr": res["s4_cr"],
                    "total_cr": res["total_cr"],
                    "waiver": res["waiver"],
                    "tent_118": res["tent_118_summer"],
                    "fs_loads": res["fs_loads"],
                })
                print(
                    f"[{time.time()-t0:5.1f}s] {ckey:14s} {mode:9s} | last={res['last_term']:8s} "
                    f"pk={res['peak_fs']:2d} ex12={res['excess_over_12']:2d} spr={res['spread_fs']} "
                    f"S2={res['s2_cr']} S3={res['s3_cr']} S4={res['s4_cr']} "
                    f"wvr={'Y' if res['waiver'] else '-'} 118s={'Y' if res['tent_118_summer'] else '-'} "
                    f"FS={list(res['fs_loads'].values())}",
                    flush=True,
                )
            else:
                print(f"[{time.time()-t0:5.1f}s] {ckey:14s} {mode:9s} | INFEASIBLE", flush=True)
            matrix_rows.append(row)

    print("\nPROBES: peak<=12, no-waiver, all-summers-free...", flush=True)
    probes = [
        ("std_pk17_impossible",    dict(ese124_done=False, max_peak=17, hard_set=HARD_DEFAULT)),
        ("124done_pk17_imposs",    dict(ese124_done=True,  max_peak=17, hard_set=HARD_DEFAULT)),
        ("std_noWvr_F5",           dict(ese124_done=False, no_waiver=True, force_f5=True, hard_set=HARD_DEFAULT)),
        ("124done_noWvr_F5",       dict(ese124_done=True,  no_waiver=True, force_f5=True, hard_set=HARD_DEFAULT)),
        ("std_noSum_F5",           dict(ese124_done=False, force_s2_free=True, force_s3_free=True, force_s4_free=True, force_f5=True, hard_set=HARD_DEFAULT)),
        ("124done_noSum_F5",       dict(ese124_done=True,  force_s2_free=True, force_s3_free=True, force_s4_free=True, force_f5=True, hard_set=HARD_DEFAULT)),
        ("std_noT_S3S4free",       dict(ese124_done=False, no_tentative=True, force_s3_free=True, force_s4_free=True, hard_set=HARD_DEFAULT)),
        ("124done_noT_S3S4free",   dict(ese124_done=True,  no_tentative=True, force_s3_free=True, force_s4_free=True, hard_set=HARD_DEFAULT)),
        ("std_Sp4_impossible",     dict(ese124_done=False, force_f5=False, hard_set=HARD_DEFAULT)),
        ("124done_Sp4_imposs",     dict(ese124_done=True,  force_f5=False, hard_set=HARD_DEFAULT)),
    ]
    probe_rows = []
    for pname, popt in probes:
        res = solve_optimal(data, popt, mode="balanced", config_key=pname, time_limit=15)
        if res:
            sig = plan_sig(res)
            if sig not in seen_sigs:
                seen_sigs.add(sig)
                optimal_plans.append(res)
            print(
                f"[{time.time()-t0:5.1f}s] PROBE {pname:22s} OK | last={res['last_term']:8s} "
                f"pk={res['peak_fs']:2d} S2={res['s2_cr']} S3={res['s3_cr']} S4={res['s4_cr']} "
                f"wvr={'Y' if res['waiver'] else '-'} 118s={'Y' if res['tent_118_summer'] else '-'} "
                f"FS={list(res['fs_loads'].values())}",
                flush=True,
            )
            probe_rows.append((pname, True, res["last_term"], res["peak_fs"], res["s2_cr"], res["s3_cr"], res["s4_cr"], res["waiver"]))
        else:
            print(f"[{time.time()-t0:5.1f}s] PROBE {pname:22s} NO", flush=True)
            probe_rows.append((pname, False, "-", "-", "-", "-", "-", "-"))

    if args.probe:
        return

    print(f"\nPHASE 2: Enumerating up to {args.cap} unique diverse AMS schedules (both ESE 124 scheduled & completed)...", flush=True)
    all_plans = list(optimal_plans)
    remaining = lambda: max(0, args.cap - len(all_plans))

    # Ordered MORE-RESTRICTIVE buckets FIRST so looser supersets never starve restrictive configs
    # while keeping seen_sigs deduplicating globally (zero duplicate schedules in output).
    # Covers: ESE 124 scheduled AND completed, noT and T (tentative Summer ESE 118),
    # NO-SUMMERS, S3+S4 free, S4 free, S4 used (ex<=10 and ex>=11), peak=18 and true peak=19.
    # NOTE: In AMS, all math/physics courses are finished before Summer 2, so HARD_WIDE adds only
    # ESE 305 (a single course, so sum <= 1 in any summer is trivially satisfied — equivalent to HARD_DEFAULT).
    buckets = [
        # --- ESE 124 NOT completed (restrictive -> general) ---
        ("std-noT", "pk18-S3S4free",      dict(ese124_done=False, no_tentative=True,  max_peak=18, force_s3_free=True, force_s4_free=True, hard_set=HARD_DEFAULT), 280),
        ("std-noT", "pk18-ex10-S4free",   dict(ese124_done=False, no_tentative=True,  max_peak=18, max_excess12=10, force_s4_free=True, hard_set=HARD_DEFAULT), 280),
        ("std-noT", "pk18-S4used",        dict(ese124_done=False, no_tentative=True,  max_peak=18, force_s4_used=True, hard_set=HARD_DEFAULT), 240),
        ("std-noT", "pk19-S4free",        dict(ese124_done=False, no_tentative=True,  min_peak=19, max_peak=19, force_s4_free=True, hard_set=HARD_DEFAULT), 180),
        ("std",     "pk18-118s-S4free",   dict(ese124_done=False, force_tent118=True, max_peak=18, force_s4_free=True, hard_set=HARD_DEFAULT), 420),
        ("std",     "pk18-118s-S4used-10",dict(ese124_done=False, force_tent118=True, max_peak=18, max_excess12=10, force_s4_used=True, hard_set=HARD_DEFAULT), 260),
        ("std",     "pk18-118s-S4used-11+",dict(ese124_done=False, force_tent118=True, max_peak=18, min_excess12=11, force_s4_used=True, hard_set=HARD_DEFAULT), 260),
        ("std",     "pk18-ex12-S4free",   dict(ese124_done=False, max_peak=18, max_excess12=12, force_s4_free=True, hard_set=HARD_DEFAULT), 260),
        ("std",     "pk19-S4free",        dict(ese124_done=False, min_peak=19, max_peak=19, force_s4_free=True, hard_set=HARD_DEFAULT), 200),
        ("std",     "pk19-S4used",        dict(ese124_done=False, min_peak=19, max_peak=19, force_s4_used=True, hard_set=HARD_DEFAULT), 180),

        # --- ESE 124 COMPLETED (restrictive -> general) ---
        ("124done-noT", "pk18-NO-SUMMERS",  dict(ese124_done=True, no_tentative=True,  max_peak=18, force_s2_free=True, force_s3_free=True, force_s4_free=True, hard_set=HARD_DEFAULT), 200),
        ("124done-noT", "pk18-S3S4free",    dict(ese124_done=True, no_tentative=True,  max_peak=18, force_s3_free=True, force_s4_free=True, hard_set=HARD_DEFAULT), 280),
        ("124done-noT", "pk18-ex9-S4free",  dict(ese124_done=True, no_tentative=True,  max_peak=18, max_excess12=9, force_s4_free=True, hard_set=HARD_DEFAULT), 300),
        ("124done-noT", "pk18-S4used",      dict(ese124_done=True, no_tentative=True,  max_peak=18, force_s4_used=True, hard_set=HARD_DEFAULT), 240),
        ("124done-noT", "pk19-S4free",      dict(ese124_done=True, no_tentative=True,  min_peak=19, max_peak=19, force_s4_free=True, hard_set=HARD_DEFAULT), 180),
        ("124done",     "pk18-118s-ex8-S4f",dict(ese124_done=True, force_tent118=True, max_peak=18, max_excess12=8, force_s4_free=True, hard_set=HARD_DEFAULT), 320),
        ("124done",     "pk18-118s-ex10",   dict(ese124_done=True, force_tent118=True, max_peak=18, max_excess12=10, force_s4_free=True, hard_set=HARD_DEFAULT), 300),
        ("124done",     "pk18-118s-S4used", dict(ese124_done=True, force_tent118=True, max_peak=18, force_s4_used=True, hard_set=HARD_DEFAULT), 280),
        ("124done",     "pk19-S4free",      dict(ese124_done=True, min_peak=19, max_peak=19, force_s4_free=True, hard_set=HARD_DEFAULT), 180),
        ("124done",     "pk19-S4used",      dict(ese124_done=True, min_peak=19, max_peak=19, force_s4_used=True, hard_set=HARD_DEFAULT), 160),
    ]

    bucket_counts = []
    for ckey, blabel, bopt, quota in buckets:
        rem = remaining()
        if rem <= 0:
            break
        take = min(quota, rem)
        found = enumerate_bucket(data, bopt, ckey, blabel, take, seen_sigs, time_limit=14)
        all_plans.extend(found)
        bucket_counts.append((ckey, blabel, len(found), quota))
        print(f"[{time.time()-t0:5.1f}s] BUCKET {ckey:14s} {blabel:20s} -> +{len(found):3d} (total={len(all_plans):4d})", flush=True)

    # Sort best-first: Summer 4 free, lowest peak(F3..F5), lowest excess>12, lowest spread, lightest summers, ESE124 sched vs done
    all_plans.sort(key=lambda r: (
        r["s4_cr"] > 0,
        r["s4_cr"],
        r["peak_fs"],
        r["excess_over_12"],
        r["spread_fs"],
        r["summer_cr"],
        int(r["tent_118_summer"]),
        r["config"],
        int(r["ese124_done"]),
    ))

    txt_path = SCRIPT_DIR / "ams_all_schedules.txt"
    json_path = SCRIPT_DIR / "results" / "ams_schedules.json"
    matrix_path = SCRIPT_DIR / "results" / "ams_matrix.json"
    json_path.parent.mkdir(exist_ok=True)

    with open(txt_path, "w") as f:
        f.write("AMS CompE SCHEDULE PLANNER (FIXED FALL 1 - SPRING 2 | SCHEDULED SUMMER 2 - FALL 5)\n")
        f.write("=" * 108 + "\n")
        f.write(f"Total unique valid schedules: {len(all_plans)} (capped at ~{args.cap})\n")
        f.write("FIXED PRE-SUMMER-2 HISTORY (NOT validated, EXCLUDED from peak credits):\n")
        for tn, cr, cs in FIXED_HISTORY:
            f.write(f"  {tn:8s} ({cr:2d} cr): {', '.join(cs)}\n")
        f.write(f"  Total pre-Summer-2 credits: {PRE_CREDITS} cr (61 cr if Suffolk MAT 211 = 4 cr); +4 cr when ESE 124 marked complete.\n\n")
        f.write("SCHEDULING RULES (Summer 2 .. Fall 5):\n")
        f.write("  * CompE requirements apply starting Summer 2 (no Spring 2 credit waiver needed).\n")
        f.write("  * Every Fall/Spring term after Spring 2 (Fall 3, Spring 3, Fall 4, Spring 4, and Fall 5 if used) >= 12 cr.\n")
        f.write("  * Summers optional (<= 9 cr, <= 1 hard course per summer).\n")
        f.write("  * PEAK credits measures STRICTLY the scheduled Fall/Spring semesters (Fall 3 .. Fall 5).\n")
        f.write("  * Both ESE 124 scheduled AND ESE 124 marked completed are included.\n")
        f.write("  * ESE 300 waiver applies when ESE 280 and ESE 440 are taken together after ESE 300.\n\n")

        f.write("SECTION 1: CONFIGURATION MATRIX\n")
        f.write("-" * 108 + "\n")
        f.write(f"{'config':15s}{'mode':10s}{'ok':4s}{'last':9s}{'pk':3s}{'ex12':5s}{'spr':4s}{'S2':3s}{'S3':3s}{'S4':3s}{'wvr':4s}{'118s':5s}{'FS loads (F3..F5)'}\n")
        for r in matrix_rows:
            if not r["feasible"]:
                f.write(f"{r['config']:15s}{r['mode']:10s}NO\n")
                continue
            fsl = "/".join(str(v) for v in r["fs_loads"].values())
            f.write(
                f"{r['config']:15s}{r['mode']:10s}{'yes':4s}{r['last_term']:9s}{r['peak_fs']:<3d}"
                f"{r['excess_over_12']:<5d}{r['spread_fs']:<4d}{r['s2_cr']:<3d}{r['s3_cr']:<3d}{r['s4_cr']:<3d}"
                f"{'Y' if r['waiver'] else '-':4s}{'Y' if r['tent_118'] else '-':5s}{fsl}\n"
            )

        f.write("\nSECTION 2: SPECIAL FEASIBILITY PROBES\n")
        f.write("-" * 108 + "\n")
        for pname, ok, last, pk, s2, s3, s4, wvr in probe_rows:
            f.write(f"  {pname:22s}: {'OK  ' if ok else 'NO  '} last={str(last):8s} pk={str(pk):2s} S2={str(s2):2s} S3={str(s3):2s} S4={str(s4):2s} wvr={wvr}\n")

        f.write("\nSECTION 3: ENUMERATION BUCKET COUNTS\n")
        f.write("-" * 108 + "\n")
        for ckey, blabel, got, quota in bucket_counts:
            f.write(f"  {ckey:15s} {blabel:20s}: {got:4d} / {quota:4d}\n")

        f.write("\n\nSECTION 4: DETAILED OPTIMAL & PROBE PLANS\n")
        f.write("=" * 108 + "\n\n")
        for i, res in enumerate(optimal_plans, 1):
            format_plan_detail(res, f, idx=i)

        f.write("\n\nSECTION 5: ALL SAMPLED UNIQUE VALID SCHEDULES (SORTED BEST-FIRST, COMPACT)\n")
        f.write("=" * 108 + "\n")
        for i, res in enumerate(all_plans, 1):
            format_plan_compact(res, f, i)

    # Compact JSON (store credits map once)
    credits_map = {}
    slim_plans = []
    for r in all_plans:
        credits_map.update(r["credits"])
        slim_plans.append({k: v for k, v in r.items() if k != "credits"})

    payload = {
        "format": "ams-v1",
        "fixed_history": FIXED_HISTORY,
        "pre_credits": PRE_CREDITS,
        "sched_terms": SCHED_TERMS,
        "credits": credits_map,
        "schedules": slim_plans,
    }
    json_path.write_text(json.dumps(payload, separators=(",", ":")))
    matrix_path.write_text(json.dumps({"matrix": matrix_rows, "probes": probe_rows, "buckets": bucket_counts}, indent=2))
    print(f"\nDONE in {time.time()-t0:.1f}s! Wrote {len(all_plans)} unique AMS plans to {txt_path} ({txt_path.stat().st_size/(1024*1024):.2f} MB)", flush=True)
    print(f"JSON saved to {json_path} ({json_path.stat().st_size/(1024*1024):.2f} MB)", flush=True)


if __name__ == "__main__":
    main()
