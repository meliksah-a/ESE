#!/usr/bin/env python3
"""
Transfer planner v4: SCCC -> SBU TSM -> SBU CompE.

Key updates from v3 (transfer_planner.py):
  1. Gen eds (HUM, GLO, USA, ARTS, SBS) are OPTIONAL (tot <= 1, waste = False).
     They may be used whenever helpful to hit 12-credit SCCC term minimums,
     standing thresholds, or total degree credits, but are never required.
  2. Extending to Fall 5 is allowed AND encouraged when it brings Fall/Spring
     loads closer to 12 credits instead of 15+.
  3. All available configurations (no cross-enrollment, cross-enrollment with/without
     visiting caps, tentative summer ESE 118 on/off, Fall 5 vs Spring 4, ESE 124 early
     overrides, 3-semester physics, narrow/wide hard sets) are analyzed.
  4. Capped enumeration (~5,000 unique valid schedules total) dumps diverse,
     sorted schedules into a single readable text file (+ JSON for independent verification).
"""
import argparse
import json
import sys
import time
from pathlib import Path

from ortools.sat.python import cp_model

SCRIPT_DIR = Path(__file__).resolve().parent
PROJECT_V3_DIR = SCRIPT_DIR / "transfer_project_v3"
if str(PROJECT_V3_DIR) not in sys.path:
    sys.path.insert(0, str(PROJECT_V3_DIR))

import schedule_builder as sb
import transfer_planner as tp

# Re-export core constants for convenience
TERMS = tp.TERMS
SEAS = tp.SEAS
PHASE = tp.PHASE
NT = tp.NT
WINTER = tp.WINTER
SUMMER = tp.SUMMER
FS = tp.FS
MIN12 = tp.MIN12
OPT_FS = tp.OPT_FS
SPRING2 = tp.SPRING2
SUMMER3 = tp.SUMMER3
SUMMER4 = tp.SUMMER4
BASE_CREDITS = tp.BASE_CREDITS
FS_CAP, SUMMER_CAP, WINTER_CAP = tp.FS_CAP, tp.SUMMER_CAP, tp.WINTER_CAP
TOTAL_DEGREE_CREDITS = tp.TOTAL_DEGREE_CREDITS
MAX_TRANSFER = tp.MAX_TRANSFER
SBU_RESIDENCY = tp.SBU_RESIDENCY
ADMISSION_CREDITS = tp.ADMISSION_CREDITS
STANDING = tp.STANDING
ESE_TSM_ELECTIVE_CREDITS = tp.ESE_TSM_ELECTIVE_CREDITS
HARD_CORE = tp.HARD_CORE
HARD_DEFAULT = tp.HARD_DEFAULT
HARD_WIDE = tp.HARD_WIDE
REQ_ESE = tp.REQ_ESE
REQUESTED_ELECTIVES = tp.REQUESTED_ELECTIVES
EXTRA_ELECTIVE_POOL = tp.EXTRA_ELECTIVE_POOL
N_ELECTIVES = tp.N_ELECTIVES
ELECTIVE_CREDITS = tp.ELECTIVE_CREDITS
USER_PREREQ = tp.USER_PREREQ
ASSUMED_DONE = tp.ASSUMED_DONE
GE = tp.GE
GE_NAME = tp.GE_NAME
GE_IDS = [f"GE-{g}" for g in GE]
ELECTIVE_IDS = [f"ESE {n}" for n in REQUESTED_ELECTIVES + EXTRA_ELECTIVE_POOL]
EXTRA_ELECTIVE_IDS = [f"ESE {n}" for n in EXTRA_ELECTIVE_POOL]


def build_courses_v4(data, opt):
    """Same course placements as v3, with optional gen-eds (optional_ge=True)."""
    C = tp.build_courses(data, opt)
    if opt.get("optional_ge", True):
        for gid in GE_IDS:
            if gid in C:
                C[gid].kind = "opt"
                C[gid].waste = False  # legitimate gen ed, not filler waste
    if opt.get("cse101_done"):
        C.pop("CSE 101", None)
    return C


def build_model_v4(data, opt):
    """Build the CP-SAT model and return (model, ctx)."""
    C = build_courses_v4(data, opt)
    m = cp_model.CpModel()
    x = {}
    for c in C.values():
        for (t, l) in c.pl:
            if opt.get("no_f5") and t == OPT_FS:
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
    if opt.get("no_waiver"):
        m.Add(w == 0)

    seqB = m.NewBoolVar("physics_sequence_B")
    if not opt.get("phy_b"):
        m.Add(seqB == 0)

    sel = {}
    for c in C.values():
        tot_v = sum(v for (_, _, v) in by_c.get(c.id, []))
        if c.kind == "physA":
            m.Add(tot_v == 1 - seqB)
        elif c.kind == "physB":
            m.Add(tot_v == seqB)
        elif c.kind == "req":
            m.Add(tot_v == 1)
        elif c.kind == "opt":
            m.Add(tot_v <= 1)
        else:
            n = int(c.id[4:])
            if n in REQUESTED_ELECTIVES:
                m.Add(tot_v == 1)
                sel[c.id] = 1
            else:
                s = m.NewBoolVar(f"sel_{n}")
                m.Add(tot_v == s)
                sel[c.id] = s
    m.Add(sum(s for s in sel.values() if not isinstance(s, int)) == N_ELECTIVES - len(REQUESTED_ELECTIVES))

    m.Add(here("MAT 131", 2) == 1)
    m.Add(here("MAT 132", 3) == 1)

    if opt.get("no_calc2_sbu"):
        if ("MAT 132", 3, "B") in x:
            m.Add(x["MAT 132", 3, "B"] == 0)

    # Prerequisites, standing, coreqs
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
            m.Add(sum(done(e, t) for e in ELECTIVE_IDS if e in C) >= 2 * xv)
        if cid == "ESE 122":
            m.Add(xv <= done("ESE 123", t) + here("ESE 123", t))

    if opt.get("phy_b"):
        for t in range(NT):
            m.Add(here("PHY 133", t) == here("PHY 125", t))
            m.Add(here("PHY 134", t) == here("PHY 126", t))

    for t in range(NT):
        a, b = here("ESE 280", t), here("ESE 440", t)
        if any(k[0] in ("ESE 280", "ESE 440") and k[1] == t for k in x):
            m.Add(a == b).OnlyEnforceIf(w)

    # Term loads
    tot = {}
    for t in range(NT):
        tot[t] = sum(C[c].pl[(tt, l)][0] * v for (c, tt, l), v in x.items() if tt == t)

    ec = {t: m.NewIntVar(0, 40, f"ec{t}") for t in (6, 7)}
    for t in (6, 7):
        wsum = sum(C[c].ese_w.get(t, 0) * v for (c, tt, l), v in x.items() if tt == t and C[c].ese_w.get(t, 0))
        m.Add(ec[t] <= wsum)
    m.Add(ec[6] + ec[7] <= opt.get("ese_tsm", ESE_TSM_ELECTIVE_CREDITS))

    cnt = {}
    for t in range(NT):
        cnt[t] = sum(
            C[c].pl[(tt, l)][1] * v
            for (c, tt, l), v in x.items()
            if tt == t and not (t in (6, 7) and C[c].ese_w)
        )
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
            continue
        m.Add(cnt[t] >= 12)

    if not opt.get("no_f5"):
        u5 = m.NewBoolVar("used_f5")
        for (c, t, l), v in x.items():
            if t == OPT_FS:
                m.Add(v <= u5)
        m.Add(cnt[OPT_FS] >= 12 * u5)
        m.Add(tot[OPT_FS] <= FS_CAP * u5)
        if opt.get("force_f5") is True:
            m.Add(u5 == 1)
        elif opt.get("force_f5") is False:
            m.Add(u5 == 0)
    else:
        u5 = 0

    if opt.get("force_s4_free"):
        m.Add(tot[SUMMER4] == 0)

    if opt.get("force_s3_free"):
        m.Add(tot[SUMMER3] == 0)

    if opt.get("zero_waste"):
        for (c, t, l), v in x.items():
            if C[c].waste:
                m.Add(v == 0)

    if opt.get("no_ge_outside_sccc_main"):
        # For cleaner enumeration, forbid placing optional gen-eds in terms where they give 0 counting credits
        # (unless needed for standing, which we check separately).
        for (c, t, l), v in x.items():
            if c in GE_IDS and not (l == "S" and t in (2, 3, 4)):
                m.Add(v == 0)

    if opt.get("no_extra_ge"):
        for (c, t, l), v in x.items():
            if c in GE_IDS:
                m.Add(v == 0)

    if opt.get("min_ge"):
        m.Add(sum(v for (c, t, l), v in x.items() if c in GE_IDS) >= opt["min_ge"])

    if opt.get("max_fs_load") is not None:
        cap_fs = opt["max_fs_load"]
        for t in (2, 4, 8, 10, 12, 14, 16):
            if t in tot and not (opt.get("no_f5") and t == 16):
                m.Add(tot[t] <= cap_fs)
        if opt.get("cap_includes_spring2"):
            m.Add(tot[SPRING2] <= cap_fs)

    if opt.get("force_pair") is not None:
        pair = set(opt["force_pair"])
        for eid in EXTRA_ELECTIVE_IDS:
            if eid in sel and not isinstance(sel[eid], int):
                m.Add(sel[eid] == (1 if eid in pair else 0))

    # Degree-level rules
    allc = lambda cond: sum(C[c].pl[(t, l)][0] * v for (c, t, l), v in x.items() if cond(t, l))
    m.Add(BASE_CREDITS + allc(lambda t, l: True) >= TOTAL_DEGREE_CREDITS)
    m.Add(BASE_CREDITS + allc(lambda t, l: l == "S") <= MAX_TRANSFER)
    m.Add(allc(lambda t, l: l == "B") >= SBU_RESIDENCY)
    m.Add(sum(C[c].pl[(t, l)][0] * v for (c, t, l), v in x.items() if C[c].qual and l == "B" and t <= SPRING2) >= ADMISSION_CREDITS)

    if opt.get("visit_caps"):
        m.Add(sum(C[c].pl[(tt, l)][0] * v for (c, tt, l), v in x.items() if l == "B" and tt < 6) <= 24)
        for tfs in (2, 4):
            m.Add(sum(C[c].pl[(tt, l)][0] * v for (c, tt, l), v in x.items() if l == "B" and tt == tfs) <= 9)

    # Helpful metric vars
    calc2 = x["MAT 132", 3, "B"] if ("MAT 132", 3, "B") in x else 0
    waste = sum(C[c].pl[(t, l)][0] * v for (c, t, l), v in x.items() if C[c].waste)
    ge_used = sum(v for (c, t, l), v in x.items() if c in GE_IDS)
    ge_win = sum(v for (c, t, l), v in x.items() if c in GE_IDS and t in WINTER)
    peak = m.NewIntVar(0, 30, "peak")
    for t in FS:
        if t in (2, 4) or (t >= 6 and not (opt.get("no_f5") and t == 16)):
            m.Add(peak >= tot[t])
    # Total credits ABOVE 12 across regular Fall/Spring semesters (Spring 1, Fall 2, Spring 2, Fall 3..Fall 5)
    exc = []
    for t in (2, 4, 6, 8, 10, 12, 14, 16):
        if opt.get("no_f5") and t == 16:
            continue
        e = m.NewIntVar(0, 15, f"exc_{t}")
        m.Add(e >= tot[t] - 12)
        exc.append(e)
    excess_over_12 = sum(exc)
    if opt.get("max_excess12") is not None:
        m.Add(excess_over_12 <= opt["max_excess12"])

    over_math = []
    for t in range(1, NT):
        mc = sum(v for (c, tt, l), v in x.items() if tt == t and c in ("MAT 200", "MAT 203", "MAT 211", "MAT 303"))
        o = m.NewIntVar(0, 4, "")
        m.Add(o >= mc - 2)
        over_math.append(o)

    tentative = sum(v for (c, t, l), v in x.items() if c == "ESE 118" and t in SUMMER)
    s4 = tot[SUMMER4]
    s3 = tot[SUMMER3]
    win_cr = sum(tot[t] for t in WINTER)
    summer_total = sum(tot[t] for t in SUMMER)

    # CompE spread (across used CompE FS terms, ignoring empty Fall 5)
    hi_ce, lo_ce = m.NewIntVar(0, 30, "hi_ce"), m.NewIntVar(0, 30, "lo_ce")
    for t in (8, 10, 12, 14):
        m.Add(hi_ce >= tot[t])
        m.Add(lo_ce <= tot[t])
    if not opt.get("no_f5"):
        m.Add(hi_ce >= tot[16]).OnlyEnforceIf(u5)
        m.Add(lo_ce <= tot[16]).OnlyEnforceIf(u5)

    ctx = {
        "C": C, "x": x, "sel": sel, "w": w, "seqB": seqB, "u5": u5, "tot": tot, "cnt": cnt,
        "calc2": calc2, "waste": waste, "ge_used": ge_used, "ge_win": ge_win,
        "peak": peak, "excess_over_12": excess_over_12, "math_overload": sum(over_math),
        "tentative": tentative, "s4": s4, "s3": s3, "win_cr": win_cr,
        "summer_total": summer_total, "spread_ce": hi_ce - lo_ce,
    }
    return m, ctx


def extract_solution(solver, ctx, opt, config_key, bucket_label=""):
    C, x = ctx["C"], ctx["x"]
    plan = {name: [] for name in TERMS}
    for (c, t, l), v in x.items():
        if solver.Value(v):
            plan[TERMS[t]].append([c, l])
    for k in plan:
        plan[k].sort()

    # Compute summary metrics directly from extracted plan
    fs_terms = [2, 4, 6, 8, 10, 12, 14, 16]
    tot_by_t = [0] * NT
    cnt_by_t = [0] * NT
    for t in range(NT):
        cs = plan[TERMS[t]]
        tot_by_t[t] = sum(C[c].pl[(t, l)][0] for c, l in cs)
        if t in (6, 7):
            plain = sum(C[c].pl[(t, l)][1] for c, l in cs if not C[c].ese_w)
            ese = min(opt.get("ese_tsm", ESE_TSM_ELECTIVE_CREDITS), sum(C[c].ese_w.get(t, 0) for c, l in cs if C[c].ese_w))
            cnt_by_t[t] = plain + ese
        else:
            cnt_by_t[t] = sum(C[c].pl[(t, l)][1] for c, l in cs)

    used_fs = [tot_by_t[t] for t in fs_terms if tot_by_t[t] > 0]
    used_compe_fs = [tot_by_t[t] for t in (8, 10, 12, 14, 16) if tot_by_t[t] > 0]
    ge_list = sorted(c for t in range(NT) for c, l in plan[TERMS[t]] if c in GE_IDS)
    waste_cr = sum(C[c].pl[(t, l)][0] for t in range(NT) for c, l in plan[TERMS[t]] if C[c].waste)
    extra_el = sorted(c for t in range(NT) for c, l in plan[TERMS[t]] if c in EXTRA_ELECTIVE_IDS)
    pre_ese = sorted({c for t in range(6) for c, l in plan[TERMS[t]] if c.startswith("ESE") and l == "B"})
    qual = sum(C[c].pl[(t, l)][0] for t in range(SPRING2 + 1) for c, l in plan[TERMS[t]] if C[c].qual and l == "B")
    total_cr = BASE_CREDITS + sum(tot_by_t)
    transfer_cr = BASE_CREDITS + sum(C[c].pl[(t, l)][0] for t in range(NT) for c, l in plan[TERMS[t]] if l == "S")
    sbu_cr = total_cr - transfer_cr
    last_t = max(t for t in range(NT) if plan[TERMS[t]])
    e124 = next((f"{TERMS[t]}@{l}" for t in range(NT) for c, l in plan[TERMS[t]] if c == "ESE 124"), None)
    calc2_sbu = any(c == "MAT 132" and l == "B" for c, l in plan["Summer 1"])
    uses_tent_118 = any(c == "ESE 118" and SEAS[t] == "Summer" for t in range(NT) for c, l in plan[TERMS[t]])
    peak_fs = max(used_fs) if used_fs else 0
    excess12 = sum(max(0, v - 12) for v in used_fs)
    spread_ce = (max(used_compe_fs) - min(used_compe_fs)) if used_compe_fs else 0

    return {
        "config": config_key,
        "bucket": bucket_label,
        "plan": plan,
        "waiver": bool(solver.Value(ctx["w"])),
        "phys_b": bool(solver.Value(ctx["seqB"])),
        "last_term": TERMS[last_t],
        "used_f5": tot_by_t[16] > 0,
        "s3_cr": tot_by_t[SUMMER3],
        "s4_cr": tot_by_t[SUMMER4],
        "sp2_cr": tot_by_t[SPRING2],
        "winter_cr": sum(tot_by_t[t] for t in WINTER),
        "summer_cr": sum(tot_by_t[t] for t in SUMMER),
        "fs_loads": {TERMS[t]: tot_by_t[t] for t in fs_terms if tot_by_t[t] > 0},
        "peak_fs": peak_fs,
        "excess_over_12": excess12,
        "spread_ce": spread_ce,
        "total_cr": total_cr,
        "transfer_cr": transfer_cr,
        "sbu_cr": sbu_cr,
        "sbu_qual": qual,
        "waste_cr": waste_cr,
        "ge_used": len(ge_list),
        "ge_list": ge_list,
        "extra_electives": extra_el,
        "pre_ese": pre_ese,
        "ese124": e124,
        "calc2_sbu": calc2_sbu,
        "tent_118_summer": uses_tent_118,
        "options": {
            k: (list(v) if isinstance(v, (set, tuple, frozenset)) else v)
            for k, v in opt.items()
        },
        "courses": {
            c.id: {
                "label": c.label,
                "waste": c.waste,
                "qual": c.qual,
                "pl": {f"{t}|{l}": list(v) for (t, l), v in c.pl.items()},
                "ese_w": {str(t): v for t, v in c.ese_w.items()},
            }
            for c in C.values()
        },
    }


def plan_signature(res):
    """Canonical hashable key representing a unique schedule as sorted (course, term_idx, loc) tuples."""
    t_idx = {name: i for i, name in enumerate(TERMS)}
    return tuple(sorted(
        (c, t_idx[t_name], l)
        for t_name in TERMS
        for c, l in res["plan"][t_name]
    ))


def solve_optimal(data, opt, mode="balanced", config_key="", time_limit=30):
    """Lexicographic optimize for a single configuration.
    mode='balanced' : prefers Fall/Spring closer to 12 cr (allows Fall 5!), Summer 4 free, 0 waste, fewer gen-eds
    mode='fastest'  : prefers finishing in Spring 4 (no Fall 5) before peak load
    """
    m, ctx = build_model_v4(data, opt)
    if mode == "balanced":
        stages = [
            ("Calc 2 at SBU", ctx["calc2"]),
            ("Summer 4 credits", ctx["s4"]),
            ("wasted credits", ctx["waste"]),
            ("peak FS load", ctx["peak"]),
            ("excess credits above 12 (FS)", ctx["excess_over_12"]),
            ("CompE load spread", ctx["spread_ce"]),
            ("math overload", ctx["math_overload"]),
            ("optional gen-eds used", ctx["ge_used"]),
            ("winter credits", ctx["win_cr"]),
            ("Summer 3 credits", ctx["s3"]),
            ("Fall 5 used", ctx["u5"]),
        ]
    else:  # fastest
        stages = [
            ("Calc 2 at SBU", ctx["calc2"]),
            ("Summer 4 credits", ctx["s4"]),
            ("Fall 5 used", ctx["u5"]),
            ("wasted credits", ctx["waste"]),
            ("peak FS load", ctx["peak"]),
            ("excess credits above 12 (FS)", ctx["excess_over_12"]),
            ("CompE load spread", ctx["spread_ce"]),
            ("math overload", ctx["math_overload"]),
            ("optional gen-eds used", ctx["ge_used"]),
            ("Summer 3 credits", ctx["s3"]),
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


def fast_sig(solver, x):
    """Fast canonical hashable signature from active solver decision variables."""
    return tuple(sorted(k for k, v in x.items() if solver.Value(v)))


def enumerate_bucket(data, opt, config_key, bucket_label, limit, seen_sigs,
                     diversify_electives=True, per_pair_cap=None, time_limit=12):
    """Enumerate up to `limit` unique solutions matching `opt` using CP-SAT callback."""
    results = []
    t_start = time.time()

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
                sig = fast_sig(self, px)
                if sig in seen_sigs:
                    self.skipped += 1
                    if self.skipped >= max_skip:
                        self.StopSearch()
                    return
                seen_sigs.add(sig)
                rec = extract_solution(self, pctx, p_opt, config_key, bucket_label)
                results.append(rec)
                self.added += 1
                if self.added >= cap:
                    self.StopSearch()

        return CB()

    if diversify_electives and limit >= 10:
        pairs = [
            (EXTRA_ELECTIVE_IDS[i], EXTRA_ELECTIVE_IDS[j])
            for i in range(len(EXTRA_ELECTIVE_IDS))
            for j in range(i + 1, len(EXTRA_ELECTIVE_IDS))
        ]
        pair_limit = per_pair_cap or max(2, (limit + len(pairs) - 1) // len(pairs))
        feasible_pairs = []

        # Pass 1: fast sweep across all 36 extra-elective pairs
        for pair in pairs:
            if len(results) >= limit or (time.time() - t_start) > time_limit:
                break
            p_opt = {**opt, "force_pair": pair}
            pm, pctx = build_model_v4(data, p_opt)
            psolver = cp_model.CpSolver()
            psolver.parameters.max_time_in_seconds = 1.0
            psolver.parameters.num_workers = 1
            psolver.parameters.enumerate_all_solutions = True
            take = min(pair_limit, limit - len(results))
            cb = make_cb(pctx, p_opt, take, max_skip=max(40, take * 5))
            status = psolver.Solve(pm, cb)
            if cb.added > 0 or status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                feasible_pairs.append(pair)

        # Pass 2: top up from feasible pairs if under limit
        if len(results) < limit and feasible_pairs and (time.time() - t_start) <= time_limit:
            extra_per = max(3, ((limit - len(results)) + len(feasible_pairs) - 1) // len(feasible_pairs))
            for pair in feasible_pairs:
                if len(results) >= limit or (time.time() - t_start) > time_limit:
                    break
                p_opt = {**opt, "force_pair": pair}
                pm, pctx = build_model_v4(data, p_opt)
                psolver = cp_model.CpSolver()
                psolver.parameters.max_time_in_seconds = 1.2
                psolver.parameters.num_workers = 1
                psolver.parameters.enumerate_all_solutions = True
                take = min(extra_per * 2, limit - len(results))
                cb = make_cb(pctx, p_opt, take, max_skip=max(100, take * 8))
                psolver.Solve(pm, cb)

        # Pass 3: if still well under limit, run one unrestricted sweep with a quick timer
        if len(results) < limit and (time.time() - t_start) <= time_limit:
            pm, pctx = build_model_v4(data, opt)
            psolver = cp_model.CpSolver()
            psolver.parameters.max_time_in_seconds = max(1.0, time_limit - (time.time() - t_start))
            psolver.parameters.num_workers = 1
            psolver.parameters.enumerate_all_solutions = True
            cb = make_cb(pctx, opt, limit - len(results), max_skip=max(200, (limit - len(results)) * 10))
            psolver.Solve(pm, cb)

        return results

    m, ctx = build_model_v4(data, opt)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_workers = 1
    solver.parameters.enumerate_all_solutions = True
    cb = make_cb(ctx, opt, limit, max_skip=max(200, limit * 8))
    solver.Solve(m, cb)
    return results


def format_plan(res, out, idx=None):
    C = res["courses"]
    opt = res["options"]
    hdr = f"#{idx} " if idx is not None else ""
    fs_str = "/".join(f"{k.replace('Spring ', 'Sp').replace('Fall ', 'F')}:{v}" for k, v in res["fs_loads"].items())
    out.write(
        f"--- {hdr}[{res['config']}] ({res['bucket']}) | last={res['last_term']} | "
        f"peak={res['peak_fs']} cr | excess>12={res['excess_over_12']} | spread={res['spread_ce']} | "
        f"S3={res['s3_cr']} S4={res['s4_cr']} | GE={res['ge_used']} | waste={res['waste_cr']} | "
        f"waiver={'Y' if res['waiver'] else 'N'} | 118sum={'Y' if res['tent_118_summer'] else 'N'} | "
        f"extra=[{', '.join(res['extra_electives'])}] | {fs_str} ---\n"
    )
    out.write("  Fall 1    [SCCC done] 14 cr: SPN 111, COM 100, WRT 102, MAT 120X, TCE 100\n")
    cum = BASE_CREDITS
    for t in range(1, NT):
        cs = res["plan"][TERMS[t]]
        if not cs:
            if SEAS[t] in ("Fall", "Spring") or t == SUMMER4:
                out.write(f"  {TERMS[t]:9s} [{PHASE[t]:9s}]  - (free)\n")
            continue
        tot_t = sum(C[c]["pl"][f"{t}|{l}"][0] for c, l in cs)
        cnt_t = sum(C[c]["pl"][f"{t}|{l}"][1] for c, l in cs if not (t in (6, 7) and C[c]["ese_w"]))
        if t in (6, 7):
            cnt_t += min(
                opt.get("ese_tsm", ESE_TSM_ELECTIVE_CREDITS),
                sum(C[c]["ese_w"].get(str(t), 0) for c, l in cs),
            )
        cum += tot_t
        lab = {"SCCC": "SCCC", "TSM": "SBU-TSM", "COMPE": "SBU-CompE"}[PHASE[t]]

        def nm(c, l):
            if c.startswith("GE-"):
                return f"opt-GE {c[3:]} ({GE_NAME[c[3:]]}, {'SBU' if l == 'B' else 'SCCC'})"
            tag = " @SBU" if (l == "B" and PHASE[t] == "SCCC") else " @SCCC" if (l == "S" and PHASE[t] != "SCCC") else ""
            return C[c]["label"] + tag + (" *" if C[c]["waste"] else "")

        items = ", ".join(nm(c, l) for c, l in cs)
        out.write(f"  {TERMS[t]:9s} [{lab:9s}] {tot_t:2d} cr ({cnt_t:2d} cnt) cum {cum:3d}: {items}\n")
    out.write(
        f"  Totals: {res['total_cr']} cr (SCCC {res['transfer_cr']}, SBU {res['sbu_cr']}, "
        f"qual@SBU<=Sp2 {res['sbu_qual']}, ESE124={res['ese124']}, "
        f"Calc2@SBU={'Y' if res['calc2_sbu'] else 'N'})\n\n"
    )


def format_plan_compact(res, out, idx):
    """Single-block compact format for bulk dump so 5,000 schedules stays ~3-4 MB and very readable."""
    fs_str = " ".join(f"{k.replace('Spring ', 'Sp').replace('Fall ', 'F')}={v}" for k, v in res["fs_loads"].items())
    out.write(
        f"#{idx:04d} [{res['config']}] {res['bucket']} | last={res['last_term']} | "
        f"peak={res['peak_fs']} ex12={res['excess_over_12']} sprd={res['spread_ce']} "
        f"S3={res['s3_cr']} S4={res['s4_cr']} W={res['winter_cr']} "
        f"GE={res['ge_used']} waste={res['waste_cr']} wvr={'Y' if res['waiver'] else 'N'} "
        f"118sum={'Y' if res['tent_118_summer'] else 'N'} qual={res['sbu_qual']} "
        f"tot={res['total_cr']} (SCCC={res['transfer_cr']},SBU={res['sbu_cr']}) "
        f"ex=[{','.join(c[4:] for c in res['extra_electives'])}] | {fs_str}\n"
    )
    parts = []
    for t in range(1, NT):
        cs = res["plan"][TERMS[t]]
        if not cs:
            continue
        tn = TERMS[t].replace("Spring ", "Sp").replace("Summer ", "Su").replace("Fall ", "F").replace("Winter ", "Wi")
        C = res["courses"]
        tot_t = sum(C[c]["pl"][f"{t}|{l}"][0] for c, l in cs)
        def snm(c, l):
            if c.startswith("GE-"):
                return f"GE:{c[3:]}{'@B' if l == 'B' else '@S'}"
            if c.startswith("ESE "):
                return f"E{c[4:]}"
            if c.startswith("MAT "):
                return f"M{c[4:]}" + ("@B" if (l == "B" and PHASE[t] == "SCCC") else "@S" if (l == "S" and PHASE[t] != "SCCC") else "")
            if c.startswith("PHY "):
                return f"P{c[4:]}" + ("@B" if (l == "B" and PHASE[t] == "SCCC") else "@S" if (l == "S" and PHASE[t] != "SCCC") else "")
            if c == "CHE 131":
                return "CHE" + ("@B" if (l == "B" and PHASE[t] == "SCCC") else "@S" if (l == "S" and PHASE[t] != "SCCC") else "")
            return c.replace(" ", "") + ("*" if C[c]["waste"] else "")
        parts.append(f"{tn}({tot_t}):" + ",".join(snm(c, l) for c, l in cs))
    out.write("  " + " | ".join(parts) + "\n")


def load_data():
    d = PROJECT_V3_DIR / "inputs_transfer"
    return {
        "offered": sb.parse_roster((d / "roster.txt").read_text()),
        "ug": sb.parse_undergrad((d / "undergrad_restrictions.txt").read_text()),
        "credits": sb.parse_program((d / "program.txt").read_text())[0],
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--probe", action="store_true", help="Only run optimal configuration matrix probe")
    ap.add_argument("--cap", type=int, default=5000, help="Target max total unique schedules")
    args = ap.parse_args()

    data = load_data()
    base = dict(
        cse101_done=False,
        no_f5=False,
        no_waiver=False,
        no_tentative=False,
        cross_ese=(),
        ese_tsm=3,
        spring2_zero=True,
        hard_set=HARD_DEFAULT,
        optional_ge=True,
        no_calc2_sbu=True,
    )

    configs = [
        ("nocross",    "No cross-enrollment (cleanest); summer ESE 118 offered", dict(no_cross=True)),
        ("nocross-noT","No cross-enrollment; summer ESE 118 NOT offered", dict(no_cross=True, no_tentative=True)),
        ("S",          "Strict base (cross-enroll allowed, no ESE pre-Sp2); summer ESE 118 offered", {}),
        ("S-noT",      "Strict base; summer ESE 118 NOT offered", dict(no_tentative=True)),
        ("S-VC",       "Strict base + SBU visiting caps (<=24 tot, <=9/FS); summer ESE 118 offered", dict(visit_caps=True)),
        ("S-noT-VC",   "Strict base + visiting caps; summer ESE 118 NOT offered", dict(visit_caps=True, no_tentative=True)),
        ("124c",       "ESE 124 at SBU while at SCCC (override); summer ESE 118 offered", dict(cross_ese=("ESE 124",))),
        ("124c-noT",   "ESE 124 at SBU while at SCCC; summer ESE 118 NOT offered", dict(cross_ese=("ESE 124",), no_tentative=True)),
        ("124t",       "ESE 124 in TSM phase (override); summer ESE 118 offered", dict(allow_124_tsm=True)),
        ("124t-noT",   "ESE 124 in TSM phase; summer ESE 118 NOT offered", dict(allow_124_tsm=True, no_tentative=True)),
        ("124b",       "ESE 124 allowed both SCCC & TSM; summer ESE 118 offered", dict(cross_ese=("ESE 124",), allow_124_tsm=True)),
        ("124b-noT",   "ESE 124 allowed both SCCC & TSM; summer ESE 118 NOT offered", dict(cross_ese=("ESE 124",), allow_124_tsm=True, no_tentative=True)),
        ("physB",      "3-sem physics PHY 125/126/127+133/134 allowed; summer ESE 118 offered", dict(phy_b=True)),
        ("physB-noT",  "3-sem physics allowed; summer ESE 118 NOT offered", dict(phy_b=True, no_tentative=True)),
        ("hardN",      "Narrow hard set (MAT 132, PHY 131 only); summer ESE 118 offered", dict(hard_set=HARD_CORE)),
        ("hardN-noT",  "Narrow hard set; summer ESE 118 NOT offered", dict(hard_set=HARD_CORE, no_tentative=True)),
        ("hardW",      "Wide hard set (calc/phys + ESE 305); summer ESE 118 offered", dict(hard_set=HARD_WIDE)),
        ("hardW-noT",  "Wide hard set; summer ESE 118 NOT offered", dict(hard_set=HARD_WIDE, no_tentative=True)),
    ]

    t0 = time.time()
    print("PHASE 1: Computing optimal BALANCED (closer to 12, Fall 5 encouraged) and FASTEST (Spring 4 if possible) plans...", flush=True)
    matrix_rows = []
    optimal_plans = []
    seen_sigs = set()

    for key, desc, extra in configs:
        for mode in ("balanced", "fastest"):
            opt = {**base, **extra}
            if mode == "balanced":
                # Encourage checking what happens with Fall 5 free vs used naturally via objective
                pass
            res = solve_optimal(data, opt, mode=mode, config_key=key, time_limit=25)
            row = {"config": key, "mode": mode, "desc": desc, "feasible": res is not None}
            if res:
                sig = plan_signature(res)
                if sig not in seen_sigs:
                    seen_sigs.add(sig)
                    optimal_plans.append(res)
                row.update({
                    "last_term": res["last_term"],
                    "used_f5": res["used_f5"],
                    "peak_fs": res["peak_fs"],
                    "excess_over_12": res["excess_over_12"],
                    "spread_ce": res["spread_ce"],
                    "s3_cr": res["s3_cr"],
                    "s4_cr": res["s4_cr"],
                    "sp2_cr": res["sp2_cr"],
                    "winter_cr": res["winter_cr"],
                    "ge_used": res["ge_used"],
                    "waste_cr": res["waste_cr"],
                    "waiver": res["waiver"],
                    "tent_118": res["tent_118_summer"],
                    "sbu_qual": res["sbu_qual"],
                    "ese124": res["ese124"],
                    "extra_el": res["extra_electives"],
                    "fs_loads": res["fs_loads"],
                })
                print(
                    f"[{time.time()-t0:5.1f}s] {key:12s} {mode:8s} | last={res['last_term']:8s} "
                    f"peak={res['peak_fs']:2d} ex12={res['excess_over_12']:2d} sprd={res['spread_ce']} "
                    f"S3={res['s3_cr']} S4={res['s4_cr']} GE={res['ge_used']} W={res['winter_cr']:2d} "
                    f"wvr={'Y' if res['waiver'] else '-'} waste={res['waste_cr']}",
                    flush=True,
                )
            else:
                print(f"[{time.time()-t0:5.1f}s] {key:12s} {mode:8s} | INFEASIBLE", flush=True)
            matrix_rows.append(row)

    # Also test specifically: for nocross / S / S-noT, can we do 0 gen-eds? And can we hit peak=12?
    print("\nPROBE: Testing 0-gen-ed and peak<=12 feasibility...", flush=True)
    special_probes = [
        ("nocross_0GE_bal",    dict(no_cross=True, no_extra_ge=True, force_s4_free=True)),
        ("nocross_peak12",     dict(no_cross=True, max_fs_load=12, cap_includes_spring2=False, force_s4_free=True)),
        ("nocross_peak12_all", dict(no_cross=True, max_fs_load=12, cap_includes_spring2=True, force_s4_free=True)),
        ("nocross_peak12_S4",  dict(no_cross=True, max_fs_load=12, cap_includes_spring2=False, force_s4_free=False)),
        ("nocross_noT_0GE",    dict(no_cross=True, no_tentative=True, no_extra_ge=True, force_s4_free=True)),
        ("nocross_noT_pk12",   dict(no_cross=True, no_tentative=True, max_fs_load=12, cap_includes_spring2=False, force_s4_free=True)),
        ("nocross_noT_pk12_S4",dict(no_cross=True, no_tentative=True, max_fs_load=12, cap_includes_spring2=False, force_s4_free=False)),
        ("S_pk12_S4free",      dict(max_fs_load=12, cap_includes_spring2=False, force_s4_free=True)),
        ("S_noT_pk12_S4free",  dict(no_tentative=True, max_fs_load=12, cap_includes_spring2=False, force_s4_free=True)),
        ("S_0GE_Sp4",          dict(no_extra_ge=True, force_f5=False, force_s4_free=True)),
        ("S_0GE_F5",           dict(no_extra_ge=True, force_f5=True, force_s4_free=True)),
        ("124c_pk12_S4free",   dict(cross_ese=("ESE 124",), max_fs_load=12, cap_includes_spring2=False, force_s4_free=True)),
        ("124t_pk12_S4free",   dict(allow_124_tsm=True, max_fs_load=12, cap_includes_spring2=False, force_s4_free=True)),
        ("nocross_noWvr",      dict(no_cross=True, no_waiver=True, force_f5=True, force_s4_free=True)),
        ("nocross_noT_noWvr",  dict(no_cross=True, no_tentative=True, no_waiver=True, force_s4_free=True)),
    ]
    probe_results = []
    for pname, pextra in special_probes:
        opt = {**base, **pextra}
        res = solve_optimal(data, opt, mode="balanced", config_key=pname, time_limit=20)
        if res:
            sig = plan_signature(res)
            if sig not in seen_sigs:
                seen_sigs.add(sig)
                optimal_plans.append(res)
            print(
                f"[{time.time()-t0:5.1f}s] PROBE {pname:20s} OK   | last={res['last_term']:8s} "
                f"peak={res['peak_fs']:2d} ex12={res['excess_over_12']:2d} S3={res['s3_cr']} S4={res['s4_cr']} "
                f"GE={res['ge_used']} W={res['winter_cr']:2d} wvr={'Y' if res['waiver'] else '-'} waste={res['waste_cr']}",
                flush=True,
            )
            probe_results.append((pname, True, res["last_term"], res["peak_fs"], res["s4_cr"], res["ge_used"], res["waste_cr"]))
        else:
            print(f"[{time.time()-t0:5.1f}s] PROBE {pname:20s} NO", flush=True)
            probe_results.append((pname, False, "-", "-", "-", "-", "-"))

    if args.probe:
        return

    print(f"\nPHASE 2: Enumerating up to {args.cap} unique diverse schedules across configurations...", flush=True)
    # Keep total unique schedules capped at args.cap (~5000).
    # Note: we set zero_waste=True for clean enumeration buckets where feasible, and keep Summer 4 free
    # for the primary buckets, while also dedicating buckets to peak<=13, peak<=14, Spring 4 (fast),
    # 0-GE vs optional-GE-in-SCCC, Summer 4 allowed (for peak=12!), and alternate configurations.
    all_plans = list(optimal_plans)
    remaining = lambda: max(0, args.cap - len(all_plans))

    # (config_key, bucket_label, extra_opt, target_quota, diversify_electives)
    # (config_key, bucket_label, extra_opt, target_quota, diversify_electives)
    # Note: cap_includes_spring2=True keeps Spring 2 within the same credit ceiling too.
    buckets = [
        # --- Primary: No cross-enrollment, Summer ESE 118 offered ---
        ("nocross", "F5-pk13-ex1-S4free-0GE-noW",
         dict(no_cross=True, no_waiver=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=1, zero_waste=True, no_extra_ge=True), 350, True),
        ("nocross", "F5-pk13-ex1-S4free-0GE",
         dict(no_cross=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=1, zero_waste=True, no_extra_ge=True), 300, True),
        ("nocross", "F5-pk13-ex3-S4free-0GE",
         dict(no_cross=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=3, zero_waste=True, no_extra_ge=True), 350, True),
        ("nocross", "F5-pk13-S4free-optGE",
         dict(no_cross=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=3, zero_waste=True, no_ge_outside_sccc_main=True, min_ge=1), 400, True),
        ("nocross", "F5-pk14-S4free-0GE",
         dict(no_cross=True, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 300, True),
        ("nocross", "F5-pk14-S4free-optGE",
         dict(no_cross=True, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, no_ge_outside_sccc_main=True, min_ge=1), 250, True),
        ("nocross", "Sp4-pk15-S4free-0GE",
         dict(no_cross=True, force_f5=False, force_s4_free=True, max_fs_load=15, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 300, True),
        ("nocross", "Sp4-pk15-S4free-optGE",
         dict(no_cross=True, force_f5=False, force_s4_free=True, max_fs_load=15, cap_includes_spring2=True, zero_waste=True, no_ge_outside_sccc_main=True, min_ge=1), 260, True),

        # --- Primary: No cross-enrollment, Summer ESE 118 NOT offered ---
        ("nocross-noT", "F5-pk13-ex2-S4free-0GE",
         dict(no_cross=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=2, zero_waste=True, no_extra_ge=True), 300, True),
        ("nocross-noT", "F5-pk13-ex4-S4free-0GE",
         dict(no_cross=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=4, zero_waste=True, no_extra_ge=True), 280, True),
        ("nocross-noT", "F5-pk13-S4free-optGE",
         dict(no_cross=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=4, zero_waste=True, no_ge_outside_sccc_main=True, min_ge=1), 350, True),
        ("nocross-noT", "F5-pk14-S4free-0GE",
         dict(no_cross=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 260, True),

        # --- Strict base with cross-enrollment (and visiting caps) ---
        ("S-VC", "F5-pk13-ex2-S4free-0GE",
         dict(visit_caps=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=2, zero_waste=True, no_extra_ge=True), 260, True),
        ("S-VC", "F5-pk13-S4free-optGE",
         dict(visit_caps=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=3, zero_waste=True, no_ge_outside_sccc_main=True, min_ge=1), 260, True),
        ("S-VC", "Sp4-pk15-S4free-0GE",
         dict(visit_caps=True, force_f5=False, force_s4_free=True, max_fs_load=15, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 220, True),
        ("S-noT-VC", "F5-pk13-ex3-S4free-0GE",
         dict(visit_caps=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=3, zero_waste=True, no_extra_ge=True), 260, True),
        ("S-noT-VC", "F5-pk13-S4free-optGE",
         dict(visit_caps=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=4, zero_waste=True, no_ge_outside_sccc_main=True, min_ge=1), 260, True),
        ("S", "F5-pk14-S4free-optGE",
         dict(force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, no_ge_outside_sccc_main=True, min_ge=1), 200, True),
        ("S-noT", "F5-pk14-S4free-optGE",
         dict(no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, no_ge_outside_sccc_main=True, min_ge=1), 200, True),

        # --- Alternate configurations (ESE 124 overrides, 3-sem physics, hard sets) ---
        ("124c", "F5-pk13-S3S4free-0GE",
         dict(cross_ese=("ESE 124",), force_f5=True, force_s3_free=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=2, zero_waste=True, no_extra_ge=True), 200, True),
        ("124c", "Sp4-pk14-S4free-0GE",
         dict(cross_ese=("ESE 124",), force_f5=False, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 200, True),
        ("124c-noT", "F5-pk13-S3S4free-0GE",
         dict(cross_ese=("ESE 124",), no_tentative=True, force_f5=True, force_s3_free=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=2, zero_waste=True, no_extra_ge=True), 180, True),
        ("124t", "F5-pk13-ex2-S4free-0GE",
         dict(allow_124_tsm=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=2, zero_waste=True, no_extra_ge=True), 200, True),
        ("124t", "Sp4-pk14-S4free-0GE",
         dict(allow_124_tsm=True, force_f5=False, force_s4_free=True, max_fs_load=14, cap_includes_spring2=True, zero_waste=True, no_extra_ge=True), 160, True),
        ("124t-noT", "F5-pk13-ex2-S4free-0GE",
         dict(allow_124_tsm=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=2, zero_waste=True, no_extra_ge=True), 180, True),
        ("124b", "F5-pk13-S3S4free-0GE",
         dict(cross_ese=("ESE 124",), allow_124_tsm=True, force_f5=True, force_s3_free=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=2, zero_waste=True, no_extra_ge=True), 120, True),
        ("physB", "F5-pk13-ex2-S4free-0GE",
         dict(phy_b=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=2, zero_waste=True, no_extra_ge=True), 150, True),
        ("physB-noT", "F5-pk13-ex3-S4free-0GE",
         dict(phy_b=True, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=3, zero_waste=True, no_extra_ge=True), 150, True),
        ("hardW", "F5-pk13-ex2-S4free-0GE",
         dict(hard_set=HARD_WIDE, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=2, zero_waste=True, no_extra_ge=True), 150, True),
        ("hardW-noT", "F5-pk13-ex3-S4free-0GE",
         dict(hard_set=HARD_WIDE, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=3, zero_waste=True, no_extra_ge=True), 150, True),
        ("hardN", "F5-pk13-ex2-S4free-0GE",
         dict(hard_set=HARD_CORE, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=2, zero_waste=True, no_extra_ge=True), 120, True),
        ("hardN-noT", "F5-pk13-ex3-S4free-0GE",
         dict(hard_set=HARD_CORE, no_tentative=True, force_f5=True, force_s4_free=True, max_fs_load=13, cap_includes_spring2=True, max_excess12=3, zero_waste=True, no_extra_ge=True), 120, True),
    ]

    bucket_counts = []
    for ckey, blabel, bextra, quota, div_el in buckets:
        rem = remaining()
        if rem <= 0:
            break
        take = min(quota, rem)
        bopt = {**base, **bextra}
        found = enumerate_bucket(
            data, bopt, ckey, blabel, take, seen_sigs,
            diversify_electives=div_el, time_limit=14
        )
        all_plans.extend(found)
        bucket_counts.append((ckey, blabel, len(found), quota))
        print(
            f"[{time.time()-t0:5.1f}s] BUCKET {ckey:12s} {blabel:24s} -> +{len(found):3d} (total={len(all_plans):4d})",
            flush=True,
        )

    # Sort all plans best-first:
    # 1. No Calc 2 at SBU
    # 2. Summer 4 free
    # 3. 0 wasted credits
    # 4. Closer to 12 credits: peak_fs, then excess_over_12, then spread_ce
    # 5. Fewer optional gen-eds needed (cleanest)
    # 6. Lower winter credits & summer 3 credits
    # 7. Standard configs (nocross / S / S-VC) before overrides
    cfg_rank = {k: i for i, (k, _, _) in enumerate(configs)}
    all_plans.sort(key=lambda r: (
        int(r["calc2_sbu"]),
        r["s4_cr"] > 0,
        r["s4_cr"],
        r["waste_cr"],
        r["peak_fs"],
        r["excess_over_12"],
        r["spread_ce"],
        r["ge_used"],
        r["winter_cr"],
        r["s3_cr"],
        cfg_rank.get(r["config"], 99),
        r["config"],
    ))

    # Write results
    out_dir = SCRIPT_DIR / "transfer_results_v4"
    out_dir.mkdir(exist_ok=True)
    txt_path = SCRIPT_DIR / "all_available_schedules.txt"
    json_path = out_dir / "schedules_v4.json"
    matrix_path = out_dir / "matrix_v4.json"

    with open(txt_path, "w") as f:
        f.write("SCCC -> SBU TSM -> SBU CompE SCHEDULE BUILDER v4 (OPTIONAL GEN-EDS, FALL 5 ENCOURAGED FOR ~12 CR)\n")
        f.write("=" * 116 + "\n")
        f.write(f"Total unique valid schedules in this file: {len(all_plans)} (capped at ~{args.cap} across all configurations)\n")
        f.write("Rules applied:\n")
        f.write("  * Fall 1 done (14 cr): SPN 111, COM 100, WRT 102, MAT 120X, TCE 100\n")
        f.write("  * NEW: Gen eds (HUM/GLO/USA/ARTS/SBS) are OPTIONAL (<=1 each, used only when helpful, not required)\n")
        f.write("  * NEW: Extending to Fall 5 is allowed & encouraged to keep Fall/Spring closer to 12 cr (instead of 15+)\n")
        f.write("  * Spring 2 (TSM) has 0 credit minimum; all other used Fall/Spring terms need >=12 major-counting credits\n")
        f.write("  * At most 1 hard course per summer (HARD_DEFAULT = MAT 132, PHY 131, MAT 203, MAT 303, PHY 132/125/126/127)\n")
        f.write("  * MAT 131 in Spring 1 (SCCC), MAT 132 in Summer 1 (avoid Calc 2 at SBU)\n")
        f.write("  * >=10 qualifying SBU credits required before Summer 2; total >=120 cr, transfer <=84 cr, SBU >=36 cr\n")
        f.write("  * ESE 300 waiver applies when ESE 280 and ESE 440 are taken together after ESE 300\n")
        f.write("  * All 5 requested electives (355, 375, 381, 356, 323) + 2 from extra pool [327,337,342,343,346,358,360,388,457]\n")
        f.write("  * NOTE: Schedules are sampled & capped per configuration/elective-pair bucket (NOT an exhaustive multi-GB dump).\n\n")

        f.write("SECTION 1: CONFIGURATION MATRIX (BALANCED = closer to 12 cr / Fall 5 OK | FASTEST = finish Spring 4 if possible)\n")
        f.write("-" * 116 + "\n")
        f.write(f"{'config':12s}{'mode':9s}{'ok':4s}{'last':9s}{'pk':3s}{'ex12':5s}{'spr':4s}{'S3':3s}{'S4':3s}{'Sp2':4s}{'W':3s}{'GE':3s}{'wst':4s}{'wvr':4s}{'118s':5s}{'qual':5s}{'FS loads'}\n")
        for r in matrix_rows:
            if not r["feasible"]:
                f.write(f"{r['config']:12s}{r['mode']:9s}NO\n")
                continue
            fsl = "/".join(str(v) for v in r["fs_loads"].values())
            f.write(
                f"{r['config']:12s}{r['mode']:9s}{'yes':4s}{r['last_term']:9s}{r['peak_fs']:<3d}"
                f"{r['excess_over_12']:<5d}{r['spread_ce']:<4d}{r['s3_cr']:<3d}{r['s4_cr']:<3d}"
                f"{r['sp2_cr']:<4d}{r['winter_cr']:<3d}{r['ge_used']:<3d}{r['waste_cr']:<4d}"
                f"{'Y' if r['waiver'] else '-':4s}{'Y' if r['tent_118'] else '-':5s}{r['sbu_qual']:<5d}{fsl}\n"
            )

        f.write("\nSECTION 2: SPECIAL FEASIBILITY PROBES\n")
        f.write("-" * 116 + "\n")
        for pname, ok, last, pk, s4, ge, wst in probe_results:
            f.write(f"  {pname:22s}: {'OK  ' if ok else 'NO  '} last={str(last):8s} peak={str(pk):2s} S4={str(s4):2s} GE={str(ge):2s} waste={str(wst)}\n")

        f.write("\nSECTION 3: ENUMERATION BUCKET COUNTS\n")
        f.write("-" * 116 + "\n")
        for ckey, blabel, got, quota in bucket_counts:
            f.write(f"  {ckey:12s} {blabel:24s}: {got:4d} / {quota:4d}\n")

        f.write("\n\nSECTION 4: DETAILED BEST PLANS (ONE PER CONFIGURATION + MODE)\n")
        f.write("=" * 116 + "\n\n")
        for i, res in enumerate(optimal_plans, 1):
            format_plan(res, f, idx=i)

        f.write("\n\nSECTION 5: ALL SAMPLED UNIQUE VALID SCHEDULES (SORTED BEST-FIRST, COMPACT FORMAT)\n")
        f.write("=" * 116 + "\n")
        f.write("Shorthand: E=ESE, M=MAT, P=PHY, CHE=CHE 131, GE:CAT=optional gen-ed, @B=at SBU, @S=at SCCC, *=filler/waste\n")
        f.write("Terms: Wi=Winter, Sp=Spring, Su=Summer, F=Fall | Numbers in parens = term credits\n")
        f.write("Header: pk=peak FS load, ex12=sum(max(0,FS-12)), sprd=CompE FS spread, S3/S4=Summer 3/4 cr, W=Winter cr, GE=#opt gen-eds\n\n")
        for i, res in enumerate(all_plans, 1):
            format_plan_compact(res, f, i)

    # Deduplicate course catalogs so schedules_v4.json stays ~4-5 MB instead of ~39 MB
    catalogs = []
    cat_index = {}
    slim_plans = []
    for p in all_plans:
        ckey_json = json.dumps(p["courses"], sort_keys=True, separators=(",", ":"))
        cid = cat_index.get(ckey_json)
        if cid is None:
            cid = len(catalogs)
            cat_index[ckey_json] = cid
            catalogs.append(p["courses"])
        entry = {k: v for k, v in p.items() if k != "courses"}
        entry["catalog_id"] = cid
        slim_plans.append(entry)

    payload = {"format": "v4-compact", "catalogs": catalogs, "schedules": slim_plans}
    json_path.write_text(json.dumps(payload, separators=(",", ":")))
    matrix_path.write_text(json.dumps({"matrix": matrix_rows, "probes": probe_results, "buckets": bucket_counts}, indent=2))
    sz_mb = txt_path.stat().st_size / (1024 * 1024)
    print(f"\nDONE in {time.time()-t0:.1f}s! Wrote {len(all_plans)} unique plans to {txt_path} ({sz_mb:.2f} MB)", flush=True)
    print(f"JSON saved to {json_path} ({json_path.stat().st_size/(1024*1024):.2f} MB, {len(catalogs)} unique catalogs)", flush=True)


if __name__ == "__main__":
    main()
