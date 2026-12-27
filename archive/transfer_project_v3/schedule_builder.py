#!/usr/bin/env python3
"""
Stony Brook Computer Engineering (BE, accelerated BE/MS) schedule builder.

Reads four plain-text files:
    roster.txt                 term offerings (Summer / Fall / Spring lines)
    undergrad_restrictions.txt prerequisites, corequisites, major & standing limits
    grad_restrictions.txt      same for 500-level ESE courses
    program.txt                catalog text (required courses + credits)

and enumerates EVERY schedule that satisfies the constraints below, writing
them to a text file.

Terms (in order):
    Summer 1, Fall 1, Spring 1, Summer 2, Fall 2, Spring 2, Summer 3, Fall 3, Spring 3
The "6 semesters" are the six Fall/Spring terms.  Summers are optional extras.

Usage:
    python3 schedule_builder.py                       # defaults, writes all_schedules.txt
    python3 schedule_builder.py --count-only          # just count, write nothing
    python3 schedule_builder.py --fs-max 14           # allow 12-14 credits in Fall/Spring
    python3 schedule_builder.py --assume all          # try every 123/124 combination
    python3 schedule_builder.py --max-schedules 5000  # cap output per scenario
"""
import argparse
import itertools
import re
import statistics
import sys
import time
from pathlib import Path

# ----------------------------------------------------------------------------
# CONFIGURATION  (everything the request specified, plus clearly-labelled assumptions)
# ----------------------------------------------------------------------------
BASE_TERM_NAMES = ["Summer 1", "Fall 1", "Spring 1", "Summer 2", "Fall 2",
                   "Spring 2", "Summer 3", "Fall 3", "Spring 3", "Summer 4"]
TERM_NAMES = list(BASE_TERM_NAMES)
SEASONS = ["Summer", "Fall", "Spring"] * 3 + ["Summer"]
N_TERMS = len(TERM_NAMES)
OPTIONAL_FS_TERMS = {"Fall 4"}         # the extra Fall (Task 2): may hold fewer than 12 credits, even 0
UNAVAILABLE_TERMS = {0}               # Summer 1 cannot be used (request); Summer 4 replaces it
IS_FS = [s != "Summer" for s in SEASONS]


def configure_terms(extra_fall=False):
    """Task 1 = 10 terms (Summer 1 .. Summer 4).  Task 2 adds 'Fall 4' after Summer 4."""
    global TERM_NAMES, SEASONS, N_TERMS, IS_FS
    TERM_NAMES = list(BASE_TERM_NAMES) + (["Fall 4"] if extra_fall else [])
    SEASONS = ["Summer", "Fall", "Spring"] * 3 + ["Summer"] + (["Fall"] if extra_fall else [])
    N_TERMS = len(TERM_NAMES)
    IS_FS = [x != "Summer" for x in SEASONS]
NO_MAJOR_RESTRICTED = {0, 1}          # Summer 1 and Fall 1  (from the request)

MIN_FS = 12                           # minimum credits per Fall/Spring semester (request)
MAX_FS = 13                           # ASSUMPTION: keeps all six semesters within 1 credit
MAX_SUMMER = 99                       # no credit cap (request); the summer COURSE rule still applies
START_CREDITS = 60                    # ASSUMPTION: credits earned before Summer 1 (-> U3)
STUDENT_MAJOR = "Computer Engineering"

REQUESTED_UG_ELECTIVES = [355, 375, 381, 356, 323]       # (request)
SUBSTITUTE_UG_ELECTIVES = [326, 327, 343, 346, 358, 360, 366, 388, 457, 481]  # CE elective list
ALLOWED_GRAD = [507, 545, 566, 547, 534, 577, 555, 565, 516, 597]  # (request)
N_GRAD = 2
GRAD_EARLIEST = "Summer 3"            # ASSUMPTION: grad courses only after accelerated admission

MIN_UG_ELECTIVES_BEFORE_440 = 2       # (request) counted from the undergraduate electives

# Credits are NOT in the supplied files for electives.  Edit if your catalog differs.
ELECTIVE_CREDITS = {355: 4, 381: 4}   # ESE 355 and ESE 381 are 4-credit courses
DEFAULT_ELECTIVE_CREDITS = 3
GRAD_CREDITS = 3

# Prerequisite text that is free-form in the restriction files.
#  "X or equivalent" -> ALIASES says which course counts as the equivalent.
ALIASES = {"ESE 218": "ESE 118"}      # ESE 218 was renumbered ESE 118 (Digital Logic)
PREREQ_OVERRIDES = {
    # "senior-level course in signals and systems"
    "ESE 547": ("course", "ESE 305"),
    # "background in embedded systems and computer networking"
    #  -> embedded = ESE 280, networking = ESE 346 (not in this plan, so ESE 534 is excluded)
    "ESE 534": ("and", [("course", "ESE 280"), ("course", "ESE 346")]),
}
ASSUMED_COMPLETE_PREFIXES = ("AMS", "MAT", "WRT")  # all math & SBC done (request)
ASSUMED_COMPLETE_CODES = {"PHY 131", "PHY 133"}    # Classical Physics 1 done (request)
# PHY 132, CHE 131 and ESE 271 are all INCOMPLETE and must be taken (request).
# Exactly one of ESE 123 / ESE 124 may be marked complete (request).
EXTRA_COURSES = {                      # additional required math courses (request)
    "MAT 203": {"credits": 4, "seasons": {"Fall", "Spring", "Summer"}},   # (request) any term
    "MAT 303": {"credits": 4, "seasons": {"Fall", "Spring", "Summer"}},
}
USER_DIFFICULTY = {"MAT 203": 27, "MAT 303": 27,               # rankings given in the request
                   "ESE 300": 0, "ESE 301": 0}                 # difficulty 0 ...
INVISIBLE_DIFFICULTY = {"ESE 300", "ESE 301"}                  # ... and ignored entirely in every difficulty
                                                               # calculation (loads, std dev, summer rule)
CREDIT_TERMS = [1, 2, 4, 5, 7, 8]      # the six Fall/Spring semesters (credit-balance preference)
PREREQ_OVERRIDES_EXTRA = {"MAT 303": ("course", "MAT 203")}    # Calc IV follows Calc III
EARLIEST_TERM = {"ESE 300": "Summer 2", "ESE 301": "Summer 2"}  # (request)
NO_ESE_FALL1 = False                   # True = no ESE course of any kind in Fall 1

# ---- difficulty model (from Engineering_Course_Difficulty_Rankings.txt, /50 scale) ----------
HIGH_DIFFICULTY = 39        # "really high" = Tier 1 in the report (39-44).  Summer: ONE such course
                            # alone, OR up to TWO courses that are all below this.
MAX_SUMMER_COURSES = 2
# Terms whose difficulty should be consistent: Spring 1 .. Spring 3 (Fall/Spring terms only).
CONSISTENCY_TERMS = [2, 4, 5, 7, 8]          # Spring 1, Fall 2, Spring 2, Fall 3, Spring 3
FALL1_TERM = 1
FALL1_EASIER_RATIO = 0.90   # Fall 1 counts as "easier" if its load <= 90% of the consistency-term mean
SUMMER3_TERM = 6
STD_BUCKET = 1.5            # std-dev differences smaller than this (total-difficulty points) are ties
# The report does NOT rate these courses.  Estimates below use the report's own 5-dimension
# rubric (Abs/Lab/Wkld/Exam/Synth, 10 pts each) and are guesses - edit freely.
DIFFICULTY_ESTIMATES = {
    "ESE 124": 21,   # intro programming: abs 3, lab 6, wkld 7, exam 4, synth 1
    "ESE 375": 34,   # DSP architectures (needs 280+305): 8/7/7/5/7
    "ESE 381": 34,   # embedded II, continuation of 280:  5/9/9/5/6
    "ESE 356": 31,   # digital system spec & modeling:    6/8/7/4/6
    "PHY 132": 28,   # Classical Physics II + lab:        7/4/7/7/3
    "ESE 545": 34,   # grad, catalog-only guess
    "ESE 547": 36,
    "ESE 516": 37,
    "ESE 565": 35,
    "ESE 597": 15,   # grad practicum/internship-style credit: low exam/abstraction load
    "ESE 123": 20,
}
DEFAULT_DIFFICULTY = 30

TRUE = ("true",)
FALSE = ("false",)
CODE_RE = re.compile(r"\b([A-Z]{3})\s*(\d{3})\b")


# ----------------------------------------------------------------------------
# FILE PARSING
# ----------------------------------------------------------------------------
def parse_roster(text):
    offered = {}
    for line in text.splitlines():
        m = re.match(r"\s*(Summer|Fall|Spring)\s*:\s*(.*)", line)
        if not m:
            continue
        for a, b in CODE_RE.findall(m.group(2)):
            offered.setdefault(f"{a} {b}", set()).add(m.group(1))
    return offered


def parse_requirement(text):
    """Turn restriction text into an expression tree.
    ';' = AND of clauses; 'or' = OR; 'and'/',' = AND.  Permission-only alternatives
    ('or instructor permission') are NOT counted as satisfying a prerequisite."""
    t = (text or "").strip()
    if not t or t.lower() == "none":
        return TRUE
    return ("and", [_parse_clause(c) for c in t.split(";") if c.strip()])


def _parse_clause(c):
    # "X or equivalent" is NOT automatically satisfied; only X (or its ALIASES entry) counts.
    c = re.sub(r"\s*(?:,\s*)?or\s+(?:similar\s+or\s+)?equivalent\b", "", c, flags=re.I)
    s = re.sub(r",\s*or\s+", " or ", c)
    s = re.sub(r",\s*and\s+", " and ", s)
    s = s.replace(",", " and ")
    alts = []
    for a in re.split(r"\s+or\s+", s):
        if re.search(r"permission|approval", a, re.I):
            continue
        alts.append(("and", [_parse_atom(p) for p in re.split(r"\s+and\s+", a)]))
    return ("or", alts) if alts else TRUE


def _parse_atom(p):
    codes = [f"{a} {b}" for a, b in CODE_RE.findall(p)]
    if not codes:
        return TRUE                    # major / standing / free text, handled elsewhere
    if len(codes) == 1:
        return ("course", codes[0])
    return ("and", [("course", c) for c in codes])


def split_fields(line):
    keys = "course restriction|corequisite|major restriction|standing restriction|other restriction"
    parts = re.split(rf"({keys}):", line)
    code = parts[0].strip().rstrip(":").strip()
    fields = {}
    for i in range(1, len(parts) - 1, 2):
        fields[parts[i]] = parts[i + 1].strip().rstrip(";").strip()
    return code, fields


def parse_undergrad(text):
    out = {}
    for line in text.splitlines():
        if not line.strip().startswith("ESE"):
            continue
        code, f = split_fields(line)
        m = re.search(r"U(\d)", f.get("standing restriction", ""))
        out[code] = {
            "prereq": parse_requirement(f.get("course restriction", "none")),
            "coreq": parse_requirement(f.get("corequisite", "none")),
            "major_restricted": f.get("major restriction", "no").lower().startswith("yes"),
            "standing": int(m.group(1)) if m else 0,
            "other": f.get("other restriction", ""),
        }
    return out


def parse_grad(text):
    out = {}
    for line in text.splitlines():
        if not line.strip().startswith("ESE"):
            continue
        code, f = split_fields(line)
        mj = f.get("major restriction", "no")
        degrees = None
        if mj.lower().startswith("yes"):
            inner = re.search(r"\((.*)\)", mj)
            inner = inner.group(1) if inner else ""
            inner = re.sub(r"B\.S\. in\s+", "", inner)
            inner = re.sub(r"\s+required", "", inner)
            degrees = [d.strip() for d in re.split(r",\s*(?:or\s+)?|\s+or\s+", inner) if d.strip()]
        out[code] = {"prereq": parse_requirement(f.get("course restriction", "none")),
                     "degrees": degrees, "raw_prereq": f.get("course restriction", "")}
    return out


def parse_difficulty(text):
    """Pull '<course> ... NN/50' rows out of the ranking table in the report."""
    t = text.replace("\r\n", "\n").replace("\r", "\n").lstrip("\ufeff")
    pat = re.compile(r"(?m)^\s*\d+\s*\n\s*((?:ESE|CHE|PHY) \d{3})[^\n]*\n\s*(?:Fall|Spr|Sum)[^\n]*\n"
                     r"(?:\s*\d+\s*\n){5}\s*(\d+)/50")
    return {m.group(1): int(m.group(2)) for m in pat.finditer(t)}


def parse_program(text):
    start = text.find("Degree Requirements")
    end = text.find("\nGrading", start)
    body = text[start:end if end > 0 else None]
    credits = {}
    for m in re.finditer(r"^([A-Z]{3}) (\d{3}) - .+? (\d+) credits?\s*$", body, re.M):
        credits.setdefault(f"{m.group(1)} {m.group(2)}", int(m.group(3)))
    n_elec = 7
    m = re.search(r"(Seven|Six|Eight|Five)\s+upper-level ESE", body)
    if m:
        n_elec = {"Five": 5, "Six": 6, "Seven": 7, "Eight": 8}[m.group(1)]
    return credits, n_elec


# ----------------------------------------------------------------------------
# REQUIREMENT -> DNF (list of alternative sets of plan courses)
# ----------------------------------------------------------------------------
def to_dnf(expr, in_plan, assumed):
    k = expr[0]
    if k == "true":
        return [frozenset()]
    if k == "false":
        return []
    if k == "course":
        c = ALIASES.get(expr[1], expr[1])
        if c in in_plan:                      # courses in the plan must be scheduled first
            return [frozenset([c])]
        if c in assumed or c.startswith(ASSUMED_COMPLETE_PREFIXES):
            return [frozenset()]
        return []
    if k == "or":
        res = []
        for e in expr[1]:
            res += to_dnf(e, in_plan, assumed)
        return list(dict.fromkeys(res))
    if k == "and":
        res = [frozenset()]
        for e in expr[1]:
            sub = to_dnf(e, in_plan, assumed)
            res = list({a | b for a in res for b in sub})
        return res
    raise ValueError(expr)


# ----------------------------------------------------------------------------
# PLANNER (search for one scenario)
# ----------------------------------------------------------------------------
class Planner:
    def __init__(self, data, scenario, cfg):
        self.cfg = cfg
        self.scenario = scenario
        self.notes = []
        offered, ug, gr, credits = data["offered"], data["ug"], data["grad"], data["credits"]
        assumed = set(ASSUMED_COMPLETE_CODES)
        done = set()
        if scenario["done123"]:
            done.add("ESE 123")
        if scenario["done124"]:
            done.add("ESE 124")
        if scenario.get("one_of"):
            done.add(scenario["one_of"])
        assumed |= done

        # --- course pool ---------------------------------------------------
        req = {}
        for code, cr in credits.items():
            if code.startswith("ESE"):
                req[code] = cr
        req["PHY 132"] = credits.get("PHY 132", 3) + credits.get("PHY 134", 1)   # lecture + lab
        req["CHE 131"] = credits.get("CHE 131", 4)
        for c, info in EXTRA_COURSES.items():
            req[c] = info["credits"]
        for code in list(req):
            if code in done:
                del req[code]
        self.required = req

        # undergraduate electives (requested first, substitutes if unavailable)
        base_plan = set(req)
        self.ug_electives = {}
        pool = [f"ESE {n}" for n in REQUESTED_UG_ELECTIVES]
        subs = [f"ESE {n}" for n in SUBSTITUTE_UG_ELECTIVES if f"ESE {n}" not in pool]
        need = data["n_ug_electives"]
        for code in pool + subs:
            if len(self.ug_electives) >= need:
                break
            plan_try = base_plan | set(self.ug_electives) | {code}
            ok, why = self._available(code, offered, ug, None, plan_try, assumed, grad=False)
            if ok:
                self.ug_electives[code] = ELECTIVE_CREDITS.get(int(code[4:]), DEFAULT_ELECTIVE_CREDITS)
                if code not in pool:
                    self.notes.append(f"{code} used as a substitute elective")
            elif code in pool:
                self.notes.append(f"Requested elective {code} unavailable: {why}")

        # graduate electives
        exclude = set(cfg.get("exclude_grad", ()))
        cand = [f"ESE {n}" for n in ALLOWED_GRAD if f"ESE {n}" not in exclude]
        plan_all = set(req) | set(self.ug_electives) | set(cand)
        changed = True
        self.grad_excluded = {}
        while changed:
            changed = False
            for code in list(cand):
                ok, why = self._available(code, offered, ug, gr, plan_all, assumed, grad=True)
                if not ok:
                    cand.remove(code)
                    plan_all.discard(code)
                    self.grad_excluded[code] = why
                    changed = True
        for c in exclude:
            self.grad_excluded[c] = "avoided by preference (used only if no schedule works without it)"
        self.grad_pool = {c: GRAD_CREDITS for c in cand}

        # --- index structures ---------------------------------------------
        self.codes = list(req) + list(self.ug_electives) + list(self.grad_pool)
        self.idx = {c: i for i, c in enumerate(self.codes)}
        n = len(self.codes)
        plan = set(self.codes)
        self.credit, self.offer, self.prereq, self.coreq = [], [], [], []
        self.stand, self.majr = [], []
        for c in self.codes:
            self.credit.append(req.get(c) or self.ug_electives.get(c) or self.grad_pool.get(c))
            self.offer.append(self._offer_mask(c, offered))
            self.prereq.append(self._masks(self._prereq_expr(c, ug, gr), plan, assumed))
            self.coreq.append(self._masks(ug[c]["coreq"], plan, assumed) if c in ug else [0])
            self.stand.append(ug[c]["standing"] if c in ug else 0)
            self.majr.append(bool(ug[c]["major_restricted"]) if c in ug else False)
        self.score, self.score_estimated = [], []
        for c in self.codes:
            if c in data["difficulty"]:
                self.score.append(data["difficulty"][c]); self.score_estimated.append(False)
            else:
                self.score.append(DIFFICULTY_ESTIMATES.get(c, DEFAULT_DIFFICULTY)); self.score_estimated.append(True)
        self.high = cfg.get("high", HIGH_DIFFICULTY)
        self.use_summer_rule = bool(data["difficulty"]) and cfg.get("summer_rule", True)
        self.MANDATORY = sum(1 << self.idx[c] for c in list(req) + list(self.ug_electives))
        self.GRAD = sum(1 << self.idx[c] for c in self.grad_pool)
        self.UGE = sum(1 << self.idx[c] for c in self.ug_electives)
        self.earliest = [TERM_NAMES.index(EARLIEST_TERM[c]) if c in EARLIEST_TERM else 0 for c in self.codes]
        self.no_ese_fall1 = cfg.get("no_ese_fall1", NO_ESE_FALL1)
        self.i440 = self.idx.get("ESE 440")
        self.grad_first = TERM_NAMES.index(cfg["grad_earliest"])
        self.lo = [cfg["fs_min"] if IS_FS[t] and TERM_NAMES[t] not in OPTIONAL_FS_TERMS else 0
                   for t in range(N_TERMS)]
        self.hi = [cfg["fs_max"] if IS_FS[t] else cfg["summer_max"] for t in range(N_TERMS)]
        for t in UNAVAILABLE_TERMS:
            self.lo[t] = self.hi[t] = 0
        if cfg.get("summer3_free"):
            self.hi[SUMMER3_TERM] = 0
        self.cap_from = [sum(self.hi[t:]) for t in range(N_TERMS + 1)]
        self.need_from = [sum(self.lo[t:]) for t in range(N_TERMS + 1)]
        self._count = {}
        self._cred_cache = {}

    # -- availability / expression helpers ----------------------------------
    def _prereq_expr(self, c, ug, gr):
        if c in PREREQ_OVERRIDES_EXTRA:
            return PREREQ_OVERRIDES_EXTRA[c]
        if c in PREREQ_OVERRIDES:
            return PREREQ_OVERRIDES[c]
        if c in ug:
            return ug[c]["prereq"]
        if c in gr:
            return gr[c]["prereq"]
        return TRUE

    def _available(self, code, offered, ug, gr, plan, assumed, grad):
        if code not in offered:
            return False, "not offered in any term on the roster"
        if grad:
            info = gr.get(code)
            if info is None:
                return False, "not in graduate restriction file"
            if info["degrees"] and not any(d in (STUDENT_MAJOR, "Engineering") for d in info["degrees"]):
                return False, "major restriction: needs B.S. in " + " / ".join(info["degrees"])
            expr = PREREQ_OVERRIDES.get(code, info["prereq"])
        else:
            info = ug.get(code)
            if info is None:
                return False, "not in undergraduate restriction file"
            expr = PREREQ_OVERRIDES.get(code, info["prereq"])
        if not to_dnf(expr, plan - {code}, assumed):
            missing = sorted(set(m.group(0) for m in CODE_RE.finditer(
                str(expr))) - plan - assumed)
            return False, "prerequisite cannot be met (needs " + ", ".join(missing or ["?"]) + \
                          ", which is not offered or not in the plan)"
        return True, ""

    def _offer_mask(self, c, offered):
        seasons = offered.get(c, set())
        return sum(1 << t for t in range(N_TERMS) if SEASONS[t] in seasons)

    def _masks(self, expr, plan, assumed):
        out = []
        for alt in to_dnf(expr, plan, assumed):
            out.append(sum(1 << self.idx[c] for c in alt))
        return out

    # -- search -------------------------------------------------------------
    def credits_of(self, mask):
        v = self._cred_cache.get(mask)
        if v is None:
            v = sum(self.credit[i] for i in range(len(self.codes)) if mask >> i & 1)
            self._cred_cache[mask] = v
        return v

    @staticmethod
    def _standing(credits):
        return 1 if credits < 24 else 2 if credits < 56 else 3 if credits < 88 else 4

    def eligible(self, t, mask):
        level = None
        res = []
        for i in range(len(self.codes)):
            if mask >> i & 1 or not (self.offer[i] >> t & 1):
                continue
            if self.majr[i] and t in NO_MAJOR_RESTRICTED:
                continue
            if t < self.earliest[i]:
                continue
            if self.no_ese_fall1 and t == 1 and self.codes[i].startswith("ESE"):
                continue
            if self.GRAD >> i & 1 and t < self.grad_first:
                continue
            if not any((mask & a) == a for a in self.prereq[i]):
                continue
            if not self.coreq[i]:
                continue                     # corequisite can never be met
            if self.stand[i]:
                if level is None:
                    level = self._standing(START_CREDITS + self.credits_of(mask))
                if level < self.stand[i]:
                    continue
            if i == self.i440 and bin(mask & self.UGE).count("1") < MIN_UG_ELECTIVES_BEFORE_440:
                continue
            res.append(i)
        return res

    def options(self, t, mask):
        """All course subsets for term t as (added_mask, credits)."""
        elig = self.eligible(t, mask)
        lo, hi = self.lo[t], self.hi[t]
        suffix = [0] * (len(elig) + 1)
        for k in range(len(elig) - 1, -1, -1):
            suffix[k] = suffix[k + 1] + self.credit[elig[k]]
        grads_have = bin(mask & self.GRAD).count("1")
        out = []

        def rec(k, add, cred, g):
            if cred > hi or cred + suffix[k] < lo:
                return
            if k == len(elig):
                full = mask | add
                for i in range(len(self.codes)):
                    if add >> i & 1 and self.coreq[i] != [0] and \
                            not any((full & a) == a for a in self.coreq[i]):
                        return
                if self.use_summer_rule and not IS_FS[t]:
                    chosen = [j for j in range(len(self.codes))
                              if add >> j & 1 and self.codes[j] not in INVISIBLE_DIFFICULTY]
                    if len(chosen) > MAX_SUMMER_COURSES:
                        return
                    if len(chosen) == 2 and any(self.score[j] >= self.high for j in chosen):
                        return
                out.append((add, cred))
                return
            i = elig[k]
            rec(k + 1, add, cred, g)
            if not (self.GRAD >> i & 1) or g < N_GRAD:
                rec(k + 1, add | (1 << i), cred + self.credit[i], g + (1 if self.GRAD >> i & 1 else 0))

        rec(0, 0, 0, grads_have)
        return out

    def _quick_ok(self, t, mask):
        rem = self.MANDATORY & ~mask
        i = 0
        r = rem
        while r:
            if r & 1 and not (self.offer[i] >> t):
                return False
            r >>= 1
            i += 1
        need_g = N_GRAD - bin(mask & self.GRAD).count("1")
        total = self.credits_of(rem) + GRAD_CREDITS * need_g
        return self.need_from[t] <= total <= self.cap_from[t]

    def count(self, t, mask):
        key = (t, mask)
        v = self._count.get(key)
        if v is not None:
            return v
        if t == N_TERMS:
            ok = (mask & self.MANDATORY) == self.MANDATORY and \
                 bin(mask & self.GRAD).count("1") == N_GRAD
            v = 1 if ok else 0
        elif not self._quick_ok(t, mask):
            v = 0
        else:
            v = 0
            for add, _ in self.options(t, mask):
                v += self.count(t + 1, mask | add)
        self._count[key] = v
        return v

    def enumerate(self):
        stack = []

        def rec(t, mask):
            if t == N_TERMS:
                yield tuple(stack)
                return
            for add, _ in self.options(t, mask):
                nm = mask | add
                if self.count(t + 1, nm):
                    stack.append(add)
                    yield from rec(t + 1, nm)
                    stack.pop()

        yield from rec(0, 0)

    # -- presentation -------------------------------------------------------
    def course_list(self, add):
        names = []
        for i, c in enumerate(self.codes):
            if add >> i & 1:
                names.append(f"{c} ({self.credit[i]})")
        return names

    def term_credits(self, sched):
        return [self.credits_of(a) for a in sched]

    def sort_key(self, sched):
        cr = self.term_credits(sched)
        fs = [c for c, f in zip(cr, IS_FS) if f]
        summers_used = sum(1 for c, f in zip(cr, IS_FS) if not f and c > 0)
        # more of the load in summers first (user preference), then fewer summers, then balance
        return (sum(fs), summers_used, max(fs) - min(fs), sched)

    # -- difficulty metrics ---------------------------------------------------
    def term_load(self, add):
        """TOTAL difficulty of a term = sum of the course scores (/50 each).  Credits and course
        averages play no part; ESE 300/301 are left out entirely."""
        return float(sum(self.score[i] for i in range(len(self.codes))
                         if add >> i & 1 and self.codes[i] not in INVISIBLE_DIFFICULTY))

    def metrics(self, sched):
        cr = self.term_credits(sched)
        loads = [self.term_load(a) for a in sched]
        vals = [loads[t] for t in CONSISTENCY_TERMS]
        mean = statistics.mean(vals)
        ratio = loads[FALL1_TERM] / mean
        fs = [cr[t] for t in CREDIT_TERMS]
        i597 = self.idx.get("ESE 597")
        n597 = 1 if i597 is not None and any(a >> i597 & 1 for a in sched) else 0
        return {"max_fs": max(fs), "spread_fs": max(fs) - min(fs), "n597": n597, "credits": cr, "loads": loads, "mean": mean, "std": statistics.pstdev(vals),
                "f1_ratio": ratio, "f1_easier": ratio <= FALL1_EASIER_RATIO,
                "s3_free": cr[SUMMER3_TERM] == 0}

    @staticmethod
    def rank_key(m):
        """Lexicographic: avoid ESE 597, Summer 3 as light as possible (0 = free), Fall 1 easier, consistency
        (bucketed), then credit balance (lowest max, smallest spread), easiest Fall 1, exact consistency."""
        return (m["n597"], m["credits"][SUMMER3_TERM], not m["f1_easier"], int(m["std"] / STD_BUCKET),
                m["max_fs"], m["spread_fs"], round(m["loads"][FALL1_TERM], 3), round(m["std"], 3))

    def grads_of(self, sched):
        g = 0
        for a in sched:
            g |= a
        return [c for c in self.grad_pool if g >> self.idx[c] & 1]


def format_schedule(pl, sched, number):
    cr = pl.term_credits(sched)
    fs = [c for c, f in zip(cr, IS_FS) if f]
    sm = [c for c, f in zip(cr, IS_FS) if not f]
    lines = [f"Schedule {number} | {pl.scenario['label']} | grad electives: {', '.join(pl.grads_of(sched))}",
             f"  Fall/Spring credits: {' / '.join(map(str, fs))}   Summer credits: {' / '.join(map(str, sm))}   Total: {sum(cr)}"]
    for t, add in enumerate(sched):
        courses = ", ".join(pl.course_list(add)) if add else "-"
        lines.append(f"  {TERM_NAMES[t]:9s} [{cr[t]:2d}] {courses}")
    return "\n".join(lines)


def format_detailed(pl, sched, rank, m):
    def n_counted(add):
        return sum(1 for i in range(len(pl.codes)) if add >> i & 1 and pl.codes[i] not in INVISIBLE_DIFFICULTY)
    lines = [f"Rank {rank} | {pl.scenario['label']} | grad electives: {', '.join(pl.grads_of(sched))}",
             f"  Total difficulty Spring1/Fall2/Spring2/Fall3/Spring3: {' / '.join(f'{m['loads'][t]:.0f}' for t in CONSISTENCY_TERMS)}"
             f"  (mean {m['mean']:.1f}, std dev {m['std']:.2f})   Fall 1 total {m['loads'][FALL1_TERM]:.0f}"
             f" = {m['f1_ratio']:.0%} of mean   Summer 3: {'free' if m['s3_free'] else str(m['credits'][SUMMER3_TERM]) + ' cr'}"]
    for t, add in enumerate(sched):
        cr = m["credits"][t]
        courses = ", ".join(f"{pl.codes[i]} ({pl.credit[i]}cr, " + ("d-" if pl.codes[i] in INVISIBLE_DIFFICULTY else
                            f"d{pl.score[i]}{'*' if pl.score_estimated[i] else ''}") + ")"
                            for i in range(len(pl.codes)) if add >> i & 1) or "-"
        lines.append(f"  {TERM_NAMES[t]:9s} [{cr:2d} cr | total {m['loads'][t]:4.0f} | {n_counted(add)} counted] {courses}")
    return "\n".join(lines)


def format_compact(pl, sched, rank, m):
    short = "+".join(n for n, f in (("123", pl.scenario["done123"]), ("124", pl.scenario["done124"])) if f) or "none"
    head = (f"#{rank} [ESE {short} done] grads {','.join(g[4:] for g in pl.grads_of(sched))} | "
            f"std {m['std']:.2f} | F1 {m['f1_ratio']:.0%} | S3 {'free' if m['s3_free'] else str(m['credits'][SUMMER3_TERM]) + 'cr'}")
    terms = " | ".join(f"{TERM_NAMES[t].replace('Summer ', 'Su').replace('Spring ', 'Sp').replace('Fall ', 'F')} "
                       f"[{m['credits'][t]}] " + (", ".join(pl.codes[i][4:] if pl.codes[i].startswith('ESE') else pl.codes[i]
                                                         for i in range(len(pl.codes)) if add >> i & 1) or "-")
                       for t, add in enumerate(sched))
    return head + "\n  " + terms


# ----------------------------------------------------------------------------
def load_data(folder):
    folder = Path(folder)
    rd = lambda n: (folder / n).read_text(encoding="utf-8", errors="replace")
    credits, n_elec = parse_program(rd("program.txt"))
    offered = parse_roster(rd("roster.txt"))
    for c in ("PHY 132", "CHE 131"):          # not on the ESE roster: Fall/Spring only (request)
        offered[c] = {"Fall", "Spring"}
    for c, info in EXTRA_COURSES.items():
        offered[c] = set(info["seasons"])
    diff_file = folder / "difficulty_rankings.txt"
    difficulty = parse_difficulty(diff_file.read_text(encoding="utf-8", errors="replace")) \
        if diff_file.exists() else {}
    if difficulty:
        difficulty.update(USER_DIFFICULTY)
    return {"difficulty": difficulty, "offered": offered,
            "ug": parse_undergrad(rd("undergrad_restrictions.txt")),
            "grad": parse_grad(rd("grad_restrictions.txt")),
            "credits": credits,
            "n_ug_electives": n_elec - N_GRAD}      # 7 electives -> 5 undergrad + 2 grad


def make_scenarios(tier):
    """tier = number of {ESE 123, ESE 124} marked complete.  Default run uses tier 1: exactly one."""
    out = []
    for d123, d124 in itertools.product([False, True], repeat=2):
        if tier is not None and d123 + d124 != tier:
            continue
        label = f"ESE 123 {'done' if d123 else 'not done'}, ESE 124 {'done' if d124 else 'not done'}"
        out.append({"done123": d123, "done124": d124, "one_of": None, "label": label})
    return out


TIERS = {"none": [0], "one": [1], "both": [2], "all": [None]}


def solve(data, args, extra_fall):
    """Search order (first success wins):
         for Summer 3 forced empty, then (fallback) merely ranked lightest:
           for ESE 597 excluded, then allowed:
             Fall/Spring maximum 12, 13, 14 ...  (credits are only a preference, so use the lowest that works)
    """
    configure_terms(extra_fall)
    base = {"fs_min": args.fs_min, "summer_max": args.summer_max, "grad_earliest": args.grad_earliest,
            "high": args.high, "no_ese_fall1": args.no_ese_fall1}
    trace = []
    for forced in (True, False):
        for allow597 in (False, True):
            for cap in range(args.fs_start, args.fs_limit + 1):
                cfg = dict(base, fs_max=cap, summer3_free=forced,
                           exclude_grad=set() if allow597 else {"ESE 597"})
                planners, counts = [], []
                for sc in [x for tier in TIERS[args.assume] for x in make_scenarios(tier)]:
                    t0 = time.time()
                    pl = Planner(data, sc, cfg)
                    n = pl.count(0, 0)
                    counts.append((sc["label"], n))
                    if n:
                        planners.append(pl)
                    print(f"  [{'S3 forced empty' if forced else 'S3 ranked'} | 597 {'allowed' if allow597 else 'avoided'} | "
                          f"cap {cap}] {sc['label']}: {n:,} ({time.time() - t0:.1f}s)", flush=True)
                trace.append((forced, allow597, cap, sum(n for _, n in counts)))
                if planners:
                    return enumerate_and_rank(planners, args, cfg, trace, extra_fall)
    return None


def enumerate_and_rank(planners, args, cfg, trace, extra_fall):
    rows, total = [], 0
    for pi, pl in enumerate(planners):
        total += pl.count(0, 0)
        if args.count_only:
            continue
        for sched in pl.enumerate():
            m = pl.metrics(sched)
            rows.append((pl.rank_key(m) + (pi, sched), pi, sched, m))
            if len(rows) > 2 * args.top:
                rows.sort(key=lambda r: r[0])
                del rows[args.top:]
    rows.sort(key=lambda r: r[0])
    rows = rows[:args.top]
    return {"planners": planners, "rows": rows, "total": total, "cfg": cfg, "trace": trace, "extra_fall": extra_fall}


def write_results(res, args, prefix, title):
    planners, rows, cfg = res["planners"], res["rows"], res["cfg"]
    top = rows[0]
    tied = [r for r in rows if r[0][:3] == top[0][:3]]          # tied on 597 / Summer 3 / Fall 1
    pl0 = planners[0]
    hdr = [title, "=" * 78,
           f"Valid schedules found: {res['total']:,}   (best {len(rows):,} ranked below)   tied for best on "
           f"597/Summer 3/Fall 1: {len(tied):,}",
           f"Fall/Spring credit maximum needed: {cfg['fs_max']} (minimum {cfg['fs_min']}; credits beyond the lowest workable "
           f"maximum are only a preference)",
           f"Best achievable: Summer 3 = {top[3]['credits'][SUMMER3_TERM]} credits | Fall 1 easier = {top[3]['f1_easier']} | "
           f"ESE 597 used = {bool(top[3]['n597'])}",
           "", "Hard rules : Summer 1 unavailable; Summer 4 follows Spring 3" + ("; Fall 4 follows Summer 4 (any credits, even 0)" if res["extra_fall"] else ""),
           "             ESE 300/301 not before Summer 2; PHY 132, CHE 131, ESE 271, MAT 203, MAT 303 still to take; exactly one of ESE 123/124 done;",
           "             summers: ONE course rated >= %d/50 OR up to TWO lower-rated courses (ESE 300/301 are ignored in that count);" % pl0.high,
           "             no ECE-major-restricted course in Fall 1; >= 2 undergrad electives before ESE 440; grad electives from %s on;" % cfg["grad_earliest"],
           "             every Fall/Spring semester (Fall 1 .. Spring 3) has >= %d credits; MAT courses may be taken in any term." % cfg["fs_min"],
           "Goals (in order): 0) avoid ESE 597  1) Summer 3 as light as possible  2) Fall 1 total difficulty <= %.0f%% of the Spring1-Spring3 mean"
           % (FALL1_EASIER_RATIO * 100),
           "                  3) Spring1/Fall2/Spring2/Fall3/Spring3 total difficulty equal (std dev)  4) balanced credits (low max, small spread)  5) easiest Fall 1",
           "Difficulty = TOTAL per term (sum of the course scores out of 50; no averaging, no credit weighting); ESE 300/301 are left out entirely. d- = ignored, d<n>* = my estimate.", "",
           "SEARCH TRACE (forced-S3-empty?, ESE 597 allowed?, F/S max -> schedules)"]
    for forced, a597, cap, n in res["trace"]:
        hdr.append(f"  S3 {'forced empty' if forced else 'ranked':13s} | 597 {'allowed' if a597 else 'avoided':7s} | max {cap:2d} -> {n:,}")
    hdr += ["", "COURSE DIFFICULTY USED"]
    seen = {}
    for pl in planners:
        for i, c in enumerate(pl.codes):
            seen[c] = "ignored" if c in INVISIBLE_DIFFICULTY else f"{pl.score[i]}{'*' if pl.score_estimated[i] else ''}"
    hdr.append("  " + ", ".join(f"{c}={v}" for c, v in sorted(seen.items(), key=lambda kv: -int(kv[1].rstrip('*')) if kv[1] != 'ignored' else 0)))
    hdr += ["", "SCENARIOS (schedules)"]
    for pl in planners:
        hdr.append(f"  {pl.count(0, 0):>10,}  {pl.scenario['label']}")
    for c, why in pl0.grad_excluded.items():
        hdr.append(f"  excluded grad {c}: {why}")
    hdr.append("")
    best_path, all_path = Path(f"{prefix}_best.txt"), Path(f"{prefix}_all_ranked.txt")
    with open(best_path, "w", encoding="utf-8") as f:
        f.write("\n".join(hdr) + "\n" + "=" * 78 + f"\nBEST {min(len(rows), args.best_n)} schedules (ranked)\n" + "=" * 78 + "\n\n")
        for k, (_, pi, sched, m) in enumerate(rows[:args.best_n], 1):
            f.write(format_detailed(planners[pi], sched, k, m) + "\n\n")
    with open(all_path, "w", encoding="utf-8") as f:
        f.write("\n".join(hdr) + "\n" + "=" * 78 + f"\nTOP {len(rows):,} SCHEDULES ranked best to worst (compact)\n" + "=" * 78 + "\n\n")
        for k, (_, pi, sched, m) in enumerate(rows, 1):
            f.write(format_compact(planners[pi], sched, k, m) + "\n")
    print(f"wrote {best_path} and {all_path}")


def main():
    ap = argparse.ArgumentParser(description="Difficulty-aware CE schedule builder (Task 1 and Task 2).")
    ap.add_argument("--inputs", default="inputs")
    ap.add_argument("--prefix", default="schedule", help="output files: <prefix>_task1_best.txt etc.")
    ap.add_argument("--task", default="both", choices=["1", "2", "both"],
                    help="1 = Summer 4 is the last term; 2 = an extra Fall 4 follows Summer 4")
    ap.add_argument("--fs-min", type=int, default=MIN_FS)
    ap.add_argument("--fs-start", type=int, default=12, help="first Fall/Spring maximum to try")
    ap.add_argument("--fs-limit", type=int, default=18, help="largest Fall/Spring maximum to try")
    ap.add_argument("--summer-max", type=int, default=MAX_SUMMER)
    ap.add_argument("--grad-earliest", default=GRAD_EARLIEST, choices=BASE_TERM_NAMES)
    ap.add_argument("--assume", default="one", choices=list(TIERS), help="how many of ESE 123/124 are marked done")
    ap.add_argument("--high", type=int, default=HIGH_DIFFICULTY)
    ap.add_argument("--no-ese-fall1", action="store_true", help="forbid ALL ESE courses in Fall 1")
    ap.add_argument("--top", type=int, default=5000, help="rank/keep the best N schedules")
    ap.add_argument("--best-n", type=int, default=500, help="detailed schedules written to *_best.txt")
    ap.add_argument("--count-only", action="store_true")
    args = ap.parse_args()
    data = load_data(args.inputs)
    jobs = []
    if args.task in ("1", "both"):
        jobs.append(("task1", False, "TASK 1 - DIFFICULTY-AWARE SCHEDULE (last term = Summer 4)"))
    if args.task in ("2", "both"):
        jobs.append(("task2", True, "TASK 2 - SAME RULES PLUS AN EXTRA FALL 4 AFTER SUMMER 4"))
    for tag, extra, title in jobs:
        print(f"===== {tag} =====", flush=True)
        res = solve(data, args, extra)
        if res is None:
            print("no feasible schedule found")
            continue
        print(f"{tag}: {res['total']:,} schedules at Fall/Spring max {res['cfg']['fs_max']}")
        if not args.count_only:
            write_results(res, args, f"{args.prefix}_{tag}", title)


if __name__ == "__main__":
    main()
