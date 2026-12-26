import json, sys, time
from pathlib import Path
import transfer_planner as tp
import schedule_builder as sb

d = Path("inputs_transfer")
data = {"offered": sb.parse_roster((d / "roster.txt").read_text()),
        "ug": sb.parse_undergrad((d / "undergrad_restrictions.txt").read_text()),
        "credits": sb.parse_program((d / "program.txt").read_text())[0]}
base = dict(cse101_done=False, no_f5=False, no_waiver=False, no_tentative=False, cross_ese=(), ese_tsm=3,
            spring2_zero=True, hard_set=tp.HARD_DEFAULT)
CONC = [
    ("S",      "Strict base: no ESE before Spring 2, ESE 124 only after CompE admission; Spring 2 has no credit requirement; <=1 hard course per summer", {}),
    ("124c",   "ESE 124 taken at SBU while still at SCCC (needs ECE override + CEAS visiting exception)", dict(cross_ese=("ESE 124",))),
    ("124t",   "ESE 124 taken in Spring/Summer 2 as a TSM student (override)", dict(allow_124_tsm=True)),
    ("124b",   "ESE 124 allowed both while at SCCC and as a TSM student", dict(cross_ese=("ESE 124",), allow_124_tsm=True)),
    ("physB",  "3-semester physics sequence PHY 125/126/127 (+133/134) at SBU allowed", dict(phy_b=True)),
    ("hardN",  "NARROW 'hard' = only MAT 132 and PHY 131", dict(hard_set=tp.HARD_CORE)),
    ("hardW",  "WIDE 'hard' = calc/physics sequence + ESE 305", dict(hard_set=tp.HARD_WIDE)),
    ("old12",  "REFERENCE: previous rules (Spring 2 still needs 12 counting credits, no hard-course limit)", dict(spring2_zero=False, hard_set=())),
    ("allese", "REFERENCE: ESE 123/118/305 also allowed at SBU while at SCCC (you excluded this)", dict(cross_ese="all")),
    ("nocross","REFERENCE: no cross-enrollment in either direction", dict(no_cross=True)),
]
rows, plans = [], []
t0 = time.time()
for key, desc, extra in CONC:
  for vc in (False, True):
    for tent in (False, True):
        opt = {**base, **extra, "no_tentative": tent, "visit_caps": vc}
        res = tp.solve(data, opt)
        tag = f"{key}{'-noT' if tent else ''}{'-VC' if vc else ''}"
        row = {"key": tag, "desc": desc, "tentative_118_summer_offered": not tent, "visit_caps": vc, "feasible": res is not None}
        if res:
            P, C = res["plan"], res["courses"]
            used = [(c, t, l) for t, n in enumerate(tp.TERMS) for c, l in P[n]]
            tot = lambda t: sum(C[c]["pl"][f"{t}|{l}"][0] for c, l in P[tp.TERMS[t]])
            lastt = max(t for c, t, l in used)
            pre = sorted({c for c, t, l in used if c.startswith("ESE") and l == "B" and t < 6})
            qual = sum(C[c]["pl"][f"{t}|{l}"][0] for c, t, l in used if C[c]["qual"] and l == "B" and t <= 6)
            row.update(last=tp.TERMS[lastt], f5=tot(16) > 0, s3=tot(11), s4=tot(15), spring2=tot(6), qual=qual, pre_ese=pre,
                       e124=[(tp.TERMS[t], l) for c, t, l in used if c == "ESE 124"][0],
                       waiver=res["waiver"], tent=any(c == "ESE 118" and tp.SEAS[t] == "Summer" for c, t, l in used),
                       calc2=any(c == "MAT 132" and l == "B" for c, t, l in used), physB=res["phys_b"],
                       peak=max(tot(t) for t in tp.FS if t >= 2 and t != 3), waste=sum(C[c]["pl"][f"{t}|{l}"][0] for c, t, l in used if C[c]["waste"]),
                       hard_summers={tp.TERMS[t]: [c for c, tt, l in used if tt == t and c in set(res['options'].get('hard_set', []))] for t in tp.SUMMER}, stages=res["stages"])
            res["name"] = tag + "  " + desc
            plans.append(res)
        rows.append(row)
        print(f"[{time.time()-t0:5.0f}s] {tag:12s} feasible={row['feasible']}", flush=True)
Path("transfer_results_v3").mkdir(exist_ok=True)
Path("transfer_results_v3/matrix.json").write_text(json.dumps(rows, indent=1, default=str))
Path("transfer_results_v3/transfer_plans_v3.json").write_text(json.dumps(plans, indent=1))
with open("transfer_results_v3/concession_matrix_v3.txt", "w") as f:
    f.write("CONCESSION MATRIX (each row = base rules + that one concession; 'T' = tentative summer ESE 118 offered)\n" + "=" * 118 + "\n")
    f.write("Rules: Spring 2 has no 12-credit requirement; each summer holds at most ONE hard course (hard set per row key); ESE before Spring 2 only as listed\n")
    f.write("VC = SBU visiting-student limits applied before Spring 2 (<=24 credits total, <=9 per fall/spring)\n")
    f.write(f"{'option':12s}{'T':2s}{'ok':4s}{'last term':10s}{'F5':3s}{'S3cr':5s}{'Sp2cr':6s}{'SBUqual':8s}{'ESE124':16s}{'wvr':4s}{'118sum':7s}{'calc2@SBU':10s}{'peak':5s}{'waste':6s}{'ESE pre-Sp2'}\n")
    for r in rows:
        if not r["feasible"]:
            f.write(f"{r['key']:12s}{'T' if r['tentative_118_summer_offered'] else '-':2s}NO\n"); continue
        f.write(f"{r['key']:12s}{'T' if r['tentative_118_summer_offered'] else '-':2s}{'yes':4s}{r['last']:10s}{'Y' if r['f5'] else '-':3s}{r['s3']:<5d}{r['spring2']:<6d}{r['qual']:<8d}{str(r['e124'][0])+'@'+str(r['e124'][1]):16s}{'Y' if r['waiver'] else '-':4s}{'Y' if r['tent'] else '-':7s}{'Y' if r['calc2'] else '-':10s}{r['peak']:<5d}{r['waste']:<6d}{','.join(x[4:] for x in r['pre_ese']) or '-'}\n")
    f.write("\nLEGEND  F5 = Fall 5 used | S3cr/Sp2cr = credits in Summer 3 / Spring 2 | SBUqual = qualifying credits taken at SBU before Summer 2 | 118sum = relies on tentative summer ESE 118\n\n")
    for r in rows:
        f.write(f"{r['key']:12s} {r['desc']}\n")
    f.write("\n\nFULL PLANS\n" + "=" * 118 + "\n")
    for res in plans:
        f.write(f"\n=== {res['name']} ===\n"); tp.show(res, f)
print("done")
