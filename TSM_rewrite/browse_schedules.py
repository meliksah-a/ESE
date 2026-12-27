#!/usr/bin/env python3
"""
Interactive top-like CLI schedule browser for SCCC -> SBU TSM -> SBU CompE plans.

Zero external dependencies (pure Python stdlib + curses).

Usage:
    python3 browse_schedules.py                         # launch interactive TUI
    python3 browse_schedules.py --waiver yes --peak 13  # launch pre-filtered
    python3 browse_schedules.py --list --limit 10       # non-interactive preview
    python3 browse_schedules.py --detail 1              # print full schedule #1
"""
import argparse
import curses
import json
import locale
import sys
import textwrap
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_JSON = SCRIPT_DIR / "transfer_results_v4" / "schedules_v4.json"

TERMS = [
    "Fall 1", "Winter 1", "Spring 1", "Summer 1", "Fall 2", "Winter 2",
    "Spring 2", "Summer 2", "Fall 3", "Winter 3", "Spring 3", "Summer 3",
    "Fall 4", "Winter 4", "Spring 4", "Summer 4", "Fall 5",
]
SEAS = [
    "Fall", "Winter", "Spring", "Summer", "Fall", "Winter",
    "Spring", "Summer", "Fall", "Winter", "Spring", "Summer",
    "Fall", "Winter", "Spring", "Summer", "Fall",
]
PHASE = ["SCCC"] * 6 + ["TSM"] * 2 + ["COMPE"] * 9
BASE_CREDITS = 14
GE_NAME = {
    "HUM": "ENG 102", "GLO": "HIS 101/102", "USA": "HIS 103/104",
    "ARTS": "Arts elective", "SBS": "SOC 101",
}


def load_schedules(json_path=DEFAULT_JSON):
    """Load schedules from compact v4 JSON (or legacy full JSON)."""
    raw = json.loads(Path(json_path).read_text())
    if isinstance(raw, dict) and raw.get("format") == "v4-compact":
        catalogs = raw["catalogs"]
        items = raw["schedules"]
        get_cat = lambda r: catalogs[r["catalog_id"]]
    else:
        catalogs = None
        items = raw
        get_cat = lambda r: r["courses"]

    # Enrich each record once with computed boolean flags for fast filtering
    records = []
    for i, r in enumerate(items, 1):
        plan = r["plan"]
        uses_cross = any(
            (PHASE[t] == "SCCC" and loc == "B") or (PHASE[t] != "SCCC" and loc == "S")
            for t, tn in enumerate(TERMS)
            for _c, loc in plan.get(tn, [])
        )
        e124 = r.get("ese124") or ""
        if e124.startswith(("Spring 1", "Summer 1", "Fall 2")):
            e124_mode = "SCCC"
        elif e124.startswith(("Spring 2", "Summer 2")):
            e124_mode = "TSM"
        else:
            e124_mode = "CompE"
        rec = dict(r)
        rec["_id"] = i
        rec["_cross"] = uses_cross
        rec["_e124_mode"] = e124_mode
        rec["_cat"] = get_cat(r)
        # Prebuild lowercase search haystack
        course_tokens = " ".join(c for tn in TERMS for c, _l in plan.get(tn, []))
        rec["_haystack"] = (
            f"{' '.join(r.get('configs', [r['config']]))} {r['bucket']} {r['last_term']} "
            f"{'waiver' if r['waiver'] else 'nowaiver'} "
            f"{'cross' if uses_cross else 'nocross'} "
            f"{' '.join(r.get('extra_electives', []))} {course_tokens}"
        ).lower()
        records.append(rec)
    return records


def default_filters():
    return {
        "waiver": "any",       # any | yes | no
        "peak": None,          # None | 13 | 14 | 15
        "cross": "any",        # any | no | yes
        "finish": "any",       # any | Fall 5 | Spring 4
        "ge": "any",           # any | 0 | >=1 | <=1 | <=2
        "s4": "any",           # any | free | used
        "s3": "any",           # any | free | <=4 | <=7
        "tent118": "any",      # any | no | yes
        "e124": "any",         # any | CompE | SCCC | TSM
        "phys": "any",         # any | std | 3sem
        "config": "any",       # any | exact config tag in configs list
        "search": "",          # free-text substring / comma-separated terms
    }


def matches(rec, flt):
    if flt["waiver"] == "yes" and not rec["waiver"]:
        return False
    if flt["waiver"] == "no" and rec["waiver"]:
        return False
    if flt["peak"] is not None and rec["peak_fs"] > flt["peak"]:
        return False
    if flt["cross"] == "yes" and not rec["_cross"]:
        return False
    if flt["cross"] == "no" and rec["_cross"]:
        return False
    if flt["finish"] != "any" and rec["last_term"] != flt["finish"]:
        return False
    ge = rec["ge_used"]
    if flt["ge"] == "0" and ge != 0:
        return False
    if flt["ge"] == ">=1" and ge < 1:
        return False
    if flt["ge"] == "<=1" and ge > 1:
        return False
    if flt["ge"] == "<=2" and ge > 2:
        return False
    if flt["s4"] == "free" and rec["s4_cr"] != 0:
        return False
    if flt["s4"] == "used" and rec["s4_cr"] == 0:
        return False
    if flt["s3"] == "free" and rec["s3_cr"] != 0:
        return False
    if flt["s3"] == "<=4" and rec["s3_cr"] > 4:
        return False
    if flt["s3"] == "<=7" and rec["s3_cr"] > 7:
        return False
    if flt["tent118"] == "no" and rec["tent_118_summer"]:
        return False
    if flt["tent118"] == "yes" and not rec["tent_118_summer"]:
        return False
    if flt["e124"] != "any" and rec["_e124_mode"] != flt["e124"]:
        return False
    if flt["phys"] == "std" and rec["phys_b"]:
        return False
    if flt["phys"] == "3sem" and not rec["phys_b"]:
        return False
    if flt["config"] != "any" and flt["config"] not in rec.get("configs", [rec["config"]]):
        return False
    q = flt["search"].strip().lower()
    if q:
        for tok in q.split():
            if tok not in rec["_haystack"]:
                return False
    return True


SORT_MODES = [
    ("best",   "Best overall"),
    ("peak",   "Lowest peak cr"),
    ("excess", "Closest to 12 cr"),
    ("total",  "Lowest total cr"),
    ("finish", "Earliest finish"),
    ("ge",     "Fewest gen-eds"),
    ("s3",     "Lightest Summer 3"),
    ("config", "Config name"),
]


def sort_records(recs, mode):
    if mode == "best":
        return sorted(recs, key=lambda r: r["_id"])
    if mode == "peak":
        return sorted(recs, key=lambda r: (r["peak_fs"], r["excess_over_12"], r["spread_ce"], r["_id"]))
    if mode == "excess":
        return sorted(recs, key=lambda r: (r["excess_over_12"], r["peak_fs"], r["spread_ce"], r["_id"]))
    if mode == "total":
        return sorted(recs, key=lambda r: (r["total_cr"], r["peak_fs"], r["_id"]))
    if mode == "finish":
        return sorted(recs, key=lambda r: (0 if r["last_term"] == "Spring 4" else 1, r["peak_fs"], r["_id"]))
    if mode == "ge":
        return sorted(recs, key=lambda r: (r["ge_used"], r["peak_fs"], r["excess_over_12"], r["_id"]))
    if mode == "s3":
        return sorted(recs, key=lambda r: (r["s3_cr"], r["peak_fs"], r["excess_over_12"], r["_id"]))
    if mode == "config":
        return sorted(recs, key=lambda r: (r["config"], r["peak_fs"], r["_id"]))
    return list(recs)


def icons(ascii_mode=False):
    return ("Y", "X") if ascii_mode else ("✓", "✗")


def format_row_plain(rec, ascii_mode=False):
    ok, no = icons(ascii_mode)
    w_ic = ok if rec["waiver"] else no
    x_ic = ok if rec["_cross"] else no
    t_ic = ok if rec["tent_118_summer"] else no
    return (
        f"schedule {rec['_id']} - "
        f"ese waiver {w_ic}, "
        f"peak {rec['peak_fs']} credits, "
        f"total {rec['total_cr']} credits, "
        f"finishes {rec['last_term']}, "
        f"cross-registration {x_ic}, "
        f"GE {rec['ge_used']}, "
        f"S3 {rec['s3_cr']}cr, "
        f"S4 {rec['s4_cr']}cr, "
        f"118sum {t_ic}  "
        f"[{rec['config']}]"
    )


def format_detail_lines(rec):
    C = rec["_cat"]
    opt = rec["options"]
    fs_str = " / ".join(
        f"{k.replace('Spring ', 'Sp').replace('Fall ', 'F')}:{v}"
        for k, v in rec["fs_loads"].items()
    )
    ok, no = "✓", "✗"
    lines = [
        (
            f"Schedule #{rec['_id']}  [{rec['config']} / {rec['bucket']}]  |  "
            f"waiver {ok if rec['waiver'] else no}  "
            f"cross-reg {ok if rec['_cross'] else no}  "
            f"118sum {ok if rec['tent_118_summer'] else no}  "
            f"3-sem-phys {ok if rec['phys_b'] else no}"
        ),
        (
            f"Peak: {rec['peak_fs']} cr  |  Excess>12: {rec['excess_over_12']}  |  "
            f"Spread: {rec['spread_ce']}  |  Total: {rec['total_cr']} cr "
            f"(SCCC {rec['transfer_cr']}, SBU {rec['sbu_cr']}, qual@SBU<=Sp2 {rec['sbu_qual']})  |  "
            f"Extra: {', '.join(rec['extra_electives'])}"
        ),
        f"FS loads: {fs_str}  |  ESE 124: {rec['ese124']}  |  Gen-eds used: {rec['ge_used']}"
        + (f" ({', '.join(g[3:] for g in rec['ge_list'])})" if rec["ge_list"] else ""),
        "─" * 100,
        "  Fall 1    [SCCC done] 14 cr: SPN 111, COM 100, WRT 102, MAT 120X, TCE 100",
    ]
    cum = BASE_CREDITS
    ese_cap = opt.get("ese_tsm", 3)
    for t in range(1, len(TERMS)):
        cs = rec["plan"].get(TERMS[t], [])
        if not cs:
            if SEAS[t] in ("Fall", "Spring") or t == 15:
                lines.append(f"  {TERMS[t]:9s} [{PHASE[t]:9s}]  - (free)")
            continue
        tot_t = sum(C[c]["pl"][f"{t}|{l}"][0] for c, l in cs)
        cnt_t = sum(C[c]["pl"][f"{t}|{l}"][1] for c, l in cs if not (t in (6, 7) and C[c]["ese_w"]))
        if t in (6, 7):
            cnt_t += min(ese_cap, sum(C[c]["ese_w"].get(str(t), 0) for c, l in cs))
        cum += tot_t
        lab = {"SCCC": "SCCC", "TSM": "SBU-TSM", "COMPE": "SBU-CompE"}[PHASE[t]]

        def nm(c, l):
            if c.startswith("GE-"):
                return f"opt-GE {c[3:]} ({GE_NAME[c[3:]]}, {'SBU' if l == 'B' else 'SCCC'})"
            tag = " @SBU" if (l == "B" and PHASE[t] == "SCCC") else " @SCCC" if (l == "S" and PHASE[t] != "SCCC") else ""
            return C[c]["label"] + tag + (" *" if C[c]["waste"] else "")

        lines.append(f"  {TERMS[t]:9s} [{lab:9s}] {tot_t:2d} cr ({cnt_t:2d} cnt) cum {cum:3d}: " + ", ".join(nm(c, l) for c, l in cs))
    return lines


def active_filter_pills(flt):
    pills = []
    if flt["waiver"] != "any":
        pills.append(f"W:waiver={'✓' if flt['waiver'] == 'yes' else '✗'}")
    if flt["peak"] is not None:
        pills.append(f"P:peak<={flt['peak']}")
    if flt["cross"] != "any":
        pills.append(f"X:cross={'✓' if flt['cross'] == 'yes' else '✗'}")
    if flt["finish"] != "any":
        pills.append(f"L:{flt['finish']}")
    if flt["ge"] != "any":
        pills.append(f"G:GE={flt['ge']}")
    if flt["s4"] != "any":
        pills.append(f"S:S4={flt['s4']}")
    if flt["s3"] != "any":
        pills.append(f"3:S3={flt['s3']}")
    if flt["tent118"] != "any":
        pills.append(f"T:118sum={'✓' if flt['tent118'] == 'yes' else '✗'}")
    if flt["e124"] != "any":
        pills.append(f"1:124={flt['e124']}")
    if flt["phys"] != "any":
        pills.append(f"Y:phys={flt['phys']}")
    if flt["config"] != "any":
        pills.append(f"C:cfg={flt['config']}")
    if flt["search"].strip():
        pills.append(f"/:{flt['search'].strip()!r}")
    return pills


def export_filtered(recs, flt, out_path):
    pills = ", ".join(active_filter_pills(flt)) or "none"
    with open(out_path, "w") as f:
        f.write(f"Filtered schedules ({len(recs)} matches) | Filters: {pills}\n")
        f.write("=" * 104 + "\n\n")
        for rec in recs:
            for ln in format_detail_lines(rec):
                f.write(ln + "\n")
            f.write("\n")


def _cycle(val, options):
    try:
        return options[(options.index(val) + 1) % len(options)]
    except ValueError:
        return options[0]


def run_tui(all_recs, flt, sort_mode="best", ascii_mode=False):
    locale.setlocale(locale.LC_ALL, "")
    ok_ic, no_ic = icons(ascii_mode)

    def _main(stdscr):
        nonlocal sort_mode
        curses.curs_set(0)
        stdscr.keypad(True)
        has_colors = curses.has_colors()
        if has_colors:
            curses.start_color()
            curses.use_default_colors()
            curses.init_pair(1, curses.COLOR_BLACK, curses.COLOR_CYAN)     # top bar / selected header
            curses.init_pair(2, curses.COLOR_GREEN, -1)                    # ✓ / good
            curses.init_pair(3, curses.COLOR_RED, -1)                      # ✗ / off
            curses.init_pair(4, curses.COLOR_YELLOW, -1)                   # pills / accent
            curses.init_pair(5, curses.COLOR_CYAN, -1)                     # section labels
            curses.init_pair(6, curses.COLOR_BLACK, curses.COLOR_WHITE)    # selected row

        cp = lambda n, attr=0: (curses.color_pair(n) | attr) if has_colors else attr

        filtered = sort_records([r for r in all_recs if matches(r, flt)], sort_mode)
        cursor = 0
        scroll = 0
        show_detail = True
        overlay = None          # None | "filter" | "help"
        filter_idx = 0
        status_msg = ""

        all_cfgs = ["any"] + sorted({cfg for r in all_recs for cfg in r.get("configs", [r["config"]])})
        FILTER_SPEC = [
            ("waiver",  "ESE 300 Waiver",         ["any", "yes", "no"],               lambda v: {"any": "ANY", "yes": f"YES {ok_ic}", "no": f"NO {no_ic}"}[v]),
            ("peak",    "Max Peak FS Credits",    [None, 13, 14, 15],                 lambda v: "ANY" if v is None else f"<= {v} cr"),
            ("cross",   "Cross-Registration",     ["any", "no", "yes"],               lambda v: {"any": "ANY", "no": f"NO {no_ic}", "yes": f"YES {ok_ic}"}[v]),
            ("finish",  "Finish Term",            ["any", "Fall 5", "Spring 4"],      lambda v: "ANY" if v == "any" else v),
            ("ge",      "Optional Gen Eds",       ["any", "0", ">=1", "<=1", "<=2"],  lambda v: "ANY" if v == "any" else v),
            ("s4",      "Summer 4",               ["any", "free", "used"],            lambda v: {"any": "ANY", "free": "Free (0 cr)", "used": "Used"}[v]),
            ("s3",      "Summer 3",               ["any", "free", "<=4", "<=7"],      lambda v: {"any": "ANY", "free": "Free (0 cr)", "<=4": "<= 4 cr", "<=7": "<= 7 cr"}[v]),
            ("tent118", "Tentative Summer 118",   ["any", "no", "yes"],               lambda v: {"any": "ANY", "no": f"Not used {no_ic}", "yes": f"Used {ok_ic}"}[v]),
            ("e124",    "ESE 124 Timing",         ["any", "CompE", "SCCC", "TSM"],    lambda v: "ANY" if v == "any" else v),
            ("phys",    "Physics Sequence",       ["any", "std", "3sem"],             lambda v: {"any": "ANY", "std": "PHY 131/132", "3sem": "PHY 125/126/127"}[v]),
            ("config",  "Config (exact tag)",     all_cfgs,                           lambda v: "ANY" if v == "any" else v),
        ]

        def refilter(keep_msg=False):
            nonlocal filtered, cursor, scroll, status_msg
            filtered = sort_records([r for r in all_recs if matches(r, flt)], sort_mode)
            cursor = min(cursor, max(0, len(filtered) - 1))
            scroll = min(scroll, cursor)
            if not keep_msg:
                status_msg = ""

        def prompt_input(prompt_text, initial=""):
            h, w = stdscr.getmaxyx()
            curses.echo()
            curses.curs_set(1)
            try:
                stdscr.move(h - 1, 0)
                stdscr.clrtoeol()
                stdscr.addstr(h - 1, 0, prompt_text[:w - 2], cp(1, curses.A_BOLD))
                stdscr.refresh()
                raw = stdscr.getstr(h - 1, min(len(prompt_text), w - 2), max(1, w - len(prompt_text) - 2))
                return raw.decode("utf-8", errors="ignore").strip()
            finally:
                curses.noecho()
                curses.curs_set(0)

        def draw_row(y, w, rec, selected):
            base_attr = cp(6, curses.A_BOLD) if selected else 0
            line_x = 0
            prefix = "> " if selected else "  "
            try:
                if selected:
                    stdscr.addstr(y, 0, " " * (w - 1), base_attr)
                parts = [
                    (prefix, base_attr),
                    (f"schedule {rec['_id']} - ", base_attr | (0 if selected else curses.A_BOLD)),
                    ("ese waiver ", base_attr),
                    (ok_ic if rec["waiver"] else no_ic, base_attr if selected else cp(2 if rec["waiver"] else 3, curses.A_BOLD)),
                    (f", peak {rec['peak_fs']} credits, total {rec['total_cr']} credits, finishes {rec['last_term']}, cross-reg ", base_attr),
                    (ok_ic if rec["_cross"] else no_ic, base_attr if selected else cp(4 if rec["_cross"] else 3, curses.A_BOLD)),
                    (f", GE {rec['ge_used']}, S3 {rec['s3_cr']}, S4 {rec['s4_cr']}, 118sum ", base_attr),
                    (ok_ic if rec["tent_118_summer"] else no_ic, base_attr if selected else cp(4 if rec["tent_118_summer"] else 2, curses.A_BOLD)),
                    (f"  [{rec['config']}]", base_attr if selected else cp(5)),
                ]
                for txt, attr in parts:
                    if line_x >= w - 1:
                        break
                    chunk = txt[: w - 1 - line_x]
                    stdscr.addstr(y, line_x, chunk, attr)
                    line_x += len(chunk)
            except curses.error:
                pass

        while True:
            stdscr.erase()
            h, w = stdscr.getmaxyx()
            if h < 10 or w < 40:
                stdscr.addstr(0, 0, "Terminal too small (need >= 40x10). Press q to quit.")
                stdscr.refresh()
                if stdscr.getch() in (ord("q"), 27):
                    break
                continue

            # --- Line 0: top-like title bar ---
            sort_label = dict(SORT_MODES)[sort_mode]
            hdr = f" ESE Transfer Schedule Browser (top-like)  |  {len(filtered)} / {len(all_recs)} matching  |  sort: {sort_label} "
            try:
                stdscr.addstr(0, 0, hdr.ljust(w - 1)[: w - 1], cp(1, curses.A_BOLD))
            except curses.error:
                pass

            # --- Line 1: summary stats ---
            if filtered:
                n_f5 = sum(1 for r in filtered if r["last_term"] == "Fall 5")
                n_sp4 = len(filtered) - n_f5
                pk_min = min(r["peak_fs"] for r in filtered)
                pk_max = max(r["peak_fs"] for r in filtered)
                n_0ge = sum(1 for r in filtered if r["ge_used"] == 0)
                n_wvr = sum(1 for r in filtered if r["waiver"])
                summary = (
                    f" Summary: peak {pk_min}-{pk_max} cr | Fall 5: {n_f5}  Spring 4: {n_sp4} | "
                    f"0-GE: {n_0ge} | Waiver {ok_ic}: {n_wvr}  {no_ic}: {len(filtered) - n_wvr}"
                )
            else:
                summary = " Summary: 0 matching schedules (press 'c' to clear filters)"
            try:
                stdscr.addstr(1, 0, summary[: w - 1], cp(5))
            except curses.error:
                pass

            # --- Line 2: active filters bar ---
            pills = active_filter_pills(flt)
            fbar = " Filters: " + ("  ".join(f"[{p}]" for p in pills) if pills else "NONE (showing all schedules)")
            try:
                stdscr.addstr(2, 0, fbar[: w - 1], cp(4, curses.A_BOLD) if pills else 0)
                stdscr.addstr(3, 0, "─" * (w - 1), cp(5))
            except curses.error:
                pass

            # --- Compute split layout ---
            footer_h = 2
            list_top = 4
            avail_h = h - list_top - footer_h
            if show_detail and filtered and avail_h >= 12:
                detail_h = min(18, max(10, avail_h // 2))
                list_h = avail_h - detail_h - 1
            else:
                detail_h = 0
                list_h = avail_h

            # Keep cursor visible
            if cursor < scroll:
                scroll = cursor
            elif cursor >= scroll + list_h:
                scroll = cursor - list_h + 1
            scroll = max(0, min(scroll, max(0, len(filtered) - list_h)))

            # --- Draw schedule rows ---
            if not filtered:
                try:
                    stdscr.addstr(list_top + 1, 2, "No schedules match the current filters. Press 'c' to clear or 'f' to adjust.", cp(3))
                except curses.error:
                    pass
            else:
                for row_i in range(list_h):
                    idx = scroll + row_i
                    if idx >= len(filtered):
                        break
                    draw_row(list_top + row_i, w, filtered[idx], idx == cursor)

            # --- Draw detail split pane ---
            if detail_h > 0 and filtered:
                dy = list_top + list_h
                rec = filtered[cursor]
                dbar = f"─ Detail: Schedule #{rec['_id']} (Enter/v to hide detail, e to export) "
                try:
                    stdscr.addstr(dy, 0, (dbar + "─" * w)[: w - 1], cp(1))
                except curses.error:
                    pass
                dlines = format_detail_lines(rec)
                for j, ln in enumerate(dlines[: detail_h]):
                    try:
                        stdscr.addstr(dy + 1 + j, 0, ln[: w - 1])
                    except curses.error:
                        pass

            # --- Footer hotkey bars ---
            fy1, fy2 = h - 2, h - 1
            keys_line = " f:Filters  w:Waiver  p:Peak  x:CrossReg  l:Finish  g:GE  s:S4  3:S3  t:118Sum  1:ESE124  o:Sort  /:Search  c:Clear  q:Quit"
            try:
                stdscr.addstr(fy1, 0, keys_line.ljust(w - 1)[: w - 1], cp(1))
                foot = f" {status_msg}" if status_msg else f" Row {cursor + 1 if filtered else 0}/{len(filtered)}  |  Arrows/j/k:move  PgUp/PgDn:page  Enter/v:detail  e:export  ?:help"
                stdscr.addstr(fy2, 0, foot[: w - 1])
            except curses.error:
                pass

            # --- Optional overlays ---
            if overlay == "filter":
                bw = min(62, w - 4)
                bh = len(FILTER_SPEC) + 6
                by = max(1, (h - bh) // 2)
                bx = max(1, (w - bw) // 2)
                for yy in range(by, min(h - 1, by + bh)):
                    try:
                        stdscr.addstr(yy, bx, " " * bw, cp(6) if yy == by else 0)
                    except curses.error:
                        pass
                try:
                    stdscr.addstr(by, bx, " Interactive Filters (Up/Down, Enter/Space/Right to cycle) ".ljust(bw)[:bw], cp(1, curses.A_BOLD))
                    for i, (key, label, opts, fmt_fn) in enumerate(FILTER_SPEC):
                        sel = (i == filter_idx)
                        line = f"  {label:24s} : {fmt_fn(flt[key])}"
                        stdscr.addstr(by + 2 + i, bx + 1, line.ljust(bw - 2)[: bw - 2], cp(6, curses.A_BOLD) if sel else 0)
                    stdscr.addstr(by + bh - 2, bx + 2, "c: Clear all   Esc/f/q: Close", cp(4))
                except curses.error:
                    pass
            elif overlay == "help":
                help_lines = [
                    "Navigation:  Up/Down or j/k, PgUp/PgDn, Home/End (g/G)",
                    "Detail pane: Enter / Space / v to toggle split detail view",
                    "Filter menu: f (interactive popup with all filters)",
                    "Quick filter hotkeys:",
                    "  w  cycle ESE 300 waiver (ANY / YES / NO)",
                    "  p  cycle max peak Fall/Spring credits (ANY / <=13 / <=14 / <=15)",
                    "  x  cycle cross-registration (ANY / NO / YES)",
                    "  l  cycle finish term (ANY / Fall 5 / Spring 4)",
                    "  g  cycle optional gen-eds (ANY / 0 / >=1 / <=1 / <=2)",
                    "  s  cycle Summer 4 (ANY / Free / Used)",
                    "  3  cycle Summer 3 (ANY / Free / <=4 / <=7)",
                    "  t  cycle tentative summer ESE 118 (ANY / Not used / Used)",
                    "  1  cycle ESE 124 timing (ANY / CompE / SCCC / TSM)",
                    "  y  cycle physics sequence (ANY / 131-132 / 125-127)",
                    "  C  cycle exact config tag (uses multi-config 'configs' list)",
                    "  /  search courses, electives, or config names",
                    "  o  cycle sort order   |   c  clear all filters",
                    "  e  export currently filtered schedules to a .txt file",
                    "Press any key to close help.",
                ]
                bw = min(68, w - 4)
                bh = len(help_lines) + 3
                by = max(1, (h - bh) // 2)
                bx = max(1, (w - bw) // 2)
                for yy in range(by, min(h - 1, by + bh)):
                    try:
                        stdscr.addstr(yy, bx, " " * bw)
                    except curses.error:
                        pass
                try:
                    stdscr.addstr(by, bx, " Help ".ljust(bw)[:bw], cp(1, curses.A_BOLD))
                    for i, ln in enumerate(help_lines):
                        stdscr.addstr(by + 2 + i, bx + 2, ln[: bw - 3])
                except curses.error:
                    pass

            stdscr.refresh()
            ch = stdscr.getch()

            if overlay == "help":
                overlay = None
                continue

            if overlay == "filter":
                if ch in (27, ord("f"), ord("q")):
                    overlay = None
                elif ch in (curses.KEY_UP, ord("k")):
                    filter_idx = (filter_idx - 1) % len(FILTER_SPEC)
                elif ch in (curses.KEY_DOWN, ord("j")):
                    filter_idx = (filter_idx + 1) % len(FILTER_SPEC)
                elif ch in (ord("\n"), ord(" "), curses.KEY_RIGHT, ord("l")):
                    key, _lbl, opts, _fmt = FILTER_SPEC[filter_idx]
                    flt[key] = _cycle(flt[key], opts)
                    refilter()
                elif ch in (curses.KEY_LEFT, ord("h")):
                    key, _lbl, opts, _fmt = FILTER_SPEC[filter_idx]
                    flt[key] = _cycle(flt[key], list(reversed(opts)))
                    refilter()
                elif ch == ord("c"):
                    flt.update(default_filters())
                    refilter()
                continue

            # Main view keys
            if ch in (ord("q"), 27):
                break
            elif ch in (ord("?"), ord("h")):
                overlay = "help"
            elif ch == ord("f"):
                overlay = "filter"
            elif ch in (curses.KEY_UP, ord("k")):
                cursor = max(0, cursor - 1)
                status_msg = ""
            elif ch in (curses.KEY_DOWN, ord("j")):
                cursor = min(max(0, len(filtered) - 1), cursor + 1)
                status_msg = ""
            elif ch == curses.KEY_PPAGE:
                cursor = max(0, cursor - max(1, list_h))
            elif ch == curses.KEY_NPAGE:
                cursor = min(max(0, len(filtered) - 1), cursor + max(1, list_h))
            elif ch == curses.KEY_HOME:
                cursor = 0
            elif ch in (curses.KEY_END, ord("G")):
                cursor = max(0, len(filtered) - 1)
            elif ch in (ord("\n"), ord(" "), ord("v")):
                show_detail = not show_detail
            elif ch == ord("w"):
                flt["waiver"] = _cycle(flt["waiver"], ["any", "yes", "no"])
                refilter()
            elif ch == ord("p"):
                flt["peak"] = _cycle(flt["peak"], [None, 13, 14, 15])
                refilter()
            elif ch == ord("x"):
                flt["cross"] = _cycle(flt["cross"], ["any", "no", "yes"])
                refilter()
            elif ch == ord("l"):
                flt["finish"] = _cycle(flt["finish"], ["any", "Fall 5", "Spring 4"])
                refilter()
            elif ch == ord("g"):
                flt["ge"] = _cycle(flt["ge"], ["any", "0", ">=1", "<=1", "<=2"])
                refilter()
            elif ch == ord("s"):
                flt["s4"] = _cycle(flt["s4"], ["any", "free", "used"])
                refilter()
            elif ch == ord("3"):
                flt["s3"] = _cycle(flt["s3"], ["any", "free", "<=4", "<=7"])
                refilter()
            elif ch == ord("t"):
                flt["tent118"] = _cycle(flt["tent118"], ["any", "no", "yes"])
                refilter()
            elif ch == ord("1"):
                flt["e124"] = _cycle(flt["e124"], ["any", "CompE", "SCCC", "TSM"])
                refilter()
            elif ch == ord("y"):
                flt["phys"] = _cycle(flt["phys"], ["any", "std", "3sem"])
                refilter()
            elif ch == ord("C"):
                flt["config"] = _cycle(flt["config"], all_cfgs)
                refilter()
            elif ch == ord("o"):
                sort_keys = [k for k, _ in SORT_MODES]
                sort_mode = _cycle(sort_mode, sort_keys)
                refilter()
            elif ch == ord("c"):
                flt.update(default_filters())
                refilter()
                status_msg = "Cleared all filters."
            elif ch == ord("/"):
                q = prompt_input("Search (blank clears): ")
                flt["search"] = q
                refilter()
            elif ch == ord("e"):
                default_out = "filtered_schedules.txt"
                fname = prompt_input(f"Export {len(filtered)} schedules to [{default_out}]: ") or default_out
                out_p = Path(fname)
                if not out_p.is_absolute():
                    out_p = SCRIPT_DIR / out_p
                export_filtered(filtered, flt, out_p)
                status_msg = f"Exported {len(filtered)} schedules to {out_p.name}"

    curses.wrapper(_main)


def main():
    ap = argparse.ArgumentParser(description="Interactive top-like CLI browser for ESE transfer schedules.")
    ap.add_argument("--data", default=str(DEFAULT_JSON), help="Path to schedules_v4.json")
    ap.add_argument("--waiver", choices=["any", "yes", "no"], default="any")
    ap.add_argument("--peak", type=int, choices=[13, 14, 15], default=None, help="Max peak Fall/Spring credits")
    ap.add_argument("--cross", choices=["any", "yes", "no"], default="any", help="Cross-registration filter")
    ap.add_argument("--finish", choices=["any", "Fall 5", "Spring 4"], default="any")
    ap.add_argument("--ge", choices=["any", "0", ">=1", "<=1", "<=2"], default="any")
    ap.add_argument("--s4-free", action="store_true")
    ap.add_argument("--s3-free", action="store_true")
    ap.add_argument("--no-118-summer", action="store_true")
    ap.add_argument("--e124", choices=["any", "CompE", "SCCC", "TSM"], default="any")
    ap.add_argument("--phys", choices=["any", "std", "3sem"], default="any")
    ap.add_argument("--config", default="any", help="Exact config tag filter (matches configs list)")
    ap.add_argument("--search", default="")
    ap.add_argument("--sort", choices=[k for k, _ in SORT_MODES], default="best")
    ap.add_argument("--ascii", action="store_true", help="Use Y/X instead of checkmark/cross icons")
    ap.add_argument("--list", action="store_true", help="Print matching rows non-interactively and exit")
    ap.add_argument("--limit", type=int, default=25, help="Max rows printed with --list")
    ap.add_argument("--detail", type=int, default=None, help="Print full detail of schedule #N and exit")
    ap.add_argument("--export", default=None, help="Export filtered schedules to a text file and exit")
    args = ap.parse_args()

    all_recs = load_schedules(args.data)
    flt = default_filters()
    flt.update({
        "waiver": args.waiver,
        "peak": args.peak,
        "cross": args.cross,
        "finish": args.finish,
        "ge": args.ge,
        "s4": "free" if args.s4_free else "any",
        "s3": "free" if args.s3_free else "any",
        "tent118": "no" if args.no_118_summer else "any",
        "e124": args.e124,
        "phys": args.phys,
        "config": args.config,
        "search": args.search,
    })

    if args.detail is not None:
        match = next((r for r in all_recs if r["_id"] == args.detail), None)
        if not match:
            print(f"Schedule #{args.detail} not found (1..{len(all_recs)}).", file=sys.stderr)
            sys.exit(1)
        for ln in format_detail_lines(match):
            print(ln)
        return

    filtered = sort_records([r for r in all_recs if matches(r, flt)], args.sort)
    if args.export:
        export_filtered(filtered, flt, Path(args.export))
        print(f"Exported {len(filtered)} schedules to {args.export}")
        return

    if args.list or not sys.stdout.isatty():
        pills = ", ".join(active_filter_pills(flt)) or "none"
        print(f"{len(filtered)} / {len(all_recs)} matching schedules (filters: {pills}, sort: {args.sort})")
        for rec in filtered[: args.limit]:
            print(format_row_plain(rec, ascii_mode=args.ascii))
        if len(filtered) > args.limit:
            print(f"... ({len(filtered) - args.limit} more; pass --limit N or run interactively in a TTY)")
        return

    run_tui(all_recs, flt, sort_mode=args.sort, ascii_mode=args.ascii)


if __name__ == "__main__":
    main()
