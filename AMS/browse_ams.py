#!/usr/bin/env python3
"""
Interactive top-like CLI browser for AMS CompE schedules (Summer 2 -> Fall 5).

Zero external dependencies (pure Python stdlib + curses).
NOTE: `peak` strictly measures the scheduled Fall/Spring semesters (Fall 3 .. Fall 5),
      NOT the fixed pre-Summer-2 history (Fall 1 .. Spring 2).

Usage:
    python3 browse_ams.py                           # launch interactive TUI
    python3 browse_ams.py --ese124 done --no-summers
    python3 browse_ams.py --peak 18 --list --limit 10
    python3 browse_ams.py --detail 1
"""
import argparse
import curses
import json
import locale
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_JSON = SCRIPT_DIR / "results" / "ams_schedules.json"

SCHED_TERMS = ["Summer 2", "Fall 3", "Spring 3", "Summer 3", "Fall 4", "Spring 4", "Summer 4", "Fall 5"]


def load_data(json_path=DEFAULT_JSON):
    raw = json.loads(Path(json_path).read_text())
    credits = raw["credits"]
    fixed_history = raw["fixed_history"]
    records = []
    for i, r in enumerate(raw["schedules"], 1):
        plan = r["plan"]
        course_tokens = " ".join(c for tn in SCHED_TERMS for c in plan.get(tn, []))
        rec = dict(r)
        rec["_id"] = i
        rec["_haystack"] = (
            f"{r['config']} {r['bucket']} {r['last_term']} "
            f"{'124done' if r['ese124_done'] else '124sched'} "
            f"{'waiver' if r['waiver'] else 'nowaiver'} "
            f"{'nosummer' if r['summer_cr'] == 0 else ''} "
            f"{' '.join(r.get('extra_electives', []))} {course_tokens}"
        ).lower()
        records.append(rec)
    return fixed_history, credits, records


def default_filters():
    return {
        "ese124": "any",     # any | done | sched
        "peak": None,        # None | 12..19
        "waiver": "any",     # any | yes | no
        "summers": "any",    # any | none | s3s4free | s4free
        "s2": "any",         # any | free | <=4 | <=7
        "s3": "any",         # any | free | <=4 | <=7
        "tent118": "any",    # any | no | yes
        "search": "",
    }


def matches(rec, flt):
    if flt["ese124"] == "done" and not rec["ese124_done"]:
        return False
    if flt["ese124"] == "sched" and rec["ese124_done"]:
        return False
    if flt["peak"] is not None and rec["peak_fs"] > flt["peak"]:
        return False
    if flt["waiver"] == "yes" and not rec["waiver"]:
        return False
    if flt["waiver"] == "no" and rec["waiver"]:
        return False
    if flt["summers"] == "none" and rec["summer_cr"] != 0:
        return False
    if flt["summers"] == "s3s4free" and (rec["s3_cr"] != 0 or rec["s4_cr"] != 0):
        return False
    if flt["summers"] == "s4free" and rec["s4_cr"] != 0:
        return False
    if flt["s2"] == "free" and rec["s2_cr"] != 0:
        return False
    if flt["s2"] == "<=4" and rec["s2_cr"] > 4:
        return False
    if flt["s2"] == "<=7" and rec["s2_cr"] > 7:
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
    q = flt["search"].strip().lower()
    if q:
        for tok in q.split():
            if tok not in rec["_haystack"]:
                return False
    return True


SORT_MODES = [
    ("best",    "Best overall"),
    ("excess",  "Closest to 12 cr"),
    ("summers", "Lightest summers"),
    ("peak",    "Lowest peak (F3-F5)"),
    ("total",   "Lowest total cr"),
    ("ese124",  "ESE 124 done first"),
    ("config",  "Config name"),
]


def sort_records(recs, mode):
    if mode == "best":
        return sorted(recs, key=lambda r: r["_id"])
    if mode == "excess":
        return sorted(recs, key=lambda r: (r["excess_over_12"], r["peak_fs"], r["summer_cr"], r["_id"]))
    if mode == "summers":
        return sorted(recs, key=lambda r: (r["summer_cr"], r["excess_over_12"], r["peak_fs"], r["_id"]))
    if mode == "peak":
        return sorted(recs, key=lambda r: (r["peak_fs"], r["excess_over_12"], r["_id"]))
    if mode == "total":
        return sorted(recs, key=lambda r: (r["total_cr"], r["peak_fs"], r["_id"]))
    if mode == "ese124":
        return sorted(recs, key=lambda r: (0 if r["ese124_done"] else 1, r["excess_over_12"], r["_id"]))
    if mode == "config":
        return sorted(recs, key=lambda r: (r["config"], r["excess_over_12"], r["_id"]))
    return list(recs)


def icons(ascii_mode=False):
    return ("Y", "X") if ascii_mode else ("✓", "✗")


def format_row_plain(rec, ascii_mode=False):
    ok, no = icons(ascii_mode)
    w_ic = ok if rec["waiver"] else no
    e_ic = ok if rec["ese124_done"] else no
    t_ic = ok if rec["tent_118_summer"] else no
    return (
        f"schedule {rec['_id']} - "
        f"ese waiver {w_ic}, "
        f"peak {rec['peak_fs']} credits, "
        f"total {rec['total_cr']} credits, "
        f"finishes {rec['last_term']}, "
        f"ESE 124 done {e_ic}, "
        f"S2:{rec['s2_cr']} S3:{rec['s3_cr']} S4:{rec['s4_cr']}, "
        f"118sum {t_ic}  "
        f"[{rec['config']}]"
    )


def format_detail_lines(rec, fixed_history, credits):
    ok, no = "✓", "✗"
    fs_str = " / ".join(f"{k.replace('Spring ', 'Sp').replace('Fall ', 'F')}:{v}" for k, v in rec["fs_loads"].items())
    lines = [
        (
            f"Schedule #{rec['_id']}  [{rec['config']} / {rec['bucket']}]  |  "
            f"waiver {ok if rec['waiver'] else no}  "
            f"ESE 124 done {ok if rec['ese124_done'] else no} ({rec['ese124_term']})  "
            f"118sum {ok if rec['tent_118_summer'] else no}"
        ),
        (
            f"Peak (F3..F5 only): {rec['peak_fs']} cr  |  Excess>12: {rec['excess_over_12']}  |  "
            f"Spread: {rec['spread_fs']}  |  Total: {rec['total_cr']} cr ({rec['start_cr']} pre + {rec['sched_cr']} sched)  |  "
            f"Extra: {', '.join(rec['extra_electives'])}"
        ),
        f"Scheduled FS loads: {fs_str}  |  Summers: S2={rec['s2_cr']} S3={rec['s3_cr']} S4={rec['s4_cr']}",
        "─" * 100,
        "  [Fixed pre-Summer-2 history — NOT validated, excluded from peak]",
    ]
    cum = 0
    for tn, cr, cs in fixed_history:
        cum += cr
        lines.append(f"    {tn:8s} [fixed] {cr:2d} cr cum {cum:3d}: {', '.join(cs)}")
    if rec["ese124_done"]:
        cum += 4
        lines.append(f"    (ESE 124 marked complete: +4 cr -> {cum} cr prior to Summer 2)")
    lines.append("  [Scheduled Summer 2 .. Fall 5 — CompE rules apply]")
    for tn in SCHED_TERMS:
        cs = rec["plan"][tn]
        if not cs:
            lines.append(f"    {tn:8s} [CompE]  - (free)")
            continue
        tot_t = sum(credits[c] for c in cs)
        cum += tot_t
        lines.append(f"    {tn:8s} [CompE] {tot_t:2d} cr cum {cum:3d}: {', '.join(cs)}")
    return lines


def active_filter_pills(flt):
    pills = []
    if flt["ese124"] != "any":
        pills.append(f"E:124={'DONE' if flt['ese124'] == 'done' else 'sched'}")
    if flt["peak"] is not None:
        pills.append(f"P:peak(F3-F5)<={flt['peak']}")
    if flt["waiver"] != "any":
        pills.append(f"W:waiver={'✓' if flt['waiver'] == 'yes' else '✗'}")
    if flt["summers"] != "any":
        pills.append(f"S:sum={flt['summers']}")
    if flt["s2"] != "any":
        pills.append(f"2:S2={flt['s2']}")
    if flt["s3"] != "any":
        pills.append(f"3:S3={flt['s3']}")
    if flt["tent118"] != "any":
        pills.append(f"T:118sum={'✓' if flt['tent118'] == 'yes' else '✗'}")
    if flt["search"].strip():
        pills.append(f"/:{flt['search'].strip()!r}")
    return pills


def export_filtered(recs, flt, fixed_history, credits, out_path):
    pills = ", ".join(active_filter_pills(flt)) or "none"
    with open(out_path, "w") as f:
        f.write(f"AMS Filtered Schedules ({len(recs)} matches) | Filters: {pills}\n")
        f.write("Peak credits strictly covers scheduled Fall 3 .. Fall 5 semesters.\n")
        f.write("=" * 104 + "\n\n")
        for rec in recs:
            for ln in format_detail_lines(rec, fixed_history, credits):
                f.write(ln + "\n")
            f.write("\n")


def _cycle(val, opts):
    try:
        return opts[(opts.index(val) + 1) % len(opts)]
    except ValueError:
        return opts[0]


def run_tui(fixed_history, credits, all_recs, flt, sort_mode="best", ascii_mode=False):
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
            curses.init_pair(1, curses.COLOR_BLACK, curses.COLOR_CYAN)
            curses.init_pair(2, curses.COLOR_GREEN, -1)
            curses.init_pair(3, curses.COLOR_RED, -1)
            curses.init_pair(4, curses.COLOR_YELLOW, -1)
            curses.init_pair(5, curses.COLOR_CYAN, -1)
            curses.init_pair(6, curses.COLOR_BLACK, curses.COLOR_WHITE)
        cp = lambda n, attr=0: (curses.color_pair(n) | attr) if has_colors else attr

        filtered = sort_records([r for r in all_recs if matches(r, flt)], sort_mode)
        cursor = 0
        scroll = 0
        show_detail = True
        overlay = None
        filter_idx = 0
        status_msg = ""

        FILTER_SPEC = [
            ("ese124",  "ESE 124 Completed",      ["any", "done", "sched"],           lambda v: {"any": "ANY", "done": f"DONE {ok_ic}", "sched": f"Scheduled {no_ic}"}[v]),
            ("peak",    "Max Peak FS (F3..F5)",   [None, 12, 13, 14, 15, 16, 17, 18, 19], lambda v: "ANY" if v is None else f"<= {v} cr"),
            ("waiver",  "ESE 300 Waiver",         ["any", "yes", "no"],               lambda v: {"any": "ANY", "yes": f"YES {ok_ic}", "no": f"NO {no_ic}"}[v]),
            ("summers", "Summer Policy",          ["any", "none", "s3s4free", "s4free"], lambda v: {"any": "ANY", "none": "NO summers", "s3s4free": "S3 & S4 free", "s4free": "S4 free"}[v]),
            ("s2",      "Summer 2 Limit",         ["any", "free", "<=4", "<=7"],      lambda v: "ANY" if v == "any" else v),
            ("s3",      "Summer 3 Limit",         ["any", "free", "<=4", "<=7"],      lambda v: "ANY" if v == "any" else v),
            ("tent118", "Tentative Summer 118",   ["any", "no", "yes"],               lambda v: {"any": "ANY", "no": f"Not used {no_ic}", "yes": f"Used {ok_ic}"}[v]),
        ]

        def refilter():
            nonlocal filtered, cursor, scroll, status_msg
            filtered = sort_records([r for r in all_recs if matches(r, flt)], sort_mode)
            cursor = min(cursor, max(0, len(filtered) - 1))
            scroll = min(scroll, cursor)
            status_msg = ""

        def prompt_input(prompt_text):
            h, w = stdscr.getmaxyx()
            curses.echo()
            curses.curs_set(1)
            try:
                stdscr.move(h - 1, 0)
                stdscr.clrtoeol()
                stdscr.addstr(h - 1, 0, prompt_text[: w - 2], cp(1, curses.A_BOLD))
                stdscr.refresh()
                raw = stdscr.getstr(h - 1, min(len(prompt_text), w - 2), max(1, w - len(prompt_text) - 2))
                return raw.decode("utf-8", errors="ignore").strip()
            finally:
                curses.noecho()
                curses.curs_set(0)

        def draw_row(y, w, rec, selected):
            base_attr = cp(6, curses.A_BOLD) if selected else 0
            x = 0
            parts = [
                ("> " if selected else "  ", base_attr),
                (f"schedule {rec['_id']} - ", base_attr | (0 if selected else curses.A_BOLD)),
                ("ese waiver ", base_attr),
                (ok_ic if rec["waiver"] else no_ic, base_attr if selected else cp(2 if rec["waiver"] else 3, curses.A_BOLD)),
                (f", peak {rec['peak_fs']} cr (F3-F5), total {rec['total_cr']} cr, finishes {rec['last_term']}, 124 done ", base_attr),
                (ok_ic if rec["ese124_done"] else no_ic, base_attr if selected else cp(2 if rec["ese124_done"] else 3, curses.A_BOLD)),
                (f", S2:{rec['s2_cr']} S3:{rec['s3_cr']} S4:{rec['s4_cr']}, 118s ", base_attr),
                (ok_ic if rec["tent_118_summer"] else no_ic, base_attr if selected else cp(4 if rec["tent_118_summer"] else 2, curses.A_BOLD)),
                (f"  [{rec['config']}]", base_attr if selected else cp(5)),
            ]
            try:
                if selected:
                    stdscr.addstr(y, 0, " " * (w - 1), base_attr)
                for txt, attr in parts:
                    if x >= w - 1:
                        break
                    chunk = txt[: w - 1 - x]
                    stdscr.addstr(y, x, chunk, attr)
                    x += len(chunk)
            except curses.error:
                pass

        while True:
            stdscr.erase()
            h, w = stdscr.getmaxyx()
            if h < 10 or w < 40:
                stdscr.addstr(0, 0, "Terminal too small (need >= 40x10). Press q.")
                stdscr.refresh()
                if stdscr.getch() in (ord("q"), 27):
                    break
                continue

            sort_label = dict(SORT_MODES)[sort_mode]
            hdr = f" AMS CompE Schedule Browser (Summer 2..Fall 5)  |  {len(filtered)} / {len(all_recs)} matching  |  sort: {sort_label} "
            try:
                stdscr.addstr(0, 0, hdr.ljust(w - 1)[: w - 1], cp(1, curses.A_BOLD))
            except curses.error:
                pass

            if filtered:
                n_124 = sum(1 for r in filtered if r["ese124_done"])
                n_ns = sum(1 for r in filtered if r["summer_cr"] == 0)
                pk_lo = min(r["peak_fs"] for r in filtered)
                pk_hi = max(r["peak_fs"] for r in filtered)
                ex_lo = min(r["excess_over_12"] for r in filtered)
                summary = (
                    f" Peak(F3..F5): {pk_lo}-{pk_hi} cr (min excess>12: {ex_lo}) | "
                    f"ESE 124 done: {n_124}  sched: {len(filtered) - n_124} | Zero-summer: {n_ns}"
                )
            else:
                summary = " 0 matching schedules (press 'c' to clear filters)"
            try:
                stdscr.addstr(1, 0, summary[: w - 1], cp(5))
            except curses.error:
                pass

            pills = active_filter_pills(flt)
            fbar = " Filters: " + ("  ".join(f"[{p}]" for p in pills) if pills else "NONE (showing all schedules)")
            try:
                stdscr.addstr(2, 0, fbar[: w - 1], cp(4, curses.A_BOLD) if pills else 0)
                stdscr.addstr(3, 0, "─" * (w - 1), cp(5))
            except curses.error:
                pass

            footer_h = 2
            list_top = 4
            avail_h = h - list_top - footer_h
            if show_detail and filtered and avail_h >= 12:
                detail_h = min(20, max(12, avail_h // 2))
                list_h = avail_h - detail_h - 1
            else:
                detail_h = 0
                list_h = avail_h

            if cursor < scroll:
                scroll = cursor
            elif cursor >= scroll + list_h:
                scroll = cursor - list_h + 1
            scroll = max(0, min(scroll, max(0, len(filtered) - list_h)))

            if not filtered:
                try:
                    stdscr.addstr(list_top + 1, 2, "No matching schedules. Press 'c' to clear filters or 'f' to adjust.", cp(3))
                except curses.error:
                    pass
            else:
                for row_i in range(list_h):
                    idx = scroll + row_i
                    if idx >= len(filtered):
                        break
                    draw_row(list_top + row_i, w, filtered[idx], idx == cursor)

            if detail_h > 0 and filtered:
                dy = list_top + list_h
                rec = filtered[cursor]
                dbar = f"─ Detail: Schedule #{rec['_id']} (Enter/v toggle detail, x export) "
                try:
                    stdscr.addstr(dy, 0, (dbar + "─" * w)[: w - 1], cp(1))
                except curses.error:
                    pass
                for j, ln in enumerate(format_detail_lines(rec, fixed_history, credits)[: detail_h]):
                    try:
                        stdscr.addstr(dy + 1 + j, 0, ln[: w - 1])
                    except curses.error:
                        pass

            keys_line = " f:Filters  e:ESE124  p:Peak(F3-F5)  w:Waiver  s:Summers  2:S2  3:S3  t:118Sum  o:Sort  /:Search  c:Clear  q:Quit"
            try:
                stdscr.addstr(h - 2, 0, keys_line.ljust(w - 1)[: w - 1], cp(1))
                foot = f" {status_msg}" if status_msg else f" Row {cursor + 1 if filtered else 0}/{len(filtered)} | Arrows/j/k:move PgUp/PgDn:page Enter/v:detail x:export ?:help"
                stdscr.addstr(h - 1, 0, foot[: w - 1])
            except curses.error:
                pass

            if overlay == "filter":
                bw = min(60, w - 4)
                bh = len(FILTER_SPEC) + 6
                by = max(1, (h - bh) // 2)
                bx = max(1, (w - bw) // 2)
                for yy in range(by, min(h - 1, by + bh)):
                    try:
                        stdscr.addstr(yy, bx, " " * bw, cp(6) if yy == by else 0)
                    except curses.error:
                        pass
                try:
                    stdscr.addstr(by, bx, " Interactive Filters (Up/Down, Enter/Space to cycle) ".ljust(bw)[:bw], cp(1, curses.A_BOLD))
                    for i, (key, label, _opts, fmt_fn) in enumerate(FILTER_SPEC):
                        sel = (i == filter_idx)
                        ln = f"  {label:22s} : {fmt_fn(flt[key])}"
                        stdscr.addstr(by + 2 + i, bx + 1, ln.ljust(bw - 2)[: bw - 2], cp(6, curses.A_BOLD) if sel else 0)
                    stdscr.addstr(by + bh - 2, bx + 2, "c: Clear all   Esc/f/q: Close", cp(4))
                except curses.error:
                    pass
            elif overlay == "help":
                hl = [
                    "Navigation: Up/Down or j/k, PgUp/PgDn, Home/End (G)",
                    "Detail pane: Enter / Space / v to toggle split detail",
                    "Peak credits: ALWAYS computed over Fall 3..Fall 5 only.",
                    "Hotkeys:",
                    "  f  open interactive filter popup",
                    "  e  cycle ESE 124 (ANY / DONE / Scheduled)",
                    "  p  cycle max peak Fall/Spring credits (ANY / <=12..<=19)",
                    "  w  cycle ESE 300 waiver (ANY / YES / NO)",
                    "  s  cycle summers (ANY / NO summers / S3&S4 free / S4 free)",
                    "  2  cycle Summer 2 limit | 3  cycle Summer 3 limit",
                    "  t  cycle tentative summer ESE 118",
                    "  o  cycle sort order | /  search | c  clear | x  export",
                    "Press any key to close.",
                ]
                bw = min(66, w - 4)
                bh = len(hl) + 3
                by = max(1, (h - bh) // 2)
                bx = max(1, (w - bw) // 2)
                for yy in range(by, min(h - 1, by + bh)):
                    try:
                        stdscr.addstr(yy, bx, " " * bw)
                    except curses.error:
                        pass
                try:
                    stdscr.addstr(by, bx, " Help ".ljust(bw)[:bw], cp(1, curses.A_BOLD))
                    for i, ln in enumerate(hl):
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
                    key, _l, opts, _f = FILTER_SPEC[filter_idx]
                    flt[key] = _cycle(flt[key], opts)
                    refilter()
                elif ch in (curses.KEY_LEFT, ord("h")):
                    key, _l, opts, _f = FILTER_SPEC[filter_idx]
                    flt[key] = _cycle(flt[key], list(reversed(opts)))
                    refilter()
                elif ch == ord("c"):
                    flt.update(default_filters())
                    refilter()
                continue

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
            elif ch in (ord("e"), ord("1")):
                flt["ese124"] = _cycle(flt["ese124"], ["any", "done", "sched"])
                refilter()
            elif ch == ord("p"):
                flt["peak"] = _cycle(flt["peak"], [None, 12, 13, 14, 15, 16, 17, 18, 19])
                refilter()
            elif ch == ord("w"):
                flt["waiver"] = _cycle(flt["waiver"], ["any", "yes", "no"])
                refilter()
            elif ch == ord("s"):
                flt["summers"] = _cycle(flt["summers"], ["any", "none", "s3s4free", "s4free"])
                refilter()
            elif ch == ord("2"):
                flt["s2"] = _cycle(flt["s2"], ["any", "free", "<=4", "<=7"])
                refilter()
            elif ch == ord("3"):
                flt["s3"] = _cycle(flt["s3"], ["any", "free", "<=4", "<=7"])
                refilter()
            elif ch == ord("t"):
                flt["tent118"] = _cycle(flt["tent118"], ["any", "no", "yes"])
                refilter()
            elif ch == ord("o"):
                sort_mode = _cycle(sort_mode, [k for k, _ in SORT_MODES])
                refilter()
            elif ch == ord("c"):
                flt.update(default_filters())
                refilter()
                status_msg = "Cleared all filters."
            elif ch == ord("/"):
                flt["search"] = prompt_input("Search (blank clears): ")
                refilter()
            elif ch == ord("x"):
                default_out = "ams_filtered_schedules.txt"
                fname = prompt_input(f"Export {len(filtered)} schedules to [{default_out}]: ") or default_out
                out_p = Path(fname) if Path(fname).is_absolute() else (SCRIPT_DIR / fname)
                export_filtered(filtered, flt, fixed_history, credits, out_p)
                status_msg = f"Exported {len(filtered)} schedules to {out_p.name}"

    curses.wrapper(_main)


def main():
    ap = argparse.ArgumentParser(description="Interactive top-like CLI browser for AMS CompE schedules.")
    ap.add_argument("--data", default=str(DEFAULT_JSON))
    ap.add_argument("--ese124", choices=["any", "done", "sched"], default="any")
    ap.add_argument("--peak", type=int, default=None, help="Max peak Fall/Spring credits over Fall 3..Fall 5 ONLY")
    ap.add_argument("--waiver", choices=["any", "yes", "no"], default="any")
    ap.add_argument("--no-summers", action="store_true")
    ap.add_argument("--s3s4-free", action="store_true")
    ap.add_argument("--s4-free", action="store_true")
    ap.add_argument("--s2", choices=["any", "free", "<=4", "<=7"], default="any")
    ap.add_argument("--s3", choices=["any", "free", "<=4", "<=7"], default="any")
    ap.add_argument("--no-118-summer", action="store_true")
    ap.add_argument("--search", default="")
    ap.add_argument("--sort", choices=[k for k, _ in SORT_MODES], default="best")
    ap.add_argument("--ascii", action="store_true")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--limit", type=int, default=25)
    ap.add_argument("--detail", type=int, default=None)
    ap.add_argument("--export", default=None)
    args = ap.parse_args()

    fixed_history, credits, all_recs = load_data(args.data)
    flt = default_filters()
    flt.update({
        "ese124": args.ese124,
        "peak": args.peak,
        "waiver": args.waiver,
        "summers": "none" if args.no_summers else ("s3s4free" if args.s3s4_free else ("s4free" if args.s4_free else "any")),
        "s2": args.s2,
        "s3": args.s3,
        "tent118": "no" if args.no_118_summer else "any",
        "search": args.search,
    })

    if args.detail is not None:
        rec = next((r for r in all_recs if r["_id"] == args.detail), None)
        if not rec:
            print(f"Schedule #{args.detail} not found (1..{len(all_recs)}).", file=sys.stderr)
            sys.exit(1)
        for ln in format_detail_lines(rec, fixed_history, credits):
            print(ln)
        return

    filtered = sort_records([r for r in all_recs if matches(r, flt)], args.sort)
    if args.export:
        export_filtered(filtered, flt, fixed_history, credits, Path(args.export))
        print(f"Exported {len(filtered)} schedules to {args.export}")
        return

    if args.list or not sys.stdout.isatty():
        pills = ", ".join(active_filter_pills(flt)) or "none"
        print(f"{len(filtered)} / {len(all_recs)} matching AMS schedules (filters: {pills}, sort: {args.sort}; peak=F3..F5 only)")
        for rec in filtered[: args.limit]:
            print(format_row_plain(rec, ascii_mode=args.ascii))
        if len(filtered) > args.limit:
            print(f"... ({len(filtered) - args.limit} more; pass --limit N or run interactively in a TTY)")
        return

    run_tui(fixed_history, credits, all_recs, flt, sort_mode=args.sort, ascii_mode=args.ascii)


if __name__ == "__main__":
    main()
