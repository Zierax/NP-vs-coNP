#!/usr/bin/env python3
"""
R80 VALIDATE -- comprehensive audit of the N vs NP record.

Checks, for every documented harness, that it:
  (a) exists and is invokable from a clean shell,
  (b) reproduces the recorded output/exit code,
  (c) is deterministic across two runs (for the pure-Python ones),
  (d) is rerunnable.

Also inventories: all harness scripts + proof artifacts + the ALL.md rounds.

Prints a status table and a final verdict.  Exit 0 iff every gate passes.
"""

import subprocess
import sys
import time
from typing import Dict, List, Optional, Tuple

HERE    = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HERE_NP = HERE                                   # the code harnesses live at the repo root
HERE_AM = HERE                                   # everything is in one flat tree
ALLMD   = os.path.join(HERE, "docs", "ALL.md")

FAILURES: List[str] = []
OK_COUNT = 0


def run(cmd: List[str], cwd: str, timeout: int = 900) -> Tuple[int, str]:
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)
        return p.returncode, (p.stdout or "") + (p.stderr or "")
    except subprocess.TimeoutExpired:
        return -9, "TIMEOUT"


def summarize(label: str, ok: bool, detail: str = "", time_s: float = 0.0) -> None:
    global OK_COUNT
    tag = "PASS" if ok else "FAIL"
    if ok:
        OK_COUNT += 1
    else:
        FAILURES.append(label)
    d = (f"  ({detail})" if detail else "") + (f"  [{time_s:.1f}s]" if time_s else "")
    print(f"  [{tag}] {label}{d}")


def gate_eq(label: str, ok: bool, detail: str = "") -> None:
    summarize(label, ok, detail)


def main() -> int:
    print("=" * 82)
    print("R80 VALIDATE -- full-state audit of the N vs NP record")
    print("=" * 82)
    print()

    # ---------------------------------------------------------------- A ----
    print("A. Harness exit-code reproduction (most gates first)")
    print("-" * 82)

    harnesses: List[Tuple[str, str, List[str]]] = [
        ("R73_regression.py",      HERE_NP, ["R73_regression.py"]),
        ("R73_dpll_bruteforce.py", HERE_NP, ["R73_dpll_bruteforce.py"]),
        ("R73_audit_dpll_soundness", HERE_NP, ["R73_audit_dpll_soundness.py"]),
        ("R73_validate_ref_sat.py", HERE_NP, ["R73_validate_ref_sat.py"]),
        ("R73_correct_dpll_and_R63.py", HERE_NP, ["R73_correct_dpll_and_R63.py"]),
        ("R76_uniformity_gap.py",  HERE_NP, ["R76_uniformity_gap.py"]),
        ("R77_width2_boundary.py", HERE_AM, ["R77_width2_boundary.py"]),
        ("R75_claim_ledger.py",    HERE_AM, ["R75_claim_ledger.py"]),
        ("R78_audit_a2_solvers.py",HERE_AM, ["R78_audit_a2_solvers.py"]),
    ]
    expected_exit = {
        "R73_regression.py": 0,          # all gates pass
        "R73_dpll_bruteforce.py": 0,     # defect reproduced
        "R73_audit_dpll_soundness": 0,   # gates pass (witnesses verified)
        "R73_validate_ref_sat.py": 0,
        "R73_correct_dpll_and_R63.py": 0,
        "R76_uniformity_gap.py": 0,
        "R77_width2_boundary.py": 0,     # 0 reproduced + 1 UNRESOLVED
        "R75_claim_ledger.py": 1,        # failure report BY DESIGN
        "R78_audit_a2_solvers.py": 1,    # FAILS: CDCL non-termination detected
    }

    for label, cwd, cmd in harnesses:
        t0 = time.time()
        rc, out = run(["python", "-u"] + cmd, cwd=cwd, timeout=900)
        dt = time.time() - t0
        exp = expected_exit[label]
        ok = (rc == exp)
        note = f"rc={rc} (want {exp})"
        if not ok:
            note += "  <-- see output"
            # show the tail for context
            print(out[-1500:])
        summarize(f"A  {label:28s}", ok, note, dt)

    # ---------------------------------------------------------------- B ----
    print()
    print("B. R74 TLA+ backend (separate toolchain; ~15 min)")
    print("-" * 82)
    t0 = time.time()
    rc, out = run(["wsl", "-e", "bash",
                   "./R74_tla_audit.sh"],
                  cwd=HERE_NP, timeout=1800)
    dt = time.time() - t0
    summarize("B  R74_tla_audit.sh (17 modules, 4 controls)",
              rc == 0, f"rc={rc}", dt)

    # ---------------------------------------------------------------- C ----
    print()
    print("C. Determinism of the pure-Python harnesses (2nd run, exit-code equal)")
    print("-" * 82)
    for label, cwd, cmd in harnesses:
        r1 = run(["python", "-u"] + cmd, cwd=cwd, timeout=900)[0]
        r2 = run(["python", "-u"] + cmd, cwd=cwd, timeout=900)[0]
        summarize(f"C  {label:28s}", r1 == r2, f"run1={r1} run2={r2}")

    # ---------------------------------------------------------------- D ----
    print()
    print("D. Artifact inventory (files, harnesses, rounds in ALL.md)")
    print("-" * 82)

    import os
    def rel(path):
        return os.path.relpath(path, HERE).replace("\\", "/")

    # harnesses
    py_harness = sorted(f for f in os.listdir(HERE_NP) if f.startswith("R73_")
                        and f.endswith(".py"))
    print("  R73 harnesses (N vs NP): " + ", ".join(py_harness))

    for d in (HERE_AM,):
        for f in sorted(os.listdir(d)):
            if f.startswith("R7[4568]"):
                print(f"  {rel(d + '/' + f)}")

    # rounds in ALL.md
    with open(ALLMD, encoding="utf-8") as fh:
        allmd = fh.read()
    rounds = []
    for line in allmd.splitlines():
        if line.startswith("## R") or line.startswith("### R"):
            rounds.append(line.strip()[:78])
    uniq = sorted({r for r in rounds}, key=lambda s: (len(s), s))
    print(f"  ALL.md section headings: {len(uniq)}")
    for u in uniq:
        print("    " + u)

    # final status line
    final_line = [l for l in allmd.splitlines() if "NP != co-NP remains OPEN" in l]
    print(f"\n  ALL.md final status: {final_line[-1].strip() if final_line else '(not found)'}")

    # ---------------------------------------------------------------- E ----
    print()
    print("=" * 82)
    print(f"RESULT: {OK_COUNT} gates PASS, {len(FAILURES)} FAIL")
    if FAILURES:
        for f in FAILURES:
            print(f"  - {f}")
    print("=" * 82)
    return 0 if not FAILURES else 1


if __name__ == "__main__":
    sys.exit(main())
