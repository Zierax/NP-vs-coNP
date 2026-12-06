#!/usr/bin/env python3
"""
R73 REGRESSION SUITE -- the single command that certifies the R73 repairs.

    python R73_regression.py        # exit 0 iff every gate passes

Gates
  G1  ref_sat.DPLL agrees with exhaustive brute force on ALL 3-CNF instances
      over 3 variables (complete enumeration, 11,522 instances).
  G2  ref_sat.DPLL agrees with brute force on 400 seeded random instances
      over up to 8 variables, and every model returned is a genuine model.
  G3  all four rewired in-repo solvers (psi_explicit, psi_constructor,
      compressed_perm_lb, expansion_theorem) agree with brute force on the
      same seeded suite -- 0 errors required.
  G4  no residual copy of the two original defects anywhere in the round-62..72
      solver sources.
  G5  the psi_2 encoding status is decided by the analytic threshold
      (SAT iff n! <= S) and by a CONSTRUCTED, clause-by-clause verified witness;
      the R72 "UNSAT for all n" table is refuted wherever n! <= S.
  G6  the correct solver reports UNKNOWN (never a wrong verdict) when its
      node budget is exhausted.
  G7  the pre-R73 defect is STILL REPRODUCIBLE from this tree. The four
      solvers were repaired in place and were never committed to git, so the
      original defective implementation survived only in the overwritten
      working tree. G7 fails if the verbatim preservation in
      legacy_psi_dpll_buggy.py is lost or edited into correctness. Without
      this gate, findings F1/F2 would degrade into anecdotes.

Everything here is deterministic: fixed enumeration, fixed seeds.
"""

import itertools
import os
import random
import re
import sys
from typing import Dict, List, Optional, Sequence

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from ref_sat import DPLL, SearchBudgetExceeded  # noqa: E402
from psi_explicit import Lust26Psi  # noqa: E402

REPO_FILES = [
    "psi_explicit.py",
    "psi_constructor.py",
    "compressed_perm_lb.py",
    "expansion_theorem.py",
]

FAILURES: List[str] = []


def gate(name: str, ok: bool, detail: str = "") -> None:
    status = "PASS" if ok else "FAIL"
    print(f"  [{status}] {name}" + (f"  -- {detail}" if detail else ""))
    if not ok:
        FAILURES.append(f"{name}: {detail}")


def lit_value(bits: int, lit: int) -> bool:
    v = bool((bits >> (abs(lit) - 1)) & 1)
    return v if lit > 0 else (not v)


def brute(clauses: Sequence[Sequence[int]], nvars: int) -> Optional[int]:
    for bits in range(1 << nvars):
        if all(any(lit_value(bits, l) for l in cl) for cl in clauses):
            return bits
    return None


def is_model(model: Optional[Dict[int, bool]],
             clauses: Sequence[Sequence[int]]) -> bool:
    if model is None:
        return True
    return all(any(model.get(l) is True for l in cl) for cl in clauses)


# ---------------------------------------------------------------------------

def g1_exhaustive_3cnf() -> int:
    print("G1  exhaustive 3-CNF over 3 variables")
    lits = [1, 2, 3, -1, -2, -3]
    pool: List[List[int]] = []
    for k in range(1, 4):
        for combo in itertools.combinations(lits, k):
            pool.append(list(combo))
    total = errors = 0
    for ncl in range(0, 4):
        for idx in itertools.combinations(range(len(pool)), ncl):
            cls = [pool[i] for i in idx]
            truth = brute(cls, 3)
            res = DPLL(num_vars=3).solve(cls)
            if not is_model(res, cls) or (res is not None) != (truth is not None):
                errors += 1
            total += 1
    gate("G1 ref_sat == brute force on all enumerated instances",
         errors == 0, f"{total} instances, {errors} errors")
    return total


def g2_seeded(seed: int = 20260729, n: int = 400) -> None:
    print("G2  seeded random instances (vars 1..8)")
    rng = random.Random(seed)
    errors = 0
    for _ in range(n):
        nvars = rng.randint(1, 8)
        ncls = rng.randint(1, 14)
        cls = []
        for _ in range(ncls):
            k = rng.randint(1, min(3, nvars))
            vs = rng.sample(range(1, nvars + 1), k)
            cls.append([v if rng.random() < 0.5 else -v for v in vs])
        truth = brute(cls, nvars)
        res = DPLL(num_vars=nvars).solve(cls)
        if not is_model(res, cls) or (res is not None) != (truth is not None):
            errors += 1
    gate("G2 ref_sat == brute force on seeded suite", errors == 0,
         f"{n} instances, {errors} errors")


def g3_rewired_solvers(seed: int = 4242, n: int = 300) -> None:
    print("G3  all in-repo solvers agree with brute force")
    mods = {}
    for mod_name, file_name in (("psi_explicit", "psi_explicit"),
                                ("psi_constructor", "psi_constructor"),
                                ("compressed_perm_lb", "compressed_perm_lb"),
                                ("expansion_theorem", "expansion_theorem")):
        try:
            m = __import__(file_name)
            mods[mod_name] = m.DPLL
        except Exception as exc:
            gate(f"G3 import {mod_name}", False, str(exc))
            return
    rng = random.Random(seed)
    bad = {k: 0 for k in mods}
    for _ in range(n):
        nvars = rng.randint(1, 8)
        ncls = rng.randint(1, 12)
        cls = []
        for _ in range(ncls):
            k = rng.randint(1, min(3, nvars))
            vs = rng.sample(range(1, nvars + 1), k)
            cls.append([v if rng.random() < 0.5 else -v for v in vs])
        truth = brute(cls, nvars)
        for name, Cls in mods.items():
            res = Cls().solve(cls, list(range(1, nvars + 1)))
            if not is_model(res, cls) or (res is not None) != (truth is not None):
                bad[name] += 1
    for name, cnt in bad.items():
        gate(f"G3 {name} == brute force", cnt == 0,
             f"{cnt}/{n} errors" if cnt else f"0/{n} errors")


def strip_literals_and_comments(src: str) -> str:
    """
    Remove comments, string literals and docstrings so that prose describing a
    bug is never mistaken for the bug itself.

    Uses the `tokenize` module, which is exact: it knows the difference
    between code and text, unlike a regex that has to guess.
    """
    import io
    import tokenize

    out: List[str] = []
    try:
        for tok in tokenize.generate_tokens(io.StringIO(src).readline):
            if tok.type in (tokenize.COMMENT, tokenize.STRING):
                continue
            out.append(tok.string)
    except tokenize.TokenError:
        # unterminated string: fall back to the raw source
        return src
    return " ".join(out)


def g4_no_residual_defects() -> None:
    print("G4  no residual copy of the original defects")
    base = os.path.dirname(os.path.abspath(__file__))
    d1 = re.compile(r"val\s*=\s*lit\s*>\s*0")
    found_d1: List[str] = []
    for fn in REPO_FILES:
        path = os.path.join(base, fn)
        if not os.path.exists(path):
            continue
        code = strip_literals_and_comments(
            open(path, encoding="utf-8", errors="replace").read())
        if d1.search(code):
            found_d1.append(fn)
    gate("G4 defect D1 (`val = lit > 0`) absent from code", not found_d1,
         ", ".join(found_d1) if found_d1 else "clean (token-level scan)")

    d2_files: List[str] = []
    for fn in REPO_FILES:
        path = os.path.join(base, fn)
        if not os.path.exists(path):
            continue
        code = strip_literals_and_comments(
            open(path, encoding="utf-8", errors="replace").read())
        if "class DPLL" in code and "_RefDPLL" not in code:
            d2_files.append(fn)
    gate("G4 defect D2 (in-file unsound DPLL) absent", not d2_files,
         ", ".join(d2_files) if d2_files else "all delegate to ref_sat")


def build_witness(n: int, S: int, nvars: int) -> Optional[int]:
    n_sq, n_fact = n * n, 1
    for i in range(2, n + 1):
        n_fact *= i
    perms = list(itertools.permutations(range(n)))

    def b_id(g, j):
        return 1 + g * n_sq + j

    def m_id(g, s):
        return 1 + S * n_sq + g * n_fact + s

    val = {v: 0 for v in range(1, nvars + 1)}
    for g in range(min(S, n_fact)):
        val[m_id(g, g)] = 1
        for i in range(n):
            val[b_id(g, i * n + perms[g][i])] = 1
    for g in range(n_fact, S):
        val[b_id(g, 0)] = 1
    bits = 0
    for v, x in val.items():
        if x:
            bits |= (1 << (v - 1))
    return bits


def g5_psi_encoding() -> None:
    print("G5  psi_2 encoding status vs the R72 table")
    import math
    print(f"    {'n':>3} {'S=n^3':>7} {'n!':>9} {'threshold':>10} {'witness':>9} "
          f"{'R72 said':>9}  verdict")
    refuted = 0
    for n in range(2, 6):
        S = n ** 3
        psi = Lust26Psi(n, S)
        c = psi.psi_exists_circuit()
        sat_expected = math.factorial(n) <= S
        wtxt = "n/a"
        if sat_expected:
            bits = build_witness(n, S, c['variables'])
            ok = bits is not None and all(
                any(lit_value(bits, l) for l in cl) for cl in c['clauses'])
            wtxt = "VERIFIED" if ok else "FAILED"
            if ok:
                refuted += 1
        thresh = "SAT" if sat_expected else "UNSAT"
        verdict = ("R72 REFUTED" if (sat_expected and wtxt == "VERIFIED")
                   else "consistent")
        print(f"    {n:>3} {S:>7} {math.factorial(n):>9} {thresh:>10} {wtxt:>9} "
              f"{'UNSAT':>9}  {verdict}")
    gate("G5 R72 table refuted wherever n! <= S", refuted == 4,
         f"{refuted} rows refuted by verified witness")


def g6_budget_is_honest() -> None:
    print("G6  budget exhaustion yields UNKNOWN, never a wrong verdict")
    # An instance that is trivially UNSAT for a *unit-propagating* search but
    # requires exploring both polarities once propagation is exhausted, so a
    # tiny node budget is genuinely exhausted mid-search.
    n = 8
    cls = [[1, 2], [1, -2], [-1, 3], [-1, -3], [-2, 4], [-2, -4],
           [-3, 4], [-3, -4], [4, 5], [4, -5], [-4, 5], [-4, -5],
           [5, 6], [5, -6], [-5, 6], [-5, -6]]
    truth = brute(cls, n)
    fired = False
    try:
        res = DPLL(num_vars=n, max_nodes=1).solve(cls)
    except SearchBudgetExceeded:
        fired = True
        res = None
    if fired:
        gate("G6 budget exhaustion reported, not guessed", True,
             "SearchBudgetExceeded raised instead of a verdict")
    else:
        correct = (res is not None) == (truth is not None)
        gate("G6 verdict correct when budget sufficed", correct,
             f"correct={correct}")
    # and with an ample budget the verdict must match brute force
    res_full = DPLL(num_vars=n).solve(cls)
    ok = (res_full is not None) == (truth is not None) and is_model(res_full, cls)
    gate("G6 ample-budget verdict matches brute force", ok,
         f"truth={'SAT' if truth is not None else 'UNSAT'}")


def g7_defect_still_reproduces() -> None:
    """
    The R73 findings must remain demonstrable from this tree.

    The pre-R73 defective solver was repaired IN PLACE, and those files were
    never committed to git, so the original implementation survived only in the
    (now overwritten) working tree.  F1/F2 were therefore not reproducible
    until legacy_psi_dpll_buggy.py preserved them verbatim.

    This gate fails if that preservation is ever lost, edited into correctness,
    or silently deleted.
    """
    print("G7  the pre-R73 defect is still reproducible")
    try:
        from legacy_psi_dpll_buggy import DPLL as LegacyDPLL
    except Exception as exc:
        gate("G7 legacy solver importable", False,
             f"legacy_psi_dpll_buggy.py missing or broken: {exc}")
        return

    # D1 marker must be present in the legacy source, at the token level.
    import inspect
    src = strip_literals_and_comments(inspect.getsource(LegacyDPLL))
    d1_present = bool(re.search(r"val\s*=\s*lit\s*>\s*0", src))
    gate("G7 D1 (`val = lit > 0`) present in the preserved legacy solver",
         d1_present,
         "marker found" if d1_present else "marker gone -- defect no longer demonstrable")

    # the defect must actually misfire, and ref_sat must not
    rng = random.Random(4242)
    legacy_wrong = ref_wrong = 0
    total = 120
    for _ in range(total):
        nvars = rng.randint(1, 8)
        ncls = rng.randint(1, 12)
        cls = []
        for _ in range(ncls):
            k = rng.randint(1, min(3, nvars))
            vs = rng.sample(range(1, nvars + 1), k)
            cls.append([v if rng.random() < 0.5 else -v for v in vs])
        truth = brute(cls, nvars)
        leg = LegacyDPLL().solve(cls, list(range(1, nvars + 1)))
        new = DPLL(num_vars=nvars).solve(cls)
        if (leg is not None) != (truth is not None):
            legacy_wrong += 1
        if (new is not None) != (truth is not None) or not is_model(new, cls):
            ref_wrong += 1
    gate("G7 legacy solver demonstrably misfires", legacy_wrong > 0,
         f"{legacy_wrong}/{total} wrong")
    gate("G7 ref_sat still exact on the same instances", ref_wrong == 0,
         f"{ref_wrong}/{total} wrong" if ref_wrong else f"0/{total} wrong")


def main() -> int:
    print("=" * 78)
    print("R73 REGRESSION SUITE")
    print("=" * 78)
    print()
    total = g1_exhaustive_3cnf()
    print()
    g2_seeded()
    print()
    g3_rewired_solvers()
    print()
    g4_no_residual_defects()
    print()
    g5_psi_encoding()
    print()
    g6_budget_is_honest()
    print()
    g7_defect_still_reproduces()
    print()
    print("=" * 78)
    if FAILURES:
        print(f"RESULT: {len(FAILURES)} GATE(S) FAILED")
        for f in FAILURES:
            print(f"  - {f}")
        print("=" * 78)
        return 1
    print("RESULT: ALL GATES PASS  (enumerated instances: %d)" % total)
    print("=" * 78)
    return 0


if __name__ == "__main__":
    sys.exit(main())
