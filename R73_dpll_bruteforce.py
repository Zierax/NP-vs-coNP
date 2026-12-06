#!/usr/bin/env python3
"""
R73 evidence script -- reproduces findings F1 and F2 of ALL.md §23.2.

    python R73_dpll_bruteforce.py        # exit 0 iff the defect reproduces

This compares THREE implementations against EXHAUSTIVE BRUTE FORCE:

    brute    the oracle: enumerate every assignment over nvars variables
    legacy   the pre-R73 defective solver, preserved verbatim in
             legacy_psi_dpll_buggy.py
    ref_sat  the repaired solver in ref_sat.py

Ground truth is ALWAYS COMPUTED by brute force.  No expected value is written
down by hand anywhere in this file.  (An earlier draft of this script did
hand-write them, and two of them were wrong -- see §23.11 of ALL.md.  Hand-
written truth is exactly the practice this audit condemns.)

Expected result: `legacy` disagrees with `brute` on roughly 8% of seeded
instances, always in the INCOMPLETE direction (claims UNSAT for a satisfiable
instance); `ref_sat` disagrees on none.
"""

import itertools
import os
import random
import sys
from typing import Dict, List, Optional, Sequence

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from legacy_psi_dpll_buggy import DPLL as LegacyDPLL   # noqa: E402
from ref_sat import DPLL as RefDPLL                    # noqa: E402


def lit_value(bits: int, lit: int) -> bool:
    v = bool((bits >> (abs(lit) - 1)) & 1)
    return v if lit > 0 else (not v)


def brute(clauses: Sequence[Sequence[int]], nvars: int) -> Optional[int]:
    """Oracle. Returns a satisfying assignment, or None if UNSAT."""
    for bits in range(1 << nvars):
        if all(any(lit_value(bits, l) for l in cl) for cl in clauses):
            return bits
    return None


def is_model(model: Optional[Dict[int, bool]],
             clauses: Sequence[Sequence[int]]) -> bool:
    """A returned model must actually satisfy every clause."""
    if model is None:
        return True
    return all(any(model.get(l) is True for l in cl) for cl in clauses)


def fixed_suite() -> List[tuple]:
    """Small hand-picked instances. Truth is computed, not asserted."""
    return [
        ("unit tautology (1 v ~1)",   [[1, -1]],                    1),
        ("(1 v 2)",                  [[1, 2]],                      2),
        ("(1v2)(~1v3)",              [[1, 2], [-1, 3]],             3),
        ("(1v2)(~1v~2)",             [[1, 2], [-1, -2]],            2),
        ("(1v2)(1v~2)",              [[1, 2], [1, -2]],             2),
        ("(1v2)(1v3)(2v3)",          [[1, 2], [1, 3], [2, 3]],     3),
        ("(1v2)(~1v3)(~2v~3)",       [[1, 2], [-1, 3], [-2, -3]],  3),
        ("(1)(~1)",                  [[1], [-1]],                  1),
        ("(1v2)(2v3)(~1v~3)",        [[1, 2], [2, 3], [-1, -3]],   3),
        ("(1v2v3)(~1v4)(~2v4)(~3v4)",[[1, 2, 3], [-1, 4], [-2, 4],
                                     [-3, 4]],                    4),
        ("6-clause chain",           [[1, 2], [3, 4], [-1, 3],
                                     [-2, 4], [-1, -4], [-2, -3]], 4),
        ("7-var D2 witness",         [[-4, 6], [2], [7, -5], [-5, 3],
                                     [-3, 6, -1], [-4, -3, 5], [-4],
                                     [-7, -6, -5], [1, 5], [-7],
                                     [3, 2]],                      7),
    ]


def seeded_suite(seed: int = 4242, n: int = 300) -> List[tuple]:
    rng = random.Random(seed)
    out = []
    for _ in range(n):
        nvars = rng.randint(1, 8)
        ncls = rng.randint(1, 12)
        cls = []
        for _ in range(ncls):
            k = rng.randint(1, min(3, nvars))
            vs = rng.sample(range(1, nvars + 1), k)
            cls.append([v if rng.random() < 0.5 else -v for v in vs])
        out.append((f"seeded#{len(out)}", cls, nvars))
    return out


def run(suite: Sequence[tuple], label: str) -> dict:
    print(f"--- {label} ---")
    print(f"  {'instance':26s} {'oracle':>7s} {'legacy':>7s} {'ref_sat':>8s}  note")
    stats = {"legacy_wrong": 0, "legacy_badmodel": 0, "ref_wrong": 0, "total": 0}
    rows = []
    for name, cls, nv in suite:
        ref_bits = brute(cls, nv)
        truth = "SAT" if ref_bits is not None else "UNSAT"

        leg = LegacyDPLL().solve(cls, list(range(1, nv + 1)))
        leg_bad_model = not is_model(leg, cls)
        leg_s = "SAT" if leg is not None else "UNSAT"

        new = RefDPLL(num_vars=nv).solve(cls)
        new_bad_model = not is_model(new, cls)
        new_s = "SAT" if new is not None else "UNSAT"

        notes = []
        if leg_bad_model:
            stats["legacy_badmodel"] += 1
            notes.append("LEGACY RETURNED A NON-MODEL")
        elif leg_s != truth:
            stats["legacy_wrong"] += 1
            kind = ("INCOMPLETE" if truth == "SAT" else "UNSOUND")
            notes.append(f"legacy {kind}")
        if new_bad_model:
            stats["ref_wrong"] += 1
            notes.append("REF RETURNED A NON-MODEL")
        elif new_s != truth:
            stats["ref_wrong"] += 1
            notes.append("REF WRONG")

        stats["total"] += 1
        rows.append((name, truth, leg_s, new_s, "; ".join(notes)))
        if notes or len(rows) <= 13:
            print(f"  {name[:26]:26s} {truth:>7s} {leg_s:>7s} {new_s:>8s}  "
                  f"{'; '.join(notes)}")

    t = stats["total"]
    print()
    print(f"  instances            : {t}")
    print(f"  legacy wrong verdict : {stats['legacy_wrong']} "
          f"({100.0 * stats['legacy_wrong'] / t:.1f}%)")
    print(f"  legacy non-models    : {stats['legacy_badmodel']}")
    print(f"  ref_sat wrong        : {stats['ref_wrong']}   (must be 0)")
    print()
    return stats


def main() -> int:
    print("=" * 78)
    print("R73 EVIDENCE -- the pre-R73 DPLL defect, reproduced on demand")
    print("=" * 78)
    print()
    print("legacy   = legacy_psi_dpll_buggy.DPLL  (verbatim pre-R73 code)")
    print("ref_sat  = ref_sat.DPLL               (repaired, validated)")
    print("oracle   = exhaustive brute force    (truth always computed)")
    print()

    fixed = run(fixed_suite(), "T1  fixed suite (truth computed)")
    seeded = run(seeded_suite(), "T2  seeded suite, 300 instances")

    print("=" * 78)
    print("VERDICT")
    print("=" * 78)
    reproduced = (seeded["legacy_wrong"] + seeded["legacy_badmodel"]) > 0
    clean = (fixed["ref_wrong"] == 0 and seeded["ref_wrong"] == 0)
    print(f"  defect reproduces on the seeded suite : "
          f"{'YES' if reproduced else 'NO  <-- investigate'}")
    print(f"  ref_sat is exact on both suites       : "
          f"{'YES' if clean else 'NO  <-- investigate'}")
    print()
    if reproduced and clean:
        pct = 100.0 * (seeded["legacy_wrong"] + seeded["legacy_badmodel"]) \
            / seeded["total"]
        print(f"  RESULT: F1/F2 CONFIRMED "
              f"({pct:.1f}% defect rate on {seeded['total']} seeded instances);")
        print("          ref_sat exact. Findings are reproducible from this tree.")
        return 0
    print("  RESULT: EVIDENCE INCOMPLETE -- do not cite F1/F2 until resolved.")
    return 1


if __name__ == "__main__":
    sys.exit(main())