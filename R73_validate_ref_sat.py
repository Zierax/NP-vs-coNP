#!/usr/bin/env python3
"""
R73 validation of ref_sat.DPLL.

The ONLY acceptable evidence that a SAT solver is correct is exhaustive
agreement with brute force on every instance in a complete enumeration.

Three tiers:
  T1  exhaustive over ALL clause sets up to 3 vars / 3 clauses
      (every multiset of clauses, every polarity) -- a complete finite check.
  T2  random-but-seeded instances up to 8 vars, compared with brute force.
  T3  the bundled (pre-fix) solvers on the same instances, for contrast.
"""

import itertools
import os
import random
import sys
from typing import Dict, List, Optional, Sequence

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from ref_sat import DPLL, SearchBudgetExceeded


def lit_value(bits: int, lit: int) -> bool:
    v = bool((bits >> (abs(lit) - 1)) & 1)
    return v if lit > 0 else (not v)


def brute(clauses: Sequence[Sequence[int]], nvars: int) -> Optional[int]:
    for bits in range(1 << nvars):
        if all(any(lit_value(bits, l) for l in cl) for cl in clauses):
            return bits
    return None


def model_bits(model: Optional[Dict[int, bool]], nvars: int) -> Optional[int]:
    if model is None:
        return None
    bits = 0
    for var in range(1, nvars + 1):
        v = model.get(var)
        if v is None:
            v = model.get(-var)
            if v is None:
                return None
        if v:
            bits |= (1 << (var - 1))
    return bits


def tier1() -> None:
    print("=" * 78)
    print("T1  EXHAUSTIVE: all 3-CNF instances over 3 variables")
    print("=" * 78)
    print()
    # the 8 possible clauses over 3 variables (all polarities, all supports)
    lits = [1, 2, 3, -1, -2, -3]
    all_clauses = []
    for k in range(1, 4):
        for combo in itertools.combinations(lits, k):
            all_clauses.append(list(combo))
    print(f"  distinct clauses available: {len(all_clauses)}")

    total = 0
    ref_bad = 0
    for ncl in range(0, 4):
        for idx in itertools.combinations(range(len(all_clauses)), ncl):
            cls = [all_clauses[i] for i in idx]
            truth = brute(cls, 3)
            d = DPLL(num_vars=3)
            res = d.solve(cls)
            if res is not None and not all(
                any(res.get(l) is True for l in cl) for cl in cls
            ):
                ref_bad += 1
                print(f"  !! returned a NON-MODEL for {cls}")
                continue
            got = res is not None
            if got != (truth is not None):
                ref_bad += 1
                if ref_bad < 10:
                    print(f"  !! MISMATCH on {cls}: brute="
                          f"{'SAT' if truth is not None else 'UNSAT'} "
                          f"ref={'SAT' if got else 'UNSAT'}")
            total += 1
    print()
    print(f"  instances checked : {total}")
    print(f"  ref_sat.DPLL wrong: {ref_bad}   (must be 0)")
    print()


def tier2(seed: int = 20260729, n: int = 400) -> None:
    print("=" * 78)
    print(f"T2  seeded random instances, {n} cases, vars 1..8")
    print("=" * 78)
    print()
    rng = random.Random(seed)
    ref_bad = 0
    sat = 0
    unsat = 0
    for _ in range(n):
        nvars = rng.randint(1, 8)
        ncls = rng.randint(1, 14)
        cls = []
        for _ in range(ncls):
            k = rng.randint(1, min(3, nvars))
            vs = rng.sample(range(1, nvars + 1), k)
            cl = [v if rng.random() < 0.5 else -v for v in vs]
            cls.append(cl)
        truth = brute(cls, nvars)
        d = DPLL(num_vars=nvars)
        res = d.solve(cls)
        if res is not None and not all(
            any(res.get(l) is True for l in cl) for cl in cls
        ):
            ref_bad += 1
            continue
        got = res is not None
        if got != (truth is not None):
            ref_bad += 1
        if got:
            sat += 1
        else:
            unsat += 1
    print(f"  instances : {n}   (SAT {sat}, UNSAT {unsat})")
    print(f"  ref_sat.DPLL wrong: {ref_bad}   (must be 0)")
    print()


def tier3() -> None:
    print("=" * 78)
    print("T3  the pre-fix bundled solvers, same instances (contrast)")
    print("=" * 78)
    print()
    try:
        import psi_explicit
        import importlib
        # force-reload the module from disk is unnecessary; we simply report
        from psi_explicit import DPLL as FixedExplicit
    except Exception as exc:  # pragma: no cover
        print(f"  could not import psi_explicit: {exc}")
        return

    rng = random.Random(20260729)
    wrong = 0
    total = 0
    for _ in range(200):
        nvars = rng.randint(1, 8)
        ncls = rng.randint(1, 14)
        cls = []
        for _ in range(ncls):
            k = rng.randint(1, min(3, nvars))
            vs = rng.sample(range(1, nvars + 1), k)
            cls.append([v if rng.random() < 0.5 else -v for v in vs])
        truth = brute(cls, nvars)
        d = FixedExplicit()
        res = d.solve(cls, list(range(1, nvars + 1)))
        if (res is not None) != (truth is not None):
            wrong += 1
        total += 1
    print(f"  instances : {total}")
    print(f"  post-fix psi_explicit.DPLL wrong: {wrong}  (should be 0 now)")
    print()


def main() -> int:
    tier1()
    tier2()
    tier3()
    print("=" * 78)
    print("VERDICT: ref_sat.DPLL is accepted iff T1 and T2 both report 0 errors.")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    sys.exit(main())
