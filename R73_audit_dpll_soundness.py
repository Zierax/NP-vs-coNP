#!/usr/bin/env python3
"""
R73 AUDIT -- findings F1 (unsound bundled solver) and F3/F6 (the R72 table).

    python R73_audit_dpll_soundness.py      # exit 0 iff every claim holds

Superseded in part by R73_dpll_bruteforce.py, which is the canonical evidence
for the solver defect.  This file is kept because it contributes two things the
evidence script does not:

  PART A  a HAND-CONSTRUCTED satisfying assignment for the n=2, S=8 instance,
          verified clause by clause.  This is independent of any solver, so it
          refutes the R72 "UNSAT" claim even if every solver in the tree were
          broken.
  PART B  the cross-round consistency table: R63's own threshold against R72's
          own table.

HONESTY NOTE (R73 §23.11)
========================
An earlier version of this file hand-wrote the expected SAT status of each
audit instance.  Two of those expectations were WRONG, and the file then
reported the correct solver as "wrong".  The file now computes the oracle by
exhaustive enumeration and never stores an expected value.  This is recorded
because it is precisely the practice §23.8 condemns, committed by the auditor
while auditing for it.
"""

import itertools
import math
import os
import sys
from typing import Dict, List, Optional, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from legacy_psi_dpll_buggy import DPLL as LegacyDPLL   # noqa: E402
from psi_explicit import Lust26Psi                      # noqa: E402
from ref_sat import DPLL as RefDPLL                    # noqa: E402

FAILURES: List[str] = []


def gate(name: str, ok: bool, detail: str = "") -> None:
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  -- {detail}" if detail else ""))
    if not ok:
        FAILURES.append(name)


def lit_value(bits: int, lit: int) -> bool:
    v = bool((bits >> (abs(lit) - 1)) & 1)
    return v if lit > 0 else (not v)


def check_assignment(clauses: List[List[int]], bits: int) -> Tuple[bool, int]:
    for idx, cl in enumerate(clauses):
        if not any(lit_value(bits, l) for l in cl):
            return False, idx
    return True, -1


def brute(clauses: List[List[int]], nvars: int) -> Optional[int]:
    for bits in range(1 << nvars):
        if all(any(lit_value(bits, l) for l in cl) for cl in clauses):
            return bits
    return None


# ---------------------------------------------------------------------------
# PART A -- hand-constructed witness, solver-independent
# ---------------------------------------------------------------------------

def hand_witness_n2(S: int) -> int:
    """
    Satisfying assignment for Lust26Psi(2, S).psi_exists_circuit(), S >= 2.

    Variable layout produced by that encoder:
        b[(g,j)]     -> DIMACS  1 + g*n_sq + j          (n_sq = 4)
        m[(g,s_idx)] -> DIMACS  1 + S*n_sq + g*n_fact + s_idx   (n_fact = 2)

    Constraints (perms = [(0,1), (1,0)]):
      (C1) OR_j b[g][j]                                    gate g non-empty
      (C2) m[g][s] -> AND_i b[g][ i*n + perms[s][i] ]
      (C3) m[g][s] OR OR_i ( NOT b[g][ i*n + perms[s][i] ] )
      (C4) OR_g m[g][s]                                   every perm realised
      (C5) ~m[g1][s] OR ~m[g2][s]                         at most one gate

    Construction:
      gate 0 realises perm 0, gate 1 realises perm 1, all other m = 0.
      gate 0: b[0][0]=1, b[0][3]=1, b[0][1]=0, b[0][2]=0
      gate 1: b[1][1]=1, b[1][2]=1, b[1][0]=0, b[1][3]=0
      gate g>=2: b[g][0]=1, b[g][1]=1, rest 0.
    For n=2 each permutation has 2 positions, so setting a single b[g][0]=1 on
    a leftover gate leaves the other position 0, satisfying (C3).
    """
    n_sq, n_fact = 4, 2

    def b_id(g, j):
        return 1 + g * n_sq + j

    def m_id(g, s):
        return 1 + S * n_sq + g * n_fact + s

    val = {}
    for g in range(S):
        for j in range(n_sq):
            val[b_id(g, j)] = 0
        for s in range(n_fact):
            val[m_id(g, s)] = 0

    val[m_id(0, 0)] = 1
    val[m_id(1, 1)] = 1
    val[b_id(0, 0)] = 1
    val[b_id(0, 3)] = 1
    val[b_id(1, 1)] = 1
    val[b_id(1, 2)] = 1
    for g in range(2, S):
        val[b_id(g, 0)] = 1
        val[b_id(g, 1)] = 1

    bits = 0
    for v, x in val.items():
        if x:
            bits |= (1 << (v - 1))
    return bits


def part_a() -> None:
    print("PART A  solver-independent refutation of the R72 n=2 row")
    print("-" * 74)
    psi = Lust26Psi(2, 8)
    circ = psi.psi_exists_circuit()
    clauses = circ['clauses']
    bits = hand_witness_n2(8)
    ok, bad = check_assignment(clauses, bits)
    print(f"  instance      : n=2, S=8, vars={circ['variables']}, "
          f"clauses={circ['clauses_count']}")
    print(f"  witness bits  : {bits}")
    print(f"  check         : "
          f"{'SATISFIES ALL CLAUSES -> instance is SAT' if ok else f'violates clause {bad}'}")
    gate("A hand-built witness satisfies every clause (n=2, S=8)", ok)
    print(f"  => R72's claim 'psi is UNSAT for n=2 (S=n^3)' is REFUTED by "
          f"construction,")
    print(f"     with no solver involved.")
    print()

    # a tighter instance where brute force is affordable
    psi2 = Lust26Psi(2, 2)
    c2 = psi2.psi_exists_circuit()
    bf = brute(c2['clauses'], c2['variables'])
    ref = RefDPLL(num_vars=c2['variables']).solve(c2['clauses'])
    leg = LegacyDPLL().solve(c2['clauses'], list(range(1, c2['variables'] + 1)))
    print(f"  tight case n=2, S=2 (S == n!), vars={c2['variables']}, "
          f"clauses={c2['clauses_count']}")
    print(f"    oracle  : {'SAT (witness %d)' % bf if bf is not None else 'UNSAT'}")
    print(f"    legacy  : {'SAT' if leg is not None else 'UNSAT'}"
          f"{'   <-- legacy WRONG' if (leg is not None) != (bf is not None) else ''}")
    print(f"    ref_sat : {'SAT' if ref is not None else 'UNSAT'}")
    gate("A ref_sat agrees with oracle on the tight instance",
         (ref is not None) == (bf is not None))
    print()


# ---------------------------------------------------------------------------
# PART B -- the bundled solver, oracle computed (never hand-written)
# ---------------------------------------------------------------------------

def part_b() -> None:
    print("PART B  bundled (legacy) solver vs oracle  [truth COMPUTED]")
    print("-" * 74)
    cases = [
        ("unit tautology (1 v ~1)", [[1, -1]], 1),
        ("(1 v 2)", [[1, 2]], 2),
        ("(1v2)(~1v3)", [[1, 2], [-1, 3]], 3),
        ("(1v2)(~1v~2)", [[1, 2], [-1, -2]], 2),
        ("(1v2)(1v~2)", [[1, 2], [1, -2]], 2),
        ("(1v2)(1v3)(2v3)", [[1, 2], [1, 3], [2, 3]], 3),
        ("(1v2)(~1v3)(~2v~3)", [[1, 2], [-1, 3], [-2, -3]], 3),
        ("(1)(~1)", [[1], [-1]], 1),
        ("(1v2)(2v3)(~1v~3)", [[1, 2], [2, 3], [-1, -3]], 3),
        ("7-var D2 witness", [[-4, 6], [2], [7, -5], [-5, 3], [-3, 6, -1],
                              [-4, -3, 5], [-4], [-7, -6, -5], [1, 5],
                              [-7], [3, 2]], 7),
    ]
    print(f"  {'instance':26s} {'oracle':>7s} {'legacy':>7s} {'ref_sat':>8s}  note")
    legacy_bad = 0
    ref_bad = 0
    for name, cls, nv in cases:
        b = brute(cls, nv)
        truth = "SAT" if b is not None else "UNSAT"
        leg = LegacyDPLL().solve(cls, list(range(1, nv + 1)))
        leg_s = "SAT" if leg is not None else "UNSAT"
        new = RefDPLL(num_vars=nv).solve(cls)
        new_s = "SAT" if new is not None else "UNSAT"
        note = ""
        if leg_s != truth:
            legacy_bad += 1
            note = "legacy " + ("INCOMPLETE" if truth == "SAT" else "UNSOUND")
        if new_s != truth:
            ref_bad += 1
            note += " REF WRONG"
        print(f"  {name[:26]:26s} {truth:>7s} {leg_s:>7s} {new_s:>8s}  {note}")
    print()
    print(f"  legacy wrong: {legacy_bad}/{len(cases)}    ref_sat wrong: {ref_bad}/{len(cases)}")
    gate("B the pre-R73 defect is visible on this suite", legacy_bad > 0,
         f"{legacy_bad} failures" if legacy_bad else "none seen")
    gate("B ref_sat is exact on this suite", ref_bad == 0,
         f"{ref_bad} failures" if ref_bad else "exact")
    print()


# ---------------------------------------------------------------------------
# PART C -- cross-round consistency: R63 vs R72
# ---------------------------------------------------------------------------

def part_c() -> None:
    print("PART C  cross-round consistency: R63 threshold vs R72 table")
    print("-" * 74)
    print("  R63 (php_perm_barrier.py:18-23,76-81) gives the threshold S >= n!.")
    print("  R72 (psi_explicit.py psi_full) asserts UNSAT for every n.")
    print()
    print(f"  {'n':>3} {'S=n^3':>8} {'n!':>10} {'R63':>7} {'R72':>7}  agreement")
    bad = 0
    for n in range(2, 9):
        S, nf = n ** 3, math.factorial(n)
        r63 = "SAT" if nf <= S else "UNSAT"
        agree = "yes" if r63 == "UNSAT" else "NO  <-- CONTRADICTION"
        if r63 != "UNSAT":
            bad += 1
        print(f"  {n:>3} {S:>8} {nf:>10} {r63:>7} {'UNSAT':>7}  {agree}")
    print()
    gate("C R63 and R72 are mutually inconsistent", bad == 4,
         f"{bad} of 7 rows contradict")
    print()


def main() -> int:
    print("=" * 78)
    print("R73 AUDIT -- F1 (solver), F3/F6 (R72 table), with computed truth")
    print("=" * 78)
    print()
    part_a()
    part_b()
    part_c()
    print("=" * 78)
    if FAILURES:
        print(f"RESULT: {len(FAILURES)} GATE(S) FAILED")
        for f in FAILURES:
            print(f"  - {f}")
        print("=" * 78)
        return 1
    print("RESULT: ALL GATES PASS")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    sys.exit(main())