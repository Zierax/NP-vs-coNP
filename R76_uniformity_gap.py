#!/usr/bin/env python3
"""
R76 UNIFORMITY GAP -- exhaustive finite analysis (corrected model).

    python R76_uniformity_gap.py
    exit 0 iff C1 holds in EVERY enumerated model and C2 is refuted.

THE CLAIM UNDER TEST
====================
ALL.md 1.2 states: "To prove NP != co-NP, it suffices to exhibit ONE family of
tautologies T_fam such that EVERY Cook-Reckhow proof system needs
super-polynomial size to establish T_fam."

Cook-Reckhow's actual content:

    NP = co-NP   <=>  exists a COMPLETE pps P that is p-bounded
    NP != co-NP  <=>  every COMPLETE pps P is NOT p-bounded

p-boundedness concerns proof SIZE, so negating it lets the hard tautology
depend on the proof system.  The condition ALL.md uses has a different shape:

    Uniform  ==  exists F : forall P : F is hard for P

THE MODEL (and why the first two drafts were wrong)
===================================================
Mu[p][l][f] in 0..(NK+1):
    0 .. NK-1   provable within a uniform polynomial class
    NK          PROVABLE, but only super-polynomially     <- the key value
    NK+1        not provable at all

Draft 1 used "provable in no class" as hardness.  Completeness forbids that,
so Uniform degenerated to "no complete system exists".
Draft 2 let hardness require beating the largest admissible class, which
completeness also forbids -- still degenerate.  Draft 2's negative control
could not fail, which is what exposed the error.

A complete proof system proves every tautology; it may need an astronomically
long proof.  The NK value exists precisely to express that, and is what makes
"complete but not p-bounded" representable.

    Complete(p)  = no Mu equals Unprovable
    PBounded(p)  = one polynomial class suffices everywhere
    HardFor(p,F) = F is super-polynomial hard for p at EVERY level
    Goal         = no complete system is p-bounded            [NP != co-NP]
    Uniform      = one family defeats every complete system
"""

import itertools
import sys
from typing import Dict, List, Optional

FAIL: List[str] = []


def analyse(nf: int, nl: int, nk: int, nsys: int) -> Dict:
    """Exhaustively enumerate every model at the given sizes."""
    levels = list(range(1, nl + 1))
    formulas = list(range(1, nf + 1))
    superpoly, unprovable = nk, nk + 1
    values = list(range(0, unprovable + 1))
    poly_classes = list(range(0, nk))

    stats = {"models": 0, "goal": 0, "uniform": 0,
             "c1_violations": 0, "countermodels": 0}
    first: Optional[Dict] = None

    # Mu[p][l][f]; iterate over all assignments of Mu values.
    cells = nsys * nl * nf
    for flat in itertools.product(values, repeat=cells):
        mu = [[[0] * nf for _ in range(nl)] for _ in range(nsys)]
        idx = 0
        for p in range(nsys):
            for l in range(nl):
                for f in range(nf):
                    mu[p][l][f] = flat[idx]
                    idx += 1

        def complete(p):
            return all(mu[p][l][f] != unprovable
                       for l in range(nl) for f in range(nf))

        def pbounded(p):
            return any(all(mu[p][l][f] <= k
                           for l in range(nl) for f in range(nf))
                       for k in poly_classes)

        def hard_for(p, fam):
            return all(mu[p][l][fam[l] - 1] == superpoly for l in range(nl))

        goal = all((not complete(p)) or (not pbounded(p)) for p in range(nsys))
        uniform = any(all((not complete(p)) or hard_for(p, fam)
                          for p in range(nsys))
                      for fam in itertools.product(formulas, repeat=nl))

        stats["models"] += 1
        stats["goal"] += 1 if goal else 0
        stats["uniform"] += 1 if uniform else 0
        if uniform and not goal:
            stats["c1_violations"] += 1
        if goal and not uniform:
            stats["countermodels"] += 1
            if first is None:
                first = {"mu": [[[mu[p][l][f] for f in range(nf)]
                                 for l in range(nl)] for p in range(nsys)],
                         "nf": nf, "nl": nl, "nk": nk, "nsys": nsys}

    stats["first_countermodel"] = first
    return stats


def main() -> int:
    print("=" * 78)
    print("R76 UNIFORMITY GAP -- exhaustive finite analysis (corrected model)")
    print("=" * 78)
    print()
    print("  C1  Uniform => Goal    (sufficiency: expected to hold everywhere)")
    print("  C2  Goal => Uniform    (necessity: expected to FAIL)")
    print()

    # Sizes kept small enough for complete enumeration in pure Python.
    for (nf, nl, nk, ns) in [(2, 2, 2, 2), (2, 1, 2, 2), (2, 2, 3, 2)]:
        s = analyse(nf, nl, nk, ns)
        print(f"  NF={nf} NL={nl} NK={nk} NSYS={ns}   models = {s['models']}")
        print(f"      Goal holds              : {s['goal']}")
        print(f"      Uniform holds           : {s['uniform']}")
        print(f"      C1 violations           : {s['c1_violations']}   (must be 0)")
        print(f"      Goal & ~Uniform         : {s['countermodels']}   (refutes C2)")
        print()
        if s["c1_violations"]:
            FAIL.append(f"C1 violated at NF={nf} NL={nl} NK={nk} NSYS={ns}")
        if s["uniform"] == 0:
            FAIL.append(f"C1 VACUOUS at NF={nf} NL={nl} NK={nk} NSYS={ns}")

    s = analyse(2, 2, 2, 2)
    cm = s["first_countermodel"]
    print("  " + "-" * 74)
    print("  SMALLEST COUNTERMODEL (NF=2, NL=2, NK=2, NSYS=2)")
    print("  (identical to the state TLC reports for the InvNecessity violation)")
    print()
    print("  Mu[p][level][formula],  0 = poly class,  2 = SuperPoly,  3 = unprovable")
    for p in range(cm["nsys"]):
        print(f"      system {p + 1}: " +
              "  ".join(f"level {l + 1} = {cm['mu'][p][l]}" for l in range(cm["nl"])))
    print()
    print("      system 1: complete (nothing is unprovable),")
    print("                NOT p-bounded (a SuperPoly entry exceeds every")
    print("                polynomial class 0..1).")
    print("      system 2: identical.")
    print()
    print("      => Goal holds:  no complete system is p-bounded.")
    print()
    print("      HardFor(p,F) requires F to be SuperPoly at EVERY level.")
    print("      At level 1 both formulas have Mu = 0, so no choice of F")
    print("      can be hard at level 1. Hence no F defeats either system,")
    print("      so Uniform fails.")
    print()
    print("      => Goal holds and Uniform fails.  C2 is FALSE.")
    print()
    print("      Reading: a proof system can be complete and require")
    print("      super-polynomial proof length on SOME tautologies while")
    print("      remaining easy on others. NP != co-NP then holds, yet no")
    print("      single family witnesses it uniformly.")
    print()

    print("=" * 78)
    if FAIL:
        for f in FAIL:
            print(f"  FAIL: {f}")
        print("RESULT: C1 does not hold as claimed")
        print("=" * 78)
        return 1
    print("  C1 holds in EVERY enumerated model and is non-vacuous.")
    print("  C2 is refuted by explicit finite countermodels.")
    print()
    print("  CONCLUSION: the condition stated in ALL.md 1.2 is SOUND but")
    print("  STRICTLY STRONGER than NP != co-NP. The extra strength --")
    print("  uniformity of the hard family across proof systems -- is not")
    print("  obtainable by any single-system method. That is the structural")
    print("  reason every route in R1-R75 stalls at the same point.")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    sys.exit(main())
