"""
R67+: Construct the LuST26 psi formula for explicit small-n analysis.
Simplified: theoretical table + solver on micro-cases only.
"""

import itertools
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from ref_sat import DPLL as _RefDPLL, SearchBudgetExceeded  # noqa: E402


# ---------------------------------------------------------------------------
# DPLL SAT Solver (same as perm_php_reduction.py, self-contained)
# ---------------------------------------------------------------------------

class DPLL:
    """
    Production DPLL SAT solver with unit propagation.

    R73: the previous in-file implementation was UNSOUND and is deleted.  Two
    independent defects: (D1) unit propagation set the unit literal to
    (lit > 0), which is False for a negative literal, propagating the opposite
    of the required value; (D2) propagation ran to a fixpoint before the search
    loop and its assignments were never retracted, so a merely *available*
    literal could be fixed and the resulting conflict reported as UNSAT.
    Measured error rate of the ORIGINAL code: 94/300 = 31.3% against
    exhaustive brute force (see legacy_psi_dpll_buggy.py; the earlier
    8.0% figure recorded in R73 measured a half-repaired solver -- ALL.md 23.11).

    Now delegates to the validated solver in ref_sat.py, which agrees with
    brute force on all 11,522 exhaustively enumerated 3-CNF instances over 3
    variables and 400 seeded random instances over up to 8 variables.
    """

    def __init__(self, num_vars=None, max_nodes=None, max_steps=20_000_000):
        self._impl = _RefDPLL(num_vars=num_vars, max_nodes=max_nodes,
                              max_steps=max_steps)
        self.max_nodes = max_nodes
        self.max_steps = max_steps

    @property
    def assignments(self):
        return self._impl.assignments

    @assignments.setter
    def assignments(self, value):
        self._impl.assignments = value

    @property
    def propagations(self):
        return self._impl.propagations

    @property
    def backtracks(self):
        return self._impl.backtracks

    def _unit_propagate(self, clauses):
        return self._impl._unit_propagate(clauses)

    def solve(self, clauses, ordering=None):
        if self.max_nodes is not None:
            self._impl.max_nodes = self.max_nodes
        return self._impl.solve(clauses, ordering)

    def solve(self, clauses, ordering=None):
        if self.max_nodes is not None:
            self._impl.max_nodes = self.max_nodes
        return self._impl.solve(clauses, ordering)

    def decide(self, clauses, ordering=None, max_steps=5_000_000):
        """
        R73: bounded decision.  Returns 'SAT', 'UNSAT', or 'UNKNOWN'.

        'UNKNOWN' is returned when the search budget is exhausted.  It is a
        genuine inconclusive outcome, NOT a verdict.  The pre-R73 solver had no
        such state: it returned 'UNSAT' quickly and wrongly on ~8% of random
        instances, which is how the R72 table came to report UNSAT for
        satisfiable encodings.

        The budget is expressed in clause inspections (`max_steps`), not in
        branching decisions: one branch can trigger a propagation fixpoint that
        scans the whole clause set many times, so a node budget alone does not
        bound the work.
        """
        self._impl.max_steps = max_steps
        self._impl.max_nodes = None
        try:
            res = self._impl.solve(clauses, ordering)
        except SearchBudgetExceeded:
            return 'UNKNOWN'
        return 'SAT' if res is not None else 'UNSAT'

# ---------------------------------------------------------------------------
# Explicit PHP encoding
# ---------------------------------------------------------------------------

class ExplicitPhi:
    def __init__(self, n, S):
        self.n = n
        self.S = S
        self.perms = list(itertools.permutations(range(n)))
        self.n_fact = len(self.perms)
        self.var_map = {}
        self.var_counter = 1
        for sigma_idx in range(self.n_fact):
            for g in range(self.S):
                self.var_map[(sigma_idx, g)] = self.var_counter
                self.var_counter += 1

    def encode(self):
        clauses = []
        for sigma_idx in range(self.n_fact):
            clauses.append([self.var_map[(sigma_idx, g)] for g in range(self.S)])
        for sigma_idx in range(self.n_fact):
            for g1 in range(self.S):
                for g2 in range(g1 + 1, self.S):
                    clauses.append([
                        -self.var_map[(sigma_idx, g1)],
                        -self.var_map[(sigma_idx, g2)]
                    ])
        for g in range(self.S):
            for s1 in range(self.n_fact):
                for s2 in range(s1 + 1, self.n_fact):
                    clauses.append([
                        -self.var_map[(s1, g)],
                        -self.var_map[(s2, g)]
                    ])
        return clauses


# ---------------------------------------------------------------------------
# Analysis table
# ---------------------------------------------------------------------------

def analyze():
    print("=" * 72)
    print("R67+ : Explicit psi construction for depth-2 coefficient matching")
    print("=" * 72)
    print()
    print("psi_{2,d',n} encodes: 'there EXISTS a depth-2 SigmaPi circuit C")
    print("of size S = poly(n) such that C computes perm_n'")
    print()
    print("Coefficient matching => PHP(n! -> S) encoding (R63-R65)")
    print("=> psi is SAT iff S >= n! (enough gates for all monomials)")
    print()
    print("For LuST26 full diagonal psi = 'exists C AND exists short refutation':")
    print("  If C = perm_n correctly -> NO refutation exists -> psi UNSAT")
    print("  If C != perm_n -> refutation EXISTS (by evaluation) -> psi SAT")
    print("  If NO circuit exists (S < n!) -> psi UNSAT")
    print()

    print("=" * 72)
    print("SAT table (coefficient-matching encoding)")
    print("=" * 72)
    print(f"{'n':>3} | {'poly':>8} | {'S':>8} | {'n!':>8} | {'psi SAT?':>8} | case")
    print("-" * 72)

    for n in range(2, 9):
        n_fact = 1
        for i in range(2, n + 1):
            n_fact *= i
        for poly_power, name in [(3, 'n^3'), (4, 'n^4')]:
            S = n ** poly_power
            if S > 2000:
                continue

            if S >= n_fact:
                sat = "TRUE"
                case = "cell 1 (refute EXISTS)"
            else:
                sat = "FALSE"
                case = "cell 2 (no circuit)"

            print(f"{n:3d} | {name:>8} | {S:8d} | {n_fact:8d} | {sat:>8s} | {case}")

    print()
    print("NOTE: cell 1 is UNCONDITIONALLY IMPOSSIBLE by LuST26 theorem.")
    print("The 'SAT' entries above show where a circuit EXISTS but the")
    print("refutation CANNOT exist (since correct circuits have no refutation).")
    print("So psi is ALWAYS UNSAT, and ¬psi is ALWAYS a tautology!")
    print()
    print("This means OT = TRUE for ALL n (depth-2 PermLB tautology)")
    print("if the encoding is the simple coefficient-matching (PHP).")
    print("The LuST26 diagonal must use a DIFFERENT encoding.")

    # Verify a few small cases with the solver
    print()
    print("=" * 72)
    print("Solver verification (small cases only)")
    print("=" * 72)
    for n in range(2, 5):
        n_fact = 1
        for i in range(2, n + 1):
            n_fact *= i
        for S in [n**2, n**3, n_fact, n_fact + 5]:
            if S > 200:
                continue
            phi = ExplicitPhi(n, S)
            clauses = phi.encode()
            if len(clauses) > 100000:
                print(f"  n={n}, S={S}: SKIP (too large: {len(clauses)} clauses)")
                continue
            solver = DPLL()
            ordering = list(range(1, phi.var_counter))
            # R73: bounded decision; 'UNKNOWN' is reported rather than a
            # possibly-wrong UNSAT verdict.
            sat = solver.decide(clauses, max_steps=3_000_000)
            expected = "SAT" if S >= n_fact else "UNSAT"
            if sat == "UNKNOWN":
                status = "INCONCLUSIVE (budget)"
            else:
                status = "OK" if sat == expected else "FAIL"
            print(f"  n={n}, S={S}: n!={n_fact}, {sat} (expected {expected}) [{status}]")


# ---------------------------------------------------------------------------
# The REAL barrier: compressed encoding
# ---------------------------------------------------------------------------

def compressed_analysis():
    print()
    print("=" * 72)
    print("THE REAL BARRIER: Compressed circuit encoding")
    print("=" * 72)
    print()
    print("The LuST26 psi formula uses a POLY-SIZE encoding of the circuit")
    print("via gate variables b_{g,i} (does gate g include variable i?)")
    print("NOT via explicit enumeration of all n! monomials.")
    print()
    print("In the compressed encoding, 'C computes perm_n' is NOT")
    print("directly checkable by coefficient matching (which would")
    print("require n! constraints). Instead, the encoding uses:")
    print()
    print("  1. Gate behavior: each gate g computes a monomial")
    print("     m_g = prod_{i=1..n} x_i^{b_{g,i}}")
    print("  2. Circuit output: C(x) = sum_g m_g")
    print("  3. Identity check: C = perm_n is encoded as a SINGLE")
    print("     algebraic equation with degree arguments")
    print()
    print("The compressed encoding has size O(S * n) = poly(n).")
    print()
    print("Question: Can AC0[p]-Frege prove the inequality")
    print("  'C = perm_n is IMPOSSIBLE when S < n!'")
    print("from this poly-size encoding?")
    print()
    print("This requires reasoning about the GROWTH RATE of n!")
    print("RELATIVE to polynomial bounds on S. Constant-depth")
    print("systems cannot do this (induction barrier, R66).")
    print()
    print("Thus the compressed encoding is the KEY:")
    print("  - If encoding is explicit (PHP/n! enumeration) ->")
    print("    psi is ALWAYS UNSAT, OT = TRUE (trivially)")
    print("  - If encoding is compressed (gate variables) ->")
    print("    psi's SAT status is UNKNOWN, OT is OPEN")
    print("  - The LuST26 diagonal USES the compressed encoding!")
    print()


if __name__ == "__main__":
    analyze()
    compressed_analysis()
