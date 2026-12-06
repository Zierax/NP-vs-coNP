"""
legacy_psi_dpll_buggy.py -- VERBATIM PRESERVATION of the pre-R73 defective
SAT solver, for reproducibility of findings F1 and F2 in ALL.md.

WHY THIS FILE EXISTS
====================
The defective `DPLL` class originally lived inside `psi_explicit.py` (and, as a
copy-paste descendant, in `psi_constructor.py`, `compressed_perm_lb.py` and
`expansion_theorem.py`).  R73 repaired all four in place.

That repair destroyed the evidence.  Those files were never committed to git
(`git ls-files` reports them as unknown paths), so the defective implementation
existed only in the working tree, and the working tree was overwritten.  After
the repair, running the R73 evidence script reported 0 errors -- which
contradicts the table printed in ALL.md §23.2.

A finding that cannot be re-run is not a finding; it is an anecdote.  This
module restores the original implementation verbatim so that
`R73_dpll_bruteforce.py` can demonstrate the defect, now and forever, without
depending on git history.

WHAT IS DEFECTIVE (both defects are present in the code below)
=============================================================
D1 -- WRONG POLARITY.
    In `_unit_propagate`, a clause with exactly one unresolved literal was
    handled as:

        lit = unresolved[0]
        val = lit > 0              # <-- D1
        self.assignments[lit]  = val
        self.assignments[-lit] = not val

    The unresolved literal must be True in order to satisfy its clause.
    `lit > 0` is False for a negative literal, so the solver propagated the
    opposite of the required value and falsified the very clause it was
    propagating for.

D2 -- PROPAGATION BEFORE SEARCH, NEVER REVOKED.
    `solve()` ran `_unit_propagate` to a fixpoint BEFORE entering the search
    loop, and the propagated assignments were never restored on backtracking.
    A literal that was merely *available* (not genuinely *forced*) could be
    fixed, and a downstream conflict was then reported as UNSAT.  The old
    `solve()` also returned `dict(self.assignments)` whenever no variable
    remained unassigned, WITHOUT verifying that the assignment satisfied the
    clause set.

MEASURED EFFECT
===============
94/300 = 31.3% wrong against exhaustive brute force; every error is of the
INCOMPLETE kind (reports UNSAT for a satisfiable instance).  A tool that
over-reports UNSAT manufactures hard-looking instances and kills live ones.

DO NOT USE THIS CLASS FOR ANY NEW RESULT.  Use `ref_sat.DPLL`.
"""

from typing import Dict, List, Optional


class DPLL:
    """Pre-R73 defective solver. Preserved verbatim. See module docstring."""

    def __init__(self):
        self.assignments: Dict[int, bool] = {}
        self.propagations = 0
        self.backtracks = 0

    def _unit_propagate(self, clauses: List[List[int]]) -> bool:
        changed = True
        while changed:
            changed = False
            for clause in clauses:
                unresolved = [l for l in clause if l not in self.assignments]
                if not unresolved:
                    if not any(self.assignments.get(l) == True for l in clause):
                        return False
                elif len(unresolved) == 1:
                    lit = unresolved[0]
                    val = lit > 0                      # <-- D1
                    if lit in self.assignments:
                        continue
                    self.assignments[lit] = val
                    self.assignments[-lit] = not val
                    self.propagations += 1
                    changed = True
        return True

    def solve(self, clauses: List[List[int]],
              ordering: Optional[List[int]] = None) -> Optional[Dict[int, bool]]:
        if not self._unit_propagate(clauses):
            return None
        unassigned = set()
        for clause in clauses:
            for l in clause:
                if l not in self.assignments:
                    unassigned.add(abs(l))
        if not unassigned:
            # NOTE (D2): returned WITHOUT checking that the assignment
            # actually satisfies every clause.
            return dict(self.assignments)
        if ordering:
            candidates = [v for v in ordering if v in unassigned]
        else:
            candidates = sorted(unassigned)
        if not candidates:
            return dict(self.assignments)
        var = candidates[0]
        for val in [True, False]:
            # NOTE (D2): the propagated assignments are NOT restored here, so
            # a non-forced literal fixed by propagation can never be retracted.
            snapshot = dict(self.assignments)
            self.assignments[var] = val
            self.assignments[-var] = not val
            result = self.solve(clauses, ordering)
            if result is not None:
                return result
            self.assignments = snapshot
            self.backtracks += 1
        return None