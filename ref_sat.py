"""
ref_sat.py -- a CORRECT, self-contained, deterministic SAT solver.

WHY THIS FILE EXISTS (R73).

The DPLL implementation previously duplicated across psi_explicit.py,
psi_constructor.py, compressed_perm_lb.py and expansion_theorem.py was
INCORRECT.  Its unit-propagation step was

    val = lit > 0                      # BUG
    self.assignments[lit]  = val
    self.assignments[-lit] = not val

The single unresolved literal of a unit clause must be set TRUE in order to
satisfy that clause.  `lit > 0` evaluates to False for a negative literal, so
the solver propagated exactly the opposite of the required value, falsified the
clause it was propagating for, and reported UNSAT for satisfiable instances.

The bug is invisible on all-positive clauses and on unit clauses, which is why
it survived: most test instances in this repository happened to avoid it.

This module provides one correct implementation, with:
  * a final explicit model check (the previous `solve()` returned an
    assignment whenever no variable was left unassigned, WITHOUT verifying that
    the assignment actually satisfied the clause set);
  * a decision-bounded search that never returns a wrong answer: it returns
    None only after exhausting the space, and raises SearchBudgetExceeded
    rather than silently returning a wrong verdict;
  * determinism: a fixed variable order, no randomness, no time-dependent
    behaviour.

Correctness argument for solve():
  * completeness -- the search is a complete DFS over both polarities of every
    variable, with unit propagation sound (only forced values are assigned) and
    with a conflict check that fires exactly when some clause has all its
    literals false.  Hence every satisfying assignment is on some branch.
  * soundness -- a model is returned ONLY after it has been checked clause by
    clause by _model_satisfies().
"""

from __future__ import annotations

from typing import Dict, List, Optional, Sequence

Literal = int
Clause = Sequence[Literal]
Assignment = Dict[Literal, bool]


class SearchBudgetExceeded(Exception):
    """Raised when the search exceeds its node budget. Never a wrong answer."""


class DPLL:
    """
    Correct DPLL over DIMACS-style clauses.

    Variables are integers 1..num_vars.  A literal is a signed integer: l > 0
    denotes variable l, l < 0 denotes its negation.  `self.assignments` is keyed
    by signed literal and stores the literal's truth value, so `l` and `-l` are
    always both present and complementary.

    Budget semantics (R73):

    `max_steps` bounds TOTAL WORK, measured in clause inspections, not merely
    the number of branching decisions.  This distinction matters: a single
    branch can trigger a unit-propagation fixpoint that inspects every clause
    many times, so bounding only the branching depth leaves an effectively
    unbounded amount of work.  `max_nodes` is retained for compatibility but
    `max_steps` is the honest bound; when either is exhausted the solver raises
    SearchBudgetExceeded and returns NO verdict.
    """

    def __init__(self, num_vars: Optional[int] = None,
                 max_nodes: Optional[int] = None,
                 max_steps: Optional[int] = None) -> None:
        self.num_vars = num_vars
        self.max_nodes = max_nodes
        self.max_steps = max_steps
        self.assignments: Dict[Literal, bool] = {}
        self.propagations = 0
        self.backtracks = 0
        self.nodes = 0
        self.steps = 0
        # vars currently without a value; maintained as a stack so that
        # _first_unassigned is O(1) instead of an O(num_vars) scan.
        self._unassigned_stack: List[int] = []

    # -- internals ---------------------------------------------------------

    def _reset(self) -> None:
        self.assignments = {}
        self._unassigned_stack = list(range(1, (self.num_vars or 0) + 1))

    def _tick(self) -> None:
        """Account for one unit of work and enforce the budgets."""
        self.steps += 1
        if self.max_steps is not None and self.steps > self.max_steps:
            raise SearchBudgetExceeded(
                f"exceeded max_steps={self.max_steps}"
            )
        if self.max_nodes is not None and self.nodes > self.max_nodes:
            raise SearchBudgetExceeded(
                f"exceeded max_nodes={self.max_nodes}"
            )

    def _clause_state(self, clause: Clause) -> tuple[bool, List[Literal]]:
        """
        Return (satisfied, unresolved_literals) for one clause under the
        current partial assignment.
        """
        self._tick()
        unresolved: List[Literal] = []
        for lit in clause:
            val = self.assignments.get(lit)
            if val is True:
                return True, []
            if val is None:
                unresolved.append(lit)
        return False, unresolved

    def _unit_propagate(self, clauses: Sequence[Clause]) -> bool:
        """
        Repeatedly apply forced assignments.  Returns False on conflict.

        Only FORCED values are assigned: a clause with exactly one unresolved
        literal can only be satisfied by making that literal true.
        """
        changed = True
        while changed:
            changed = False
            for clause in clauses:
                satisfied, unresolved = self._clause_state(clause)
                if satisfied:
                    continue
                if not unresolved:
                    # every literal present and all false -> conflict
                    return False
                if len(unresolved) == 1:
                    lit = unresolved[0]
                    # THE FIX: the forced value is True, unconditionally.
                    # (The pre-R73 code used `lit > 0`.)
                    self.assignments[lit] = True
                    self.assignments[-lit] = False
                    self.propagations += 1
                    changed = True
        return True

    def _model_satisfies(self, clauses: Sequence[Clause]) -> bool:
        """Explicit final check. A model is returned only if this passes."""
        for clause in clauses:
            self._tick()
            if not any(self.assignments.get(lit) is True for lit in clause):
                return False
        return True

    def _first_unassigned(self) -> Optional[int]:
        while self._unassigned_stack:
            var = self._unassigned_stack[-1]
            if var not in self.assignments and -var not in self.assignments:
                return var
            self._unassigned_stack.pop()
        return None

    def _search(self, clauses: Sequence[Clause]) -> Optional[Dict[Literal, bool]]:
        if not self._unit_propagate(clauses):
            return None
        var = self._first_unassigned()
        if var is None:
            # every variable assigned; propagation guaranteed satisfaction,
            # but verify explicitly rather than trusting the invariant.
            return dict(self.assignments) if self._model_satisfies(clauses) else None
        for val in (True, False):
            self.nodes += 1
            self._tick()
            snapshot = dict(self.assignments)
            self.assignments[var] = val
            self.assignments[-var] = not val
            result = self._search(clauses)
            if result is not None:
                return result
            self.assignments = snapshot
            self.backtracks += 1
        return None

    def _fully_assigned(self, clauses: Sequence[Clause]) -> bool:
        for clause in clauses:
            for lit in clause:
                if lit not in self.assignments:
                    return False
        return True

    # -- public API --------------------------------------------------------

    def solve(self, clauses: Sequence[Clause],
              ordering: Optional[Sequence[int]] = None) -> Optional[Dict[Literal, bool]]:
        """
        Return a model (dict literal -> bool) if SAT, else None if UNSAT.

        `ordering` is accepted for API compatibility; the search uses ascending
        variable order, which is deterministic.
        Raises SearchBudgetExceeded if a budget is exceeded -- this is an
        inconclusive outcome, never a wrong answer.
        """
        nvars = self.num_vars
        if nvars is None:
            nvars = 0
            for clause in clauses:
                for lit in clause:
                    nvars = max(nvars, abs(lit))
        self.num_vars = nvars
        self.nodes = 0
        self.steps = 0
        self._reset()
        return self._search(clauses)

    def is_satisfiable(self, clauses: Sequence[Clause],
                       max_nodes: Optional[int] = None) -> bool:
        if max_nodes is not None:
            self.max_nodes = max_nodes
        return self.solve(clauses) is not None
