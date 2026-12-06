# Findings

Every finding below is backed by a committed, re-runnable artifact. Evidence
classes: **[cited]** theorem from the literature · **[proven]** proved in this
record · **[reproduced]** ran and matched ground truth · **[machine-checked]**
verified by TLC · **[open]** unresolved, stated as such.

---

## F1 -- The bundled DPLL solver was incorrect  [reproduced]

The `DPLL` class copied into four files was wrong on **94/300 = 31.3 %** of
seeded random instances, always by claiming UNSAT for a satisfiable formula.

Two independent root causes:

- **D1** -- unit propagation assigned the unresolved literal the value
  `lit > 0`, which is `False` for a negative literal, i.e. the opposite of the
  value needed to satisfy the clause.
- **D2** -- propagation ran to a fixpoint *before* the search loop and was
  never retracted, so a merely *available* literal could be fixed and the
  resulting conflict reported as UNSAT.

**Reproduction:** `python R73_dpll_bruteforce.py` (exit 0).
**Fix:** `ref_sat.py`, validated by complete enumeration of **all 11,522**
3-CNF instances over 3 variables plus 400 seeded instances -- 0 errors.

## F2 -- The R72 results table was false  [reproduced]

R72 claimed `ψ` was UNSAT for `n = 2..7` "solver verified". Four of six rows are
wrong. `psi_full()` returned `is_unsat = True` **by fiat** -- a hard-coded
constant, never a computation.

Refuted **constructively** (no solver trusted): a satisfying assignment was
built and checked clause by clause for `n = 2,3,4,5`.

## F3 -- R63's "PHP equivalence" is a category error  [proven]

The true content of the depth-2 monomial argument is:

> a depth-2 `ΣΠ` circuit with `S` gates is a sum of ≤ `S` monomials; the
> Permanent has `n!` linearly independent monomials; hence `S ≥ n!` is
> necessary **and** sufficient.

That is monomial counting / linear independence. It is **not** the Pigeonhole
Principle, which is about injections between finite sets. The two thresholds are
even off by one. Downstream rounds that framed this as "the PHP barrier" inherit
the error.

## F4 -- A TLA+ claim was vacuous  [machine-checked]

`PHP_PermLB_Bridge.tla`, credited in R63 as machine-checked evidence, declares
`CONSTANTS n, S, p` and **no `VARIABLES`**. TLC therefore explores **0 states**
and prints "No error has been found" for an empty state space.

Replaced by `PHPThresholdReal.tla` (**18 states, PASS**), which TLC caught a
real bug in during development (missing column-distinctness in the permutation
encoding).

## F5 -- The NoGo clause-(E) ledger is 6/11 wrong  [reproduced]

Re-running each numeric claim attributed to clause (E) of the NoGo theorem:

```
CONTRADICTED   4
REPRODUCED     5
UNVERIFIABLE   2      (the cited n=4 instance exceeds memory)
```

The **direction** of clause (E) survives (ranks are flat or decreasing, never
compounding). The specific numbers do not.

## F6 -- A CDCL solver labelled "PROVEN correct" does not terminate  [reproduced]

`Axiom-Math/axiom-math.py`'s `CDCLSolver` never decides `x ∧ ¬x`:
43,460 conflicts, 43,460 learned clauses, no verdict. The work queue in
`propagate` is seeded from the trail, which is empty at level 0, so level-0
conflicts are never detected. The same defect is inherited by
`axiom-mathV3.1.py`.

**Diagnosed, not yet fixed** -- fixing it would silently change the numbers this
record is auditing.

## F7 -- The uniformity gap  [machine-checked]

The condition in §1.2 of the record ("one family hard for every proof system")
is **sound but strictly stronger** than `NP ≠ co-NP`:

- sufficiency: verified over **65,536** TLA states and 456,417 exhaustive
  Python models, 0 violations;
- necessity: **false**, with an explicit countermodel.

**But the practical corollary was later retracted:** defeating Frege alone *is*
sufficient (F8 below), so the uniformity gap is not a barrier to the route.

## F8 -- The target reduces to Frege  [machine-checked]

> `Frege not p-bounded ⟹ NP ≠ co-NP`

`TargetReductionA.tla` -- **244 states, PASS** -- with `NegCtrlTarget`
**VIOLATION** when the p-simulation premise is removed, proving the check is
not vacuous.

This is the most useful positive statement in the record: it says exactly what
must be proved, in the smallest classical form.

## Summary table

| # | Finding | Class | Harness |
|---|---|---|---|
| F1 | Bundled DPLL wrong 31.3 % | [reproduced] | `R73_dpll_bruteforce.py` |
| F2 | R72 table false, `is_unsat` by fiat | [reproduced] | `R73_audit_dpll_soundness.py` |
| F3 | R63 "PHP" equivalence is monomial counting | [proven] | `R73_correct_dpll_and_R63.py` |
| F4 | TLA+ PASS was vacuous (0 states) | [machine-checked] | `R74_tla_audit.sh` |
| F5 | Clause-(E) ledger 6/11 wrong | [reproduced] | `R75_claim_ledger.py` |
| F6 | "PROVEN correct" CDCL non-terminating | [reproduced] | `R78_audit_a2_solvers.py` |
| F7 | Uniformity gap sound-but-stronger | [machine-checked] | `R76_uniformity_gap.py` |
| F8 | Target = Frege lower bound | [machine-checked] | `TargetReductionA.tla` |
