# Corrections and Retractions

Every claim that was asserted and later found wrong, in the order it was corrected.
A record that hides these is not trustworthy; this file is the evidence that it does not.

---

## C1 -- Razborov-Rudich misattribution
The original draft attributed a barrier result to the wrong authors. Corrected to
**Razborov-Rudich**. The barrier itself stands.

## C2 -- "The Boolean quotient kills the algebraic invariant, so AC⁰-Frege gets no bound"
**Partially wrong.** The Boolean quotient collapse is real for Tseitin, but the
inference "therefore no AC⁰-Frege bound" does not follow; a different invariant
can be non-degenerate. Retained as an open direction.

## C3 -- "Buss's open problem (1994): super-polynomial Frege lower bound for PHP"
**Wrong.** Buss (1987) proved **PHP has polynomial-size Frege proofs** -- PHP is
*easy*. The genuine open problem is a full-depth lower bound for a family that is
*not* Frege-easy, classically Tseitin. This was the record's most important
early correction.

## C4 -- "Tseitin needs 2^{Ic(n)} Polynomial Calculus size over GF(3)"
**Wrong.** Polynomial Calculus degree for Tseitin is **1** over every field. The
algebraic invariant is degenerate. Verified by re-running `hilbert_tseitin.py`.

## C5 -- The odd-parity Tseitin CNF is "a tautology"
**Wrong.** If the parity equations have no solution, the CNF asserting them is
satisfied by no assignment: it is **UNSATISFIABLE**. Brute force on `K₄`
confirms it. Every lower bound in the record is a *refutation* bound on the UNSAT
CNF, so nothing downstream changes -- but the sentence was wrong.

## C6 -- R54: the non-multilinear `IPS_LIN'` lower bound for `ks_{w,p}`
**Refuted by the Fermat construction (R55).** For any UNSAT system over a fixed
prime field, `F = Σ f_i²` gives `F^{p-1} ≡ 1` on the Boolean cube, hence a
polynomial-size non-multilinear IPS refutation. No super-polynomial lower bound
of that kind can exist.

## C7 -- R60: the `BEG` gadget and the FPS bridge
**Retired.** `BEG_{n,k}` is not in the language of `AC⁰`-Frege (its depth grows),
and the FPS theorem was misread: it is a *meta-result* about the difficulty of two
open problems, not a constructive bridge.

## C8 -- R72: the `ψ` verification table
**False in 4 of 6 rows.** Produced by the defective solver of C9, and `is_unsat`
was a hard-coded constant. Refuted constructively by verified witnesses.

## C9 -- R73's own first report: the "8.0 %" defect rate
**Wrong by ~4×.** The true rate of the original solver is **94/300 = 31.3 %**.
The 8.0 % figure measured a *half-repaired* solver (D1 fixed, D2 not). Also in
this round: the evidence script had originally hand-written two incorrect
"expected" values.

## C10 -- R74: `PHP_PermLB_Bridge.tla` as machine-checked evidence
**Vacuous.** The module declared no state variables, so TLC explored 0 states and
reported success. Its invariant also *defined* the conclusion it checked. The
"PHP = PermLB" mathematical claim it supposedly supported was independently refuted
as a category error (F3).

## C11 -- R75: NoGo clause-(E) numeric ledger
**6 of 11 entries do not reproduce** (4 contradicted, 2 unverifiable). The
qualitative direction of the clause survives; the attestation that every number
was literal stdout of an executed script is false.

## C12 -- R76: "uniformity is not obtainable by any single-system method"
**Retracted.** Defeating Frege alone is sufficient for `NP ≠ co-NP`
(`TargetReductionA.tla`, 244 states PASS). The uniformity gap is not a barrier
to the route.

## C13 -- R77: the width-3 witness for the clause-wise criterion
**Withdrawn.** The hand-derived construction did not reproduce. Recorded as
`UNRESOLVED` rather than shipped. (The width-2 theorem *is* verified exhaustively.)

## C14 -- R77: the DNF brute-force oracle
**Wrong.** It required one always-true term; a DNF tautology needs every
assignment covered by some term. Fixed, after the gate reported a correct
algorithm as broken.

## C15 -- R78: `CDCLSolver` labelled "PROVEN correct"
**Wrong.** It does not terminate on `x ∧ ¬x` -- a level-0 conflict the
trail-seeded work queue can never detect. Diagnosed; **not yet fixed**.

---

## The pattern

Nine of the fifteen corrections were found by *re-running something against an
independent oracle*. The single most repeated failure is:

> **a claim about a computation that was never compared to the computation.**

The response is structural, not moral: every gate now carries a negative control
that must fail, and every numeric claim must be reproduced by a committed script
before it enters the record.
