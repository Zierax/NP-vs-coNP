# Timeline

The research from the beginning. Dates are grouped into phases; where a date is
from a file timestamp or a log it is marked, and where rounds are dated only by
the record's own headings that is marked too. Nothing here is dated from memory.

---

## Phase P1 -- Exploration and barrier mapping
**Period:** 2026-07-08 .. 2026-07-13  *(file timestamps in `Axiom-Math/`)*
**Rounds:** R1-R47

The initial investigation into Tseitin tautologies and the proof-system
hierarchy.

- Constant-depth theorem, switching-lemma wall, feasible-interpolation barrier.
- Correction of the "Buss/PHP" framing: PHP is **Frege-easy** (Buss 1987).
- Realization that the Tseitin hard core is **parity**, which is NC¹-easy.
- Rank invariants (lopsided, partial-derivative, functional, order-d HLT) all
  measured as poly-bounded and non-compounding.

Output: a barrier map. No lower bound. Several early claims later corrected
(C1-C4 in `CORRECTIONS.md`).

## Phase P2 -- The TLA+ backbone
**Period:** 2026-07-18  *(TLC logs `tlc_*.log`)*
**Rounds:** R48-R51

Turning the reduction chain into machine-checked specifications.

- F_p-IPS soundness and completeness: TLC PASS (8 / 27 states).
- Cook-Reckhow equivalence: TLC PASS (256 states).
- Grochow-Pitassi bridge: TLC PASS (256 states).
- The full chain composed, with the open step isolated as a single `ASSUME`.

This phase is genuine, and it survives re-execution (see R74).

## Phase P3 -- The algebraic shift
**Period:** 2026-07-20  *(record dating, `## R57 (2026-07-20)`)*
**Rounds:** R52-R59

- Finite-field IPS: the non-multilinear case is closed by the Fermat
  construction (R54-R56) -- a genuine negative result for that route.
- The literature moves to constant-depth algebraic circuit lower bounds for
  the Permanent (Lu-Santhanam-Tzameret, ITCS 2026).
- Two pivots remain open; both are honestly recorded.

## Phase P4 -- The audit rounds
**Period:** 2026-07-21  *(record dating, `## R73 (2026-07-21)`)*
**Rounds:** R60-R79

The record turns on itself. Every earlier numeric claim is re-run against
ground truth, and the ones that fail are retracted.

| finding | what was wrong | consequence |
|---|---|---|
| F1 | a duplicated SAT solver was wrong 31.3 % of the time | R62-R72 tables were built on it |
| F2 | the R72 results table (4 of 6 rows) | false |
| F3 | the R63 "PHP equivalence" | category error |
| F4 | a TLA+ "PASS" explored 0 states | vacuous |
| F5 | 6 of 11 NoGo ledger numbers | do not reproduce |
| F6 | a "PROVEN correct" CDCL solver | does not terminate on `x ∧ ¬x` |

Also produced: the one structural observation of value -- that a single-system
lower bound *does* suffice for NP ≠ co-NP (`TargetReductionA.tla`, 244 states,
PASS).

**Known gap:** R52-R72 were never committed to git and are only partially
recoverable. See `../NP_vs_coNP_Complete_Archive.md` §13.

## Phase P5 -- Re-verification and publication
**Period:** 2026-10-07 .. 2026-12-06  *(system clock during runs + session dates)*
**Rounds:** R80-R83

- All TLA+ modules re-executed from scratch: 17 modules, 4 negative controls,
  exit 0 (R74 re-run).
- Full-state validation sweep: **19 gates, 0 failures** (`R80_validate.py`).
- The record reorganized for publication (`docs/publication/`).
- The archive document written (`docs/NP_vs_coNP_Complete_Archive.md`).

---

## Where the timeline ends

The last verified state: **`NP ≠ co-NP` remains OPEN**, and the smallest exact
statement of the target is *Frege is not polynomially bounded*.

The collaboration is still growing -- more than 15 language models so far.
