# NP vs co-NP

**An experimental application of the PTRR research programme to propositional
proof complexity.**

A research repository containing code, lemmas, proofs, results, logs, and the
publication record of a multi-round investigation into the `NP vs co-NP`
problem.

**Author and research director:** Ziad Salah (Zierax)
**Research programme:** PTRR -- https://doi.org/10.5281/zenodo.18873773
**License:** Axiom Public License 1.0 (see `LICENSE`)

---

## Table of contents

| § | Section |
|---|---|
| 1 | What is in this repository |
| 2 | Quick start |
| 3 | Repository layout |
| 4 | The research |
| 5 | How the methodology works |
| 6 | Verification and gates |
| 7 | What is known and what is open |
| 8 | Collaboration |
| 9 | Contributing and AI agents |
| 10 | Citation |
| 11 | Disclaimer |

---

## 1. What is in this repository

The repository is a *complete research record*, not only a paper. It holds:

- **Code** -- SAT solvers, invariant computations, TLA+ specifications, audit
  harnesses, and the scripts that produced every number in the record.
- **Lemmas and proofs** -- hand proofs, machine-checked TLA+ modules, and
  written arguments, each labelled by evidence class.
- **Results** -- logs, tables, and harness outputs, including the ones that
  *failed*.
- **The publication** -- `docs/publication/` (the organized form) and
  `docs/ALL.md` (the full technical record).

The guiding rule of the repository is that **a claim without a reproducible
check is not a result**. Many of the recorded rounds exist precisely to
retract claims that did not survive that rule.

## 2. Quick start

Requirements:

- **Python 3.9+** for the Python gates. No third-party packages.
- **Java 11+** *only* for the TLA+ gates (optional; `tla2tools.jar` is fetched
  by `tools/fetch_tla.sh`).

```bash
# the Python verification gates (core)
python R73_regression.py          # 7 gates, exit 0
python R76_uniformity_gap         # exhaustive, exit 0
python R73_dpll_bruteforce.py      # reproduces the original solver defect
python R73_validate_ref_sat.py     # validates the repaired solver

# the TLA+ gates (need Java)
bash R74_tla_audit.sh              # exit 0
# on Windows, if your shell has no Java:
#   wsl -e bash R74_tla_audit.sh
```

Nothing in the repository requires a particular machine, path, or OS. All
paths are relative.

## 3. Repository layout

```
.
├── README.md                     this file
├── LICENSE                       Axiom Public License 1.0
├── AGENTS.md                     operating instructions for AI agents
├── CITATION.cff                  citation metadata
│
├── docs/
│   ├── ALL.md                    the complete technical record
│   ├── ARCHIVE.md                the long-form archive
│   └── publication/              the organized, publishable form
│       ├── README.md  INDEX.md  PTRR.md  ATTRIBUTION.md
│       ├── METHODOLOGY.md  TIMELINE.md
│       ├── 01_problem/  02_findings/  03_verification/  04_appendix/
│
├── tla/                          TLA+ specifications (machine-checked)
│   ├── IPSModel.tla  CookReckhow.tla  AC0FregeToIPS.tla  ...
│   ├── TargetReductionA.tla      the corrected target (Frege suffices)
│   └── NegCtrl*.tla             negative controls (must fail)
│
├── tools/                        TLC runner scripts
├── tlc_*.log                     TLC outputs
│
├── ref_sat.py                    the single validated SAT solver
├── legacy_psi_dpll_buggy.py      the pre-audit defective solver (preserved)
├── R73_*.py  R76_*.py             audit and verification harnesses
└── psi_*.py  perm_*.py  ...      the research scripts
```

## 4. The research

The problem, in one sentence: **can every tautology be proved short in one
fixed propositional proof system?**

By Cook-Reckhow (1979), `NP = co-NP` iff such a system exists. By the
p-simulation theorem (Reckhow 1979), every complete system is simulated by
Frege -- so it is enough to show that **Frege** is not polynomially bounded.

The record studies the standard hard families (Tseitin, pigeonhole, lifted
Tseitin) against the standard systems (Resolution, Polynomial Calculus,
`AC⁰`-Frege, `AC⁰[p]`-Frege, Frege, Extended Frege) and records exactly where
each method stops.

The full account is `docs/publication/THE_PROBLEM.md` and `docs/ALL.md`.

## 5. How the methodology works

Research proceeds in numbered **rounds**. Every claim carries exactly one
evidence label:

| label | meaning |
|---|---|
| **[cited]** | a theorem from the literature |
| **[proven]** | proved within this repository |
| **[reproduced]** | a committed script re-ran and matched ground truth |
| **[machine-checked]** | verified by TLC on a finite model |
| **[open]** | unresolved |
| **[unverified]** | could not be checked -- always stated, never hidden |

The rules enforced:

1. No SAT-status claim without validating the solver against brute force.
2. A verdict must be falsifiable -- a solver must be able to say "unknown".
3. A constant is not a computation.
4. Cross-round consistency is a test.
5. No numeric claim enters the record unless a committed script reproduces it.
6. **A check that cannot fail is not a check** -- every gate has a negative
   control that must fail.
7. A skip is not a pass.

See `docs/publication/METHODOLOGY.md`.

## 6. Verification and gates

| Harness | Exit | Meaning |
|---|---|---|
| `R73_regression.py` | 0 | 7 gates; G7 fails if the legacy defect stops reproducing |
| `R73_dpll_bruteforce.py` | 0 | the original defect, reproduced on demand |
| `R73_validate_ref_sat.py` | 0 | 11,522 exhaustive + 400 seeded instances |
| `R76_uniformity_gap.py` | 0 | 456,417 models enumerated |
| `R74_tla_audit.sh` | 0 | 17 TLA+ modules + 4 controls |
| `R75_claim_ledger.py`* | **1** | a failure report: 6 of 11 ledger numbers do not reproduce |
| `R78_audit_a2_solvers.py`* | **1** | finds a non-terminating CDCL solver |

\* exits 1 **by design** -- the non-zero code *is* the finding. A gate that only
ever passes proves nothing.

## 7. What is known and what is open

**Open:** `NP vs co-NP`. No proof either way exists in this repository, and
none exists anywhere.

**Established in the record** (with evidence): a barrier map showing where each
known technique provably stops, and a machine-checked reduction of the target
to a single classical statement (Frege lower bounds).

**Retracted in the record:** a SAT solver that was wrong on 31.3 % of instances,
a results table wrong in 4 of 6 rows, a TLA+ "PASS" that explored zero states,
and 6 of 11 numbers in the NoGo ledger. All are documented in
`docs/publication/04_appendix/CORRECTIONS.md`.

## 8. Collaboration

This is a collaborative human-AI research effort **involving more than 15 large
language models**, with the set still growing, directed and organized by Ziad
Salah. No language model is an author of the record. See
`docs/publication/ATTRIBUTION.md`.

## 9. Contributing and AI agents

AI coding agents working in this repository **must read `AGENTS.md` first**. It
fixes the operating rules: never overwrite the record, always validate against
an oracle, always provide a negative control, and always state what could not
be verified.

## 10. Citation

```bibtex
@misc{salah2026npvsconp,
  author       = {Ziad Salah (Zierax)},
  title        = {NP vs co-NP: An Experimental Application of PTRR to Proof Complexity},
  year         = {2026},
  note         = {Research programme: PTRR, https://doi.org/10.5281/zenodo.18873773},
  howpublished = {\url{https://github.com/Zierax/NP-vs-coNP}},
}
```

---

## 11. Disclaimer

**This repository is an experimental application of PTRR to a complex domain.**

**The author does not prove, and does not claim, any achievement or progress on
NP vs co-NP, or on any mathematical problem related to it, from this
repository.** Nothing here constitutes a proof, a disproof, or an advance on
`NP vs co-NP`, on Frege lower bounds, or on any other open problem. The problem
remains **open**.

What the repository records is a practical experiment in human-AI
collaboration under PTRR: a boundary map of where known methods stop, a set of
audits that retract claims which did not reproduce, and a verification apparatus
that enforces that standard. These are methodological outputs -- they are not
mathematical progress on the problem, and must not be cited as such.

PTRR is the research programme of Ziad Salah (Zierax):
https://doi.org/10.5281/zenodo.18873773.
