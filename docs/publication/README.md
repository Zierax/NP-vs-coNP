# NP vs co-NP: A Verified Boundary Map

**A multi-round proof-complexity investigation, with every claim checked against ground truth.**

---

## What this is

This is a **negative-result and frontier-map** research artifact about the
`NP vs co-NP` problem. It does **not** prove `NP = co-NP` or `NP ≠ co-NP`.
Neither does anything else: the problem has been open for roughly five decades.

What it *does* contain:

1. **An exact map of the barriers.** For every standard technique applied to
   the natural hard families (Tseitin, pigeonhole, lifted Tseitin), this record
   states precisely where the technique provably stops, and why.
2. **One machine-checked reduction of the target.** The problem is reduced to a
   single classical statement -- *Frege is not polynomially bounded* -- and that
   reduction is verified by TLC (`TargetReductionA.tla`, 244 states) with a
   negative control proving the check is not vacuous.
3. **An audit of itself.** The later rounds re-ran every earlier numeric claim
   against ground truth and **retracted the ones that failed**. Several did.

## The one-line honest status

> **`NP ≠ co-NP` remains OPEN.** What is proved here is what *cannot* be proved
> with current methods, and what *exactly* would have to be proved instead.

## Why publish a negative result

Because the record of *where methods fail* is the only durable part. A claimed
proof of a 50-year-open problem is nearly always wrong; a precise statement of
"this method stops exactly here, for this reason, verified by machine" is
checkable and reusable. Every claim in this archive is either [cited],
[proven], [reproduced], or [machine-checked] -- and anything else is marked
[open] or [unverified].

## Start here

| Document | Contents |
|---|---|
| `PTRR.md` | the research programme this applies, and its DOI |
| `ATTRIBUTION.md` | authorship, the multi-model collaboration, citation |
| `METHODOLOGY.md` | how rounds work and what counts as evidence |
| `TIMELINE.md` | the research from the beginning, by phase |
| `01_problem/THE_PROBLEM.md` | definitions, Cook-Reckhow, why it is hard |
| `02_findings/FINDINGS.md` | the verified findings, F1-F8 |
| `02_findings/THE_TARGET.md` | the corrected target and why it is correct |
| `03_verification/HOW_TO_REPRODUCE.md` | exact commands, expected exit codes |
| `03_verification/GATE_SUMMARY.md` | every gate and its current verdict |
| `04_appendix/GLOSSARY.md` | every term and system used |
| `04_appendix/CORRECTIONS.md` | every retraction, in order |

## Attribution in one line

Directed by **Ziad Salah (Zierax)** under the **PTRR** research programme
(https://doi.org/10.5281/zenodo.18873773), as a collaborative human-AI effort
with **more than 15 large language models**. Licensed under the **Axiom Public
License 1.0**. **No achievement or progress on NP vs co-NP is claimed.**

## Reproduce it in one command

```powershell
cd "RLTESTS\N vs NP"
$env:PYTHONIOENCODING="utf-8"
python R80_validate.py        # 19 gates, exit 0
```
