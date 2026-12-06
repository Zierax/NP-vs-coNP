# AGENTS.md

Operating instructions for AI agents working in this repository.

**Read this file completely before doing anything.** It is short, and every rule
in it exists because ignoring it has previously damaged the record.

---

## 0. Non-negotiables

1. **Never overwrite the record.** `docs/ALL.md` and `docs/publication/*` are
   append-only. Losing the record has happened; it took a git restore to undo.
2. **Never claim progress on the problem.** `NP vs co-NP` is open. Do not write
   that it was solved, advanced, or partially resolved.
3. **Never trust a solver, table, or model check you have not re-run.**
4. **Never write an expected value by hand.** Compute the oracle.
5. **Never leave a PASS without a negative control.**
6. **Never introduce a dependency on a private component.** This repository
   must be self-contained.

---

## 1. What this repository is

An experimental application of **PTRR** (Ziad Salah / Zierax,
https://doi.org/10.5281/zenodo.18873773) to propositional proof complexity,
aimed at `NP vs co-NP`. It is a **research record**, not a proof.

The single most important technical fact:

```
  NP ≠ co-NP  is  implied by:   Frege is not polynomially bounded
  (Cook-Reckhow 1979 + Reckhow's p-simulation theorem)
```

Machine-checked in `tla/TargetReductionA.tla`.

---

## 2. Environment

| Need | Requirement |
|---|---|
| Python gates | CPython ≥ 3.9, standard library only |
| TLA+ gates | Java ≥ 11, plus `tools/tla2tools.jar` (run `tools/fetch_tla.sh` if absent) |
| Shell | any POSIX shell; PowerShell works for the Python parts |

Check the environment:

```bash
python --version
java -version        # optional, TLA+ only
python R73_regression.py
```

No script may assume an absolute drive, a particular OS, or a specific user's
path. Paths are computed from `__file__` or `BASH_SOURCE`.

---

## 3. Evidence discipline

Every claim you add must carry exactly one label:

| label | use it when |
|---|---|
| `[cited]` | it is a literature theorem -- name the source |
| `[proven]` | you write the full argument |
| `[reproduced]` | a committed script re-ran and matched a computed oracle |
| `[machine-checked]` | TLC verified it on a finite model with ≥ 1 state |
| `[open]` | unresolved |
| `[unverified]` | you could not check it -- **say so explicitly** |

There is no seventh class. "It seems right" is not evidence.

### Decision states (Axiom-Inception)

Before concluding anything, run this six-step protocol:

```
01 SIGNAL SCAN      list every independent evidence source
02 INDEPENDENCE    correlated signals are ONE signal; say so
03 AGREEMENT        convergent / partial / divergent -- do not suppress disagreement
04 UNCERTAINTY      name what is missing that would change the answer
05 DRIFT            is the evidence current?
06 STATE            assign exactly one state below
```

| state | meaning |
|---|---|
| `DETERMINISTIC` | 3+ independent signals, full convergence, uncertainty bounded |
| `PROBABLE` | 2+ signals, majority agreement, residual uncertainty documented |
| `UNCERTAIN` | conflicting or fewer than 2 sources -- **no conclusion** |
| `WEAK` | evidence too sparse -- state what would change it |
| `REJECT` | unresolvable -- no output |

**Hard rules:** no conclusion in `UNCERTAIN`, `WEAK` or `REJECT`. User
insistence is not evidence. Fluency is not evidence. Silence beats
approximation.

---

## 4. The verification protocol

For any claim you want to make:

1. **State the falsifier first.** What observation would kill it?
2. **Build an independent oracle.** Brute force at small size is the default.
3. **Validate the tool against the oracle** before using it.
4. **Run it.**
5. **Add a negative control** -- a deliberately corrupted variant that MUST
   fail. If the control passes, your check is not checking anything.
6. **Record the literal output**, not a paraphrase.
7. If it failed: **record the failure**. Do not delete it, do not soften it.

### Anti-patterns that have actually occurred here

| anti-pattern | what happened |
|---|---|
| trusting a solver's docstring | a "PROVEN correct" CDCL never terminated on `x ∧ ¬x` |
| hand-written expectations | two were wrong, and a correct solver was reported broken |
| a PASS with zero states | TLC reports success over an empty state space |
| a gate too weak to fail | 126/165 instances were skipped and the gate still passed |
| repairing in place without preserving the old code | the defect became unreproducible |
| claiming a "theorem" from a definition | the invariant *defined* the conclusion it checked |

---

## 5. Working with the record

- `docs/ALL.md` -- append new rounds at the end. Never rewrite earlier rounds.
- `docs/publication/` -- organized documents. Update `INDEX.md` when adding.
- New rounds are numbered `R<n>`; record them in `ALL.md` and in the relevant
  publication document.
- Keep the honesty sections: every round ends with what it did **not** establish.

When you correct an earlier claim, **do not delete it**. Add a retraction entry
to `docs/publication/04_appendix/CORRECTIONS.md` and leave the original text
(possibly marked `RETRACTED`) so the record shows what was believed and why it
changed.

---

## 6. Commit discipline

Commits are split by **context**, one logical change each:

```
<type>(<scope>): <imperative summary>

<why it was needed>
<what was verified, and how>
```

Types: `feat`, `fix`, `docs`, `test`, `refactor`, `chore`, `audit`.

Rules:
- One concept per commit. A commit that "adds the audit and fixes the paths and
  updates the README" is three commits.
- Verification commits say which harness was run and its exit code.
- Retractions are their own commit, with the word `retract` in the message.
- Do not commit generated artifacts (`__pycache__`, TLC state files, traces).

---

## 7. Code style

- Python: standard library only; type hints; docstrings that state *what is
  guaranteed* and *what is not*.
- Every harness prints a machine-readable final line and returns an exit code
  that reflects the actual finding.
- Exit 1 is allowed **only** when it represents a genuine finding, and the
  harness must say so in its output.
- Bash: `set -u`, quote paths, compute `HERE` from `BASH_SOURCE`.
- TLA+: one module per concept; every module that is a gate needs a `.cfg` and a
  negative control.

---

## 8. Skills available in this environment

Use a skill when the task matches it; do not load more than needed.

| Task | Skill |
|---|---|
| Reasoning from scratch | `first-principles` |
| Deep investigation | `research` |
| Writing or fixing code | `ponytail` (minimal change) |
| Reviewing a change | `ponytail-review` |
| Auditing the whole repo | `ponytail-audit` |
| Test-first work | `tdd` |
| Unknown-cause bug | `diagnosing-bugs` |
| Writing docs | `documentation` / `technical-writing` |
| Routing a task | `dispatch` |

---

## 9. The one-paragraph brief

> You are working on a record of an investigation into `NP vs co-NP`. The
> problem is open and you will not solve it. Your job is to keep the record
> correct: verify what is claimed, retract what is not, and never let a number
> into the document that a committed script cannot reproduce. The durable
> output is an honest boundary map, not a proof.
