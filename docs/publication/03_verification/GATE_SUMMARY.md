# Gate Summary

Every gate below is executable. Verdicts are the actual exit codes observed.

## TLA+ / TLC gates (`R74_tla_audit.sh`, exit 0)

| Module | Verdict | States | Purpose |
|---|---|---|---|
| `IPSModel` (F_2) | PASS | 8 | F_p-IPS soundness + completeness |
| `IPSModel` (F_3) | PASS | 27 | same, field F_3 |
| `CookReckhow` | PASS | 256 | p-bounded pps ⟺ NP = co-NP |
| `AC0FregeToIPS` | PASS | 256 | Grochow-Pitassi bridge |
| `EGLTChain` | PASS | 2 | NoGo chain (pivot since shown dead) |
| `IPSFermatBlock` | PASS | 9 | Fermat closure leaf |
| `AC0pFregePermChain` | PASS | 4 | LuST26 pivot chain |
| `FullChain` | PASS | 6 | unified chain |
| `PHPThresholdReal` | PASS | 18 | width-2 threshold (replaces the vacuous `PHP_PermLB_Bridge`) |
| `UniformityGap` | PASS | 65,536 | uniformity gap sufficiency |
| `UniformityGap_C2strict` | VIOLATION | -- | necessity fails (the certificate) |
| `TargetReductionA` | PASS | 244 | `Frege not p-bounded ⇒ NP ≠ co-NP` |
| `NegCtrlTarget` | VIOLATION | -- | control: premise removed, check must fail |
| `NegCtrl1` | VIOLATION | -- | control: column-distinctness dropped |
| `NegCtrl2` | VIOLATION | -- | control: wrong threshold |
| `NegCtrlUniformity` | VIOLATION | -- | control: corrupted Goal |
| `PHP_PermLB_Bridge` | PASS | **0** | **VACUOUS** -- kept only as evidence of the defect |

**A PASS with 0 states is not a PASS.** The audit enforces `states ≥ 1` for every
gate it accepts, and the only 0-state module is explicitly expected to be
0-state.

## Python gates

| Harness | Exit | Content |
|---|---|---|
| `R73_regression.py` | 0 | 7 gates (G1-G7); G7 fails if the legacy defect is no longer reproducible |
| `R73_dpll_bruteforce.py` | 0 | the original solver defect, reproduced on demand |
| `R73_audit_dpll_soundness.py` | 0 | solver-independent witnesses; cross-round table |
| `R73_validate_ref_sat.py` | 0 | 11,522 exhaustive + 400 seeded instances |
| `R73_correct_dpll_and_R63.py` | 0 | reference DPLL exact; category-error analysis |
| `R76_uniformity_gap.py` | 0 | 456,417 exhausted models; C1 holds, C2 refuted |
| `R77_width2_boundary.py` | 0 | width-2 boundary; 1 claim declared UNRESOLVED |
| `R75_claim_ledger.py` | **1** | failure report: 6/11 numbers do not reproduce |
| `R78_audit_a2_solvers.py` | **1** | finds CDCL non-termination |

## The rule these gates encode

> **A check that cannot fail is not a check.**

Three consequences appear repeatedly in this record:

1. Every positive gate has a negative control that must FAIL.
2. A gate whose oracle is hand-written is suspect -- the oracle itself must be
   validated (this failed twice in the record, R73 §23.11 and R77 §27.4).
3. Gates that exit non-zero by design are marked as such, so a red result is
   never silently normalised.

## Final sweep

```
python R80_validate.py
RESULT: 19 gates PASS, 0 FAIL
```
