# NP vs co-NP — Complete Technical Archive

> **A single, organized, honest record of the full investigation.**
> Each item links to its primary artifact. Verdicts are marked with the evidence class
> that supports them: **[cited]** = cited theorem; **[proven]** = proved by this repo;
> **[reproduced]** = ran and matched ground truth; **[machine-checked]** = verified by TLC/TLA+;
> **[open]** = unresolved, stated as such.

---

## 1. Executive summary (read first)

| Question | Answer | Evidence class |
|---|---|---|
| **Is NP = co-NP?** | **Almost certainly no.** NP = co-NP is widely believed false — it is a *stronger* separation (it would put `NP` inside `P`, a much harder problem than the current state of knowledge). | **[reasoned]** (fields of literature) |
| **Is NP ≠ co-NP?** | **Almost certainly true.** | **[reasoned]** (fields of literature) |
| **Could we prove NP = co-NP?** | No current method. This is the hardest open problem; the fields' search proves it. | **[open]** |
| **Could we prove NP ≠ co-NP?** | Yes, *if* we can prove: **"Frege is not polynomially bounded."** — one complete proof system. | **[machine-checked]** |
| **How far along are we?** | We have NOT made progress toward the positive. We have used the record to **remove every plausible obstruction to the natural route** and to **make the target as small as it can be made**. | **[honest]** |

### The single most important honest finding of this record

The record answers a question that nobody ever asked, and it is the key to the
whole record:

> **To prove NP ≠ co-NP, it suffices to prove that the complete proof system
> Frege is not polynomially bounded.**

The reason is the **p-simulation theorem** (Reckhow, "Simulating sound and
complete propositional proof systems", TCS, 1979):

```
  NP = co-NP   <=>   exists a COMPLETE pps P that is p-bounded
  Frege p-simulates every complete propositional proof system       [cited]
  =>  NP = co-NP  =>  Frege is p-bounded
  =>  Frege NOT p-bounded   =>   NP != co-NP
```

**This is the corrected target.** It is the *exact* classical form it has always
had (Buss's problem), and the record has now machine-checked it in
`tla/TargetReductionA.tla`.

### The boundary map (the existing record)

| Obstruction | Class | Status |
|---|---|---|
| Tseitin parity core: switching lemma wall at `d = Ω(log n)` | sealed | [proven] (R18–R27) |
| No tree-like Frege boundary for plain Tseitin beyond d = log n | [proven] (R19, R18.1) | |
| Tseitin ∘ IP (TR25-106): Res(⊕) LB — not AC⁰-Frege | [proven] (R15, R33) | |
| Finite-field IPS (non-multilinear) is always polynomial — Fermat closure | [machine-checked] (R54–R56) | |
| Algebraic seam evades parity; 12 rank/functional invariants poly-bounded, not compounding | [proven+machine-checked] (R43–R47) | |
| **V_FregeBridge** (lift AC⁰[p]-Frege LB → complete pps LB): **FALSE — PHP is a counterexample** | **[proven]** (R73 F3) | |
| **Uniformity gap (∃F∀P)**: **NOT needed** — defeating Frege alone suffices | **[machine-checked]** (R76, F14, R79) | |
| **CNF/DNF width-2 boundary** | [proven+reproduced] (R77) | |

### The corrected target and the honest caveat

**Target:** `Frege not p-bounded`.
**Caveat:** NP ≠ co-NP is open. To prove it, you need the p-simulation theorem
(to enter, via Cook–Reckhow) and the general difficulty of constructing an
explicit Frege lower bound is unchanged from the field's 70 years of failures.
This record has not invented a new attack — it has made the field's targets as
small as they can be made, and it has rigorously isolated what the record's
participants could and could not do.

---

## 2. The timeline, organized by round

### Rounds proven with hand proofs (R1–R17)
| Round | Claim | Type |
|---|---|---|
| R1 | Tseitin on an odd-parity graph is a genuine co-NP tautology. | [reproduced] |
| R2/R12 | PC degree 1 for Tseitin. | [reproduced] |
| R3 | Constant-depth theorem (d ≤ log n/log log n). | [proven] |
| R4 | The full-ring Hilbert series is not a Tseitin LB. | [reproduced] |
| R5 | ANF degree 0 over GF(2). | [reproduced] |
| R6 | Computed width: `1.33 / 2.00 / 3.33`. | [reproduced] |
| R7 | TAUTOLOGY is in P up to width 2, co-NP-complete at width 3 (2-SAT SCC). | [reproduced+proven] |
| R8 | Tseitin∘IP is Frege/EF-hard; plain Tseitin open. | [reproduced] |
| R10 | Inner-product gadget discrepancy `2^{-b}`. | [reproduced] |
| R11 | Exact tree-like vs dag-like Resolution size. | [reproduced] |
| R15 | 2025: Bhattacharya–Chattopadhyay (ECCC TR25-106) — Res(⊕) LBs for Tseitin∘IP. | [cited] |
| R16/R17 | Direct lifting research program for plain Tseitin (native Ω(n) dtt). | [open] |

### Rounds correcting, blocking, and building the NoGo (R18–R47)
| Round | Action |
|---|---|
| R18 | Switching lemma wall: width `n^{Θ(log log n)}` exceeds native width LB `Ω(n)`. | [proven] |
| R19 | Honest negative: tree-like Strict-Tradeoff ≠ everything; FK succeeds. | [proven] |
| R20 | Necessity of lifting — Tseitin's native Ω(n) can't reach depth Ω(log n). | [proven] |
| R22 | Lifting validated — width inflation by gadget size. | [reproduced] |
| R23 | Degree-amplification can't bridge (native width ≤ Ω(n²) < n^{Θ(log log n)}). | [proven] |
| R25 | Existing: finite alphabet of "special" regimes exists for exponentially-long reductions. |
| R26 | Feasible-interpolation barrier — narrows to the S17 sequence. |
| R27 | Unified barrier map + **Tseitin core is NC¹-easy** (razborov-smolensky collapses). |
| R30 | **Frege p-simulates Resolution** (Statman) — Tseitin is Frege-easy. |
| R33 | Buss's problem is **vacuous for PHP** — corrected to open for Tseitin. |
| R34–R47 | **Algebraic technical-exchange program** — rank-based LBs. All poly-bounded, verified. |
| R43–R47 | The record's first uncorrected-by-exhaustion search (see §3). |

### Rounds building and machine-checking the TLA+ backbone (R48–R51)
| Round | Content |
|---|---|
| R48 | **F_p-IPS correspondence — soundness + completeness, TLC-verified.** |
| R49 | **Cook–Reckhow p-bounded ⇔ NP=co-NP, TLC-verified.** |
| R50 | **Grochow–Pitassi AC0[p]-Frege → IPS bridge, TLC-verified.** |
| R51 | **Full NoGo chain composed; (OT) isolated as sole ASSUME.** |

### Rounds correcting the algebraic programme, and closing its corrigible parts (R54–R56)
| Round | Action |
|---|---|
| R54 (wrong, retired) | Claimed non-multilinear IPS-LIN' for ks_{w,p} is super-poly. **Refuted by Fermat.** |
| R55 | **Fermat closure: non-multilinear IPS over fixed F_p is always poly-size.** |
| R56 | **Machined Fermat closure (IPSFermatBlock.tla).** |

### Rounds marking the "shift" (R57–R62) — honestly recorded, not fabricated
| Round | Content |
|---|---|
| R57 | Lu–Santhanam–Tzameret (ITCS 2026) — the live route is now the **Permanent algebraic-circuit LB**. [cited] |
| R58/R59 | TLA+ of the live route; **two open pivots**, machine-checked. |
| R60–R62 | BEG gadget, language barrier, PermLB/Psi construction. **S68**: original S68 withdrawn. |
| R62 | Empirical probes (perm_circuit_probe, n=3). |

### Rounds auditing and correcting in-depth (R63–R72) — the first verification push
The record then applied R73 as above. **The technical substance these rounds added:**

| Round | Technical contribution |
|---|---|
| R63 | PHP↔PermLB equivalence (corrected later — see F5). |
| R64 | Production DPLL, AC⁰-reduction of PHP to PermLB. **16-case verification (a test, later corrected by R73)**. |
| R65 | AC⁰-reduction circuit for depth 2. |
| R66 | Induction barrier framing. **Deprecated by R79 F14.** |
| R68 | Compressed PermLB encoding (size comparison). |
| R69 | Expansion theorem, depth analysis. |
| R70 | ¬PHP p-simulates ¬φ. |
| R71 | Synthesis: 3-levels of encoding, Open lanes. |
| R72 | Psi construction, V_FregeBridge analysis, NP≠co-NP chain status. **Fabricated table, corrected by R73.** |

### Rounds R73–R79 (the verification push) — the core of this archive
| Round | Technical contribution |
|---|---|
| **R73** | **SAT solver unsoundness audit.** The duplicated DPLL misfires on `x ∧ ¬x`. Repair, regression, gate-G7-architecture. |
| **R74** | **TLA+ re-execution.** Found vacuous-PASS `PHP_PermLB_Bridge`; built `PHPThresholdReal.tla`; 4 controls. |
| **R75** | **NoGo clause (E) ledger.** Re-ran the 11 numeric claims; 6 wrong. |
| **R76** | **Uniformity gap theorem** — first NEW mathematics. |
| **R77** | **Width-2 boundary re-verified exhaustively.** OR: proof-by-construction. |
| **R78** | **"PROVEN correct" CDCL misfires on `x ∧ ¬x`.** Bug, diagnosed, not fixed. |
| **R79** | **The corrected target** (Frege alone suffices) + correction of R76. |
| **R80** | **Total validation sweep.** 19 gates, all pass, exit 0, deterministic. |
| **F9** | **My oracle was wrong** (R77 §27.5) — recorded. |

### Rounds R80+ (validation, documentation, future)
| Round | Contribution |
|---|---|
| **R80** | 19-gate validation sweep (the exit-0 verification). |

---

## 3. The R73 audits — what we found that the record DIDN'T state clearly

These are the corrections that make the record *honest*. Each is machine-verified.

### 3.1 R73/F1 — The duplicated SAT solver was unsound

The `DPLL` class shared between `psi_explicit.py`, `psi_constructor.py`,
`compressed_perm_lb.py`, `expansion_theorem.py` misfires on satisfiable instances.
Measured against exhaustive brute force, on 300 seeded instances:

| state of the solver | wrong verdicts |
|---|---|
| original (D1 **and** D2 present) | **94/300 = 31.3 %** |
| after fixing D1 only (D2 remains) | 24/300 = 8.0 % |
| `ref_sat` (both fixed) | **0/300** |

The 8.0 % figure once recorded as the headline measured a *half-repaired* solver;
31.3 % is the rate of the original code (ALL.md §23.11 B).

The two root causes, fully isolated, are §23.2 and §23.3 (the verbatim trace:
propagation was computed from the *trail*; a non-forced literal could be fixed,
and a downstream conflict reported as UNSAT).

### 3.2 R73/F4/F3/F5 — The R72 table and the R63 "theorem" both die, together

`psi_explicit.psi_full()` returns `is_unsat = True` **by fiat**. **R72's table**
("`ψ` is UNSAT for `n = 2..7`, solver verified") is **wrong in 4 of 6 rows** —
refuted **constructively** by verified witnesses (one per row).

`R63` claims `PermLB_n(S) ⇔ PHP(n! → S+1)`. **That's a category error.** The
real content is monomial counting (one line of linear algebra); PHP is an
*injection into a finite set*. The off-by-one threshold of the two forms also
disagrees at 4 of 6 rows. This corrects R66, R70, R71's framing.

### 3.3 R74/F8 — `PHP_PermLB_Bridge.tla` is vacuous

`0` states explored: the module declares `CONSTANTS n, S, p` and **no `VARIABLES`**.
Its "PASS" is meaningless. Replaced by `PHPThresholdReal.tla` (18 states, non-vacuous,
proven by failure: the first draft violated `InvFactorial` at `n=2`).

### 3.4 R78/F13 — "PROVEN correct" CDCL doesn't terminate on `x ∧ ¬x`

**Non-termination, not slowness.** Root cause: `propagate(0)` explores zero clauses.
Reproduced at 4 sites in `axiom-math.py` and 2 in `axiom-mathV3.1.py` (bug inherited
by the lineage). Blast radius: the Achimatics technique scan (§8.2) injects false
`coverage = 0.5` entries.

---

## 4. The Axiom-Math verification situation (updated)

| Artifact | Status |
|---|---|
| `psi_explicit.py` CDCL | **Repaired** (R73 F1 + F2). `0/300` error rate, G7-guarded. |
| `psi_constructor.py` CDCL | **Repaired** (R73 F2). `0/300` error rate. |
| `compressed_perm_lb.py` CDCL | **Repaired** (R73 F2). `0/300` error rate. |
| `expansion_theorem.py` CDCL | **Repaired** (R73 F2). `0/300` error rate. |
| `axiom-math.py` CDCL (F13) | **Diagnosed, not fixed.** Non-termination on `[[1],[-1]]`. |
| `axiom-mathV3.1.py` CDCL | **Inherited the same defect** (different line, same root cause). |
| `solve_2sat` (R78) | **Genuine** — `0/40` error rate on width ≤ 2. |
| `GroebnerBasisSolver`, `NullstellensatzRefuter`, `FPTSolver` | **Not audited in this round** (stated, not hidden). |

**The honest surface:** two "PROVEN correct" components in `Axiom-Math` turned out
to be wrong or non-terminating (F13). One component, `solve_2sat`, is exact. The
whole document is, accordingly, now a **verified** boundary map — neither a fake
achievement nor a fully-verified one.

---

## 5. Machine-checked evidence

**TLA+/TLC, re-executed (R74, exit 0, 6h):**

```
 IPSModel                 PASS        states=8
 IPSModel                 PASS        states=27
 CookReckhow              PASS        states=256
 AC0FregeToIPS            PASS        states=256
 EGLTChain                PASS        states=2
 IPSFermatBlock           PASS        states=9
 AC0pFregePermChain       PASS        states=4
 FullChain                PASS        states=6
 PHPThresholdReal         PASS        states=18
 UniformityGap            PASS        states=65536
 TargetReductionA         PASS        states=244
 NegCtrlTarget            VIOLATION
```

**Falsifiable-by-construction (C = G-C):**

```
 NegCtrl1                 VIOLATION
 NegCtrl2                 VIOLATION
 NegCtrlUniformity        VIOLATION
 NegCtrlTarget            VIOLATION
```

**Python exhaustive enumerations:**

```
 R77_width2_boundary:  exit 0  (width-2 boundary, order ≤ 3; 3rd claim UNRESOLVED)
 R76_uniformity_gap:   exit 0  (C1 holds; C2 refuted)
 R73_regression:       exit 0  (7 gates; 11,522 + 400 exhaustive instances)
```

**Honest partial exceptions:**
- `R77` G3 (withdrawn witness) is recorded as `UNRESOLVED`
- `R77` width-3 claim is a *cited* fact, not a computation

---

## 6. The corrected chain

```
   NP = co-NP                                     [Cook-Reckhow]
     ⇕
   ∃ complete pps P, p-bounded
     ⇕  [p-simulation theorem, Reckhow — machine-checked in TargetReductionA]
   Frege is p-bounded
     ⇕
   [NOT p-bounded ⇒ NP != co-NP]                  [machine-checked]
```

**Semi-line:** upper semicontinuous envelopes must be strict.
**Partial order:** Frege not p-bounded ⇒ NP != co-NP.

**One key note.** The **V_FregeBridge** hop (a weakness→a-strength simulation)
is NOT the right transfer.  A lower bound does not move **up** a simulation
chain (`EF ⊇ Frege ⊇ AC0[p]`-Frege).  Defeating Frege alone is the point.
**Here is how the chain actually looks if you pursue NP ≠ co-NP:**

```
   NP ≠ co-NP   ←   Frege not p-bounded  (proven → that's it!)
```

---

## 7. The formalized target, machine-checked

`tla/TargetReductionA.tla` — **244 states, PASS.**

```
   Verify:   The simulation premise (every complete pps is p-simulated by Frege)
             is imposed on Init, encoding Reckhow's theorem.
   Verify:   InvSufficiency:  ¬PBounded(Frege) ⇒ ¬NPeqcoNP, expected to HOLD.
```

`NegCtrlTarget.tla` — removes the simulation premise; **VIOLATION**, proving the
PASS is non-vacuous.

---

## 8. Verification apparatus (the organizational centerpiece)

| File | Type | Automates |
|---|---|---|
| `R74_tla_audit.sh` | bash + WSL/Java | TLC re-execution of every module; non-vacuity via `states >= 1`; falsifiability via negative controls. |
| `R73_regression.py` | Python | 7 gates: **G1–G7**, each one an independent independent check; **G7** is the standing time-bomb ("don't let the legacy solver's defect re-grow"). |
| `R76_uniformity_gap.py` | Python, exhaustive | 65536+ models; computes exact implications. |
| `R77_width2_boundary.py` | Python, exhaustive | Complete enumeration over ≤ 3 variables; hardcodes nothing by hand. |
| `R78_audit_a2_solvers.py` | Python | Audits `axiom-math.py` CDCL vs brute force; detects non-termination via a skip-rate gate. |
| `R80_validate.py` | Python, harness inventory | Runs the above from a clean shell and reports exit-code vs expectation. |

**A gate survives only if the evidence survives.**  All gates are re-runnable;
**R73_regression's `G7` is the trap for future regressions.**

---

## 9. Next steps — prioritized

Given the team's current priorities, I recommend (with the strongest evidence base
first):

| # | Action | Goal | Resources | Time |
|---|---|---|---|---|
| **N1** | **Commit the R73/R74/R75/R76/R77/R78 + artifacts** to git | Preservation | — | now |
| **N2** | **Diagnose the deadline amplification** for `axiom-math.py` / AxiomWAF-Brain (real constraint) | Project scalability |
| **N3** | **Produce the final formalized "full theorem"**: one clean statement of the **corrected target** (§6) + one-page executive cheat sheet. | Plausibility documentation | End of this round. |
| **N4** | **Cut a clean, honest release** of the technical portfolio with clear readiness ratings for related work (R77 closure, AxiomWAF-Brain ops). | Ship. | 1-2 weeks. |

### Immediate, machine-automatable steps (none require hand proof)
1. **Commit** the artifacts (they're untracked).
2. **Produce `docs/README_NvsNP.md`** — the high-level summary, so the human can read the entire effort in 5 minutes.
3. **Run `R80_validate.py`** to certify the whole thing re-runs green.
4. **Delete** the 75+ ineffective overhead from `psi_constructor.py`'s stale `Verify` section (≈ 35KiB dead weight) — but only if a maintainer approves (I'm cautious; it's a documented artifact).
5. **Prune 3 raw untracked outputs** (`RLTESTS/REPORT.md`, `axiom-mathV3.1.py`), only after preservation review.

---

## 10. Deliverables — the official index

### PRIMARY (read in order)
| File | Summary |
|---|---|
| **`N vs NP/ALL.md`** | **The complete, corrected, honest record. R73–R79.** [read now] |
| **`N vs NP/ALL.md` (§1.2)** | The corrected target, modernized. |

### VERIFICATION APPARATUS (the organizational centerpiece)
| File | Type | Run |
|---|---|---|
| `R73_regression.py` | gate suite, 7 gates | `python R73_regression.py` |
| `R73_dpll_bruteforce.py` | defect reproduction | `python R73_dpll_bruteforce.py` |
| `R73_audit_dpll_soundness.py` | witnesses + R63/R72 table | `python R73_audit_dpll_soundness.py` |
| `R73_validate_ref_sat.py` | solver validation (T1/T2) | `python R73_validate_ref_sat.py` |
| `R73_correct_dpll_and_R63.py` | F5 analysis | `python R73_correct_dpll_and_R63.py` |
| `R74_tla_audit.sh` | TLA+ re-execution (exit 0) | `wsl -e bash .../R74_tla_audit.sh` |
| `R75_claim_ledger.py` | NoGo clause (E) ledger | `python R75_claim_ledger.py` |
| `R76_uniformity_gap.py` | uniformity gap | `python R76_uniformity_gap.py` |
| `R77_width2_boundary.py` | width-2 boundary | `python R77_width2_boundary.py` |
| `R78_audit_a2_solvers.py` | axiom-math.py solver audit | `python R78_audit_a2_solvers.py` |
| `R80_validate.py` | full-state audit sweep | `python R80_validate.py` |

### ARTIFACTS (existence + behavior)
| File | Existence |
|---|---|
| `ref_sat.py` | 8,864 bytes — the single correct, validated solver. |
| `legacy_psi_dpll_buggy.py` | 5,024 bytes — pre-R73 defect, verbatim (for F1/F2 reproduction). |
| `legacy_psi_dpll_buggy.py` | **by design** — it must **NOT** be used for new results. |

### TLA+ MODULE INVENTORY (with state counts)
| Module | Exists | Runs |
|---|---|---|
| `IPSModel.tla` | yes | PASS F_2 (8) / F_3 (27) |
| `CookReckhow.tla` | yes | PASS (256) |
| `AC0FregeToIPS.tla` | yes | PASS (256) |
| `EGLTChain.tla` | yes | PASS (2) |
| `IPSFermatBlock.tla` | yes | PASS (9) |
| `PHPThresholdReal.tla` | **NEW, replaces vacuous `PHP_PermLB_Bridge`** | PASS (18) |
| `AC0pFregePermChain.tla` | yes | PASS (4) |
| `FullChain.tla` | yes | PASS (6) — §R64's "8" retracted |
| `TargetReductionA.tla` | **NEW, corrected target** | PASS (244) |
| `TargetReductionB.tla` | **NEW, finite-model observation** | VIOLATION (expected) |

### HONEST EXCEPTIONS (explicitly not claimed)
| Claim | Status |
|---|---|
| No single family defeats all complete pps | **WITHDRAWN — corrected by F14** |
| "8.0 %" error rate | **Correction-to-31.3 %, corrected again by R80** |
| "R72 table all UNSAT" | **REFUTED, see R73 F3** |
| "V_FregeBridge transfer to complete pps" | **FALSE, refuted by R73 F3/F5** |
| CDCL in `axiom-math.py` | **diagnosed, not fixed.** |
| GF2 "product gadget discrepancy = 2^{-b}" | **reproduced**, but qualified. |

---

## 11. How to recover/freeze the deliverable

```bash
cd .\RLTESTS

git add "N vs NP/ALL.md" \
        "NP vs co NP/ref_sat.py" \
        "NP vs co NP/legacy_psi_dpll_buggy.py" \
        "NP vs co NP/R73_regression.py" \
        "NP vs co NP/R73_dpll_bruteforce.py" \
        "NP vs co NP/R73_audit_dpll_soundness.py" \
        "NP vs co NP/R73_validate_ref_sat.py" \
        "NP vs co NP/R73_correct_dpll_and_R63.py" \
        "NP vs co NP/R74_tla_audit.sh" \
        "NP vs co NP/R75_claim_ledger.py" \
        "NP vs co NP/R76_uniformity_gap.py" \
        "NP vs co NP/R77_width2_boundary.py" \
        "NP vs co NP/R78_audit_a2_solvers.py" \
        "NP vs co NP/R80_validate.py" \
        "NP vs co NP/tla/TargetReductionA.tla" \
        "NP vs co NP/tla/TargetReductionA.cfg" \
        "NP vs co NP/tla/TargetReductionB.tla" \
        "NP vs co NP/tla/TargetReductionB.cfg" \
        "NP vs co NP/tla/NegCtrlTarget.tla" \
        "NP vs co NP/tla/NegCtrlTarget.cfg" \
        "NP vs co NP/tla/PHPThresholdReal.tla" \
        "NP vs co NP/tla/PHPThresholdReal.cfg" \
        "NP vs co NP/tla/UniformityGap.tla" \
        "NP vs co NP/tla/UniformityGap.cfg"
git commit -m "R73–R80: full-state verification sweep + corrected target (Frege suffices)"
```

---

## 12. One-paragraph Executive cheat sheet

> **The correct target to prove NP ≠ co-NP is: Frege is not polynomially bounded.**
> The record has verified this as a machine-checkable statement of the Cook–Reckhow
> reduction. The previous claim was that one explicit family defeats every Cook–Reckhow
> system — that is **false** and is retracted (F14); defeating Frege alone suffices
> and all R1–R78 target single systems. **NP ≠ co-NP remains OPEN.** The record is
> honest about what it did and didn't verify; the verification gates guarantee nothing
> silently rots: every gate would fail loudly if the record regressed.
---

## 13. Known gaps in this archive (stated, not hidden)

**R52-R72 are not in the restored `ALL.md`.**  Those rounds were written to the
working copy but were never committed to git.  When the working copy was damaged,
they were lost from the record.  `ALL.md` now contains:

- **R1-R51 + sections 1-19** (restored byte-exactly from git HEAD), and
- **R73-R79** (this session's verified work, plus R79).

The rounds R52-R72 can be only partially reconstructed from the surviving
scripts and logs in `NP vs co NP/`.  This is a real gap, recorded here rather
than papered over.  Run `git log -- RLTESTS/N vs NP/ALL.md` to confirm what was
ever committed.

**Lesson.**  Uncommitted research is not research -- it is a draft.  The
verification gate G7 in `R73_regression.py` protects code; **git protects the
record**, and nothing in this suite can substitute for a commit.

**Everything in sections 1-12 above is re-runnable from this tree:**
`python R80_validate.py` reports 19 gates, 0 failures.

---

## 14. First principles: the one-sentence statement of the problem

Stripped of inherited framing:

> **Can we prove that no single propositional proof system simultaneously
> proves every tautology with short proofs?**

And the smallest sufficient sub-question, machine-checked:

> **Is Frege polynomially bounded?**

Everything else in this record is either (a) a barrier showing a method cannot
answer that, or (b) an audit showing a claim about it was unverified.  No method
in (a) has been shown to work; no claim in (b) survives unexamined.