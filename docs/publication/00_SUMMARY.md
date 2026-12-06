# Summary of the Archive

**One paragraph.**

This archive records a long investigation into the `NP vs co-NP` problem through
propositional proof complexity. It proves no separation. What it does give is a
*verified boundary map*: for every standard technique applied to the natural hard
tautology families, it states exactly where the technique provably stops and why,
with each barrier backed by a machine or a computation. It also reduces the
target to its smallest classical form -- **`Frege` is not polynomially bounded
implies `NP ≠ co-NP`** -- and machine-checks that reduction
(`TargetReductionA.tla`, 244 states) with a negative control proving the check can
fail. Finally, the later rounds audit the earlier ones and **retract what does not
reproduce**: a SAT solver wrong on 31.3 % of instances, a results table wrong in
4 of 6 rows, a TLA+ "PASS" that explored zero states, and 6 of 11 numeric claims
in the NoGo ledger. The durable output is not a proof; it is an honest, re-runnable
account of what is and is not known, and of exactly what would have to be proved
next.

---

## The three things worth remembering

1. **The target is one system.** `Frege not p-bounded ⇒ NP ≠ co-NP`
   (p-simulation theorem). No uniformity across proof systems is needed.
2. **Every standard method is barrier-blocked**, and the record says where,
   precisely: switching lemma at `d = log n / log log n`; algebraic rank
   invariants are poly-bounded; finite-field non-multilinear IPS is always
   poly-size; lifting caps at `Res(⊕)`.
3. **Verification is the deliverable.** A claim that has not been run against an
   independent oracle is not a result. The record now enforces that with gates.

## What is not claimed

- No proof of `NP ≠ co-NP`.
- No proof of `NP = co-NP`.
- No new lower bound for Frege or `AC⁰[p]`-Frege.

`NP ≠ co-NP` remains **OPEN**.
