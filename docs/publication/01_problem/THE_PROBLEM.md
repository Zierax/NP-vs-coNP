# The Problem

## 1. Definitions

Let `Σ = {0,1}`.

- **P** -- languages decidable in deterministic polynomial time.
- **NP** -- languages `L` such that some polynomial-time relation `R` and
  polynomial `p` give `x ∈ L ⟺ ∃y, |y| ≤ p(|x|), R(x,y) = 1`. `y` is a
  *witness*.
- **co-NP** -- `L` such that `Σ* \ L ∈ NP`. Equivalently: languages whose
  *refutations* are short-checkable.
- **TAUTOLOGY** -- the set of Boolean formulas true under every assignment.
  It is co-NP-complete.

**The question.** Is `NP = co-NP`?

Almost everyone believes **no**, because `NP = co-NP` would imply `NP = P` in
turn through the polynomial hierarchy collapsing -- a far stronger separation
than the field can currently prove.

## 2. Why this approach: Cook-Reckhow (1979)

A **propositional proof system** (pps) is a polynomial-time computable,
surjective function `P : Σ* → TAUT`. Proofs are strings; `P` verifies them.

> **Theorem (Cook-Reckhow).**
> `NP = co-NP`  ⟺  there exists a pps `P` that is **p-bounded**
> (every tautology has a polynomial-size `P`-proof).

This converts a question about *languages* into a question about *proof systems*
-- a combinatorial arena. To prove `NP ≠ co-NP` it is enough to exhibit one
tautology family with no short proofs in **one** pps that is complete.

## 3. The p-simulation theorem (the key fact of this record)

> **Theorem (Reckhow 1979).** Every complete propositional proof system is
> p-simulated by Frege.

Therefore:

```
NP = co-NP  ⟹  some complete pps is p-bounded
            ⟹  Frege p-simulates it
            ⟹  Frege is p-bounded

contrapositive:   Frege is NOT p-bounded   ⟹   NP ≠ co-NP
```

**So the target is: `Frege is not polynomially bounded`.**

This is precisely Buss's classical problem. It is one system, not a family of
systems -- a fact that matters because an earlier round of this record wrongly
concluded that a single-system lower bound could not suffice.

## 4. The proof-system hierarchy used throughout

```
R  ⊂  NS  ⊂  PC  ⊂  AC⁰-Frege  ⊂  AC⁰[p]-Frege  ⊂  Frege  ⊂  Extended Frege
```

The important boundary: `AC⁰[p]-Frege` and everything below it are **incomplete**
-- they cannot prove every tautology at constant depth (Håstad's PHP depth lower
bound). Only **Frege** and **Extended Frege** are complete pps in the
Cook-Reckhow sense. A lower bound for an incomplete system does not separate
`NP` from `co-NP`.

## 5. The tautology families studied

| family | description | why it is hard |
|---|---|---|
| **Tseitin** `T_G` | on a graph `G`, assert that for each vertex the XOR of incident edge variables equals a prescribed parity. If the sum of parities is odd, the CNF is **unsatisfiable**. | The CNF is UNSAT, so its negation is a trivial tautology; but *refuting* it is hard for Resolution (`2^Ω(n)`). |
| **PHP** | pigeonhole principle | Resolution-hard, but **Frege-easy** (Buss 1987). |
| **Tseitin ∘ IP** | composed with an inner-product gadget | hard for `Res(⊕)`, the strongest lifted result known |

### A correction recorded here

Section 4 of the original record described the odd-parity Tseitin CNF as a
*tautology*. It is not. If the parity equations have no solution, the CNF
asserting them is satisfied by no assignment: it is **UNSATISFIABLE**. Brute
force on `K₄` confirms this. The refutation-lower-bound literature uses it
precisely because it is UNSAT. Nothing downstream changes -- every lower bound
in the record is a *refutation* bound on the UNSAT CNF -- but the sentence was
wrong and must not be relied on.

## 6. First principles: the problem stripped bare

> **Can we prove that no single propositional proof system proves every
> tautology with short proofs?**

The minimal sufficient sub-question, machine-checked in this record:

> **Is Frege polynomially bounded?**
