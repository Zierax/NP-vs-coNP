# Glossary

Every term and system used in this archive, defined once.

## Complexity classes

| Term | Definition |
|---|---|
| **P** | Languages decidable in deterministic polynomial time. |
| **NP** | Languages with polynomial-time-checkable witnesses: `x ∈ L ⟺ ∃y (|y| ≤ p(|x|)) R(x,y)`. |
| **co-NP** | Complements of NP languages. `NP = co-NP` iff NP is closed under complement. |
| **TAUTOLOGY** | Boolean formulas true under every assignment; co-NP-complete. |
| **NPI** | Problems in NP believed neither in P nor NP-complete (Ladner). |

## Proof systems

| Term | Definition |
|---|---|
| **pps** | Propositional proof system: a polynomial-time, onto map `P : Σ* → TAUT`. |
| **p-bounded** | A pps where every tautology has polynomial-size proofs. Exists ⟺ `NP = co-NP` (Cook-Reckhow). |
| **p-simulates** | `A` p-simulates `B` if `B`-proofs convert to `A`-proofs with polynomial blow-up. |
| **p-simulation theorem** | Every complete pps is p-simulated by Frege (Reckhow 1979). The fact this record turns on. |

## Systems in the hierarchy

| System | What a proof is |
|---|---|
| **Resolution** | a sequence of clauses ending in the empty clause |
| **NS** (Nullstellensatz) | a polynomial identity `1 = Σ f_i g_i` over the constraint polynomials |
| **PC** (Polynomial Calculus) | NS with the Boolean axioms `x_i² = x_i` and derivation rules |
| **AC⁰-Frege** | constant-depth Frege: every proof line is a constant-depth formula |
| **AC⁰[p]-Frege** | the same with `MOD_p` gates -- **incomplete** |
| **Frege** | lines are arbitrary propositional formulas, one fixed complete rule set |
| **EF** (Extended Frege) | Frege plus extension variables -- **the strongest standard system** |

## Hard tautology families

| Family | Meaning |
|---|---|
| **Tseitin `T_G`** | over a graph `G`: at each vertex, the XOR of incident edge variables equals a prescribed parity. Odd total parity ⟹ the CNF is **UNSAT** (not a tautology). |
| **PHP** | pigeonhole principle. Frege-easy (Buss 1987). |
| **Tseitin ∘ IP** | Tseitin composed with an inner-product gadget -- hard for `Res(⊕)`. |
| **IMM** | the Iterated Matrix Multiplication polynomial (a *polynomial*, not a CNF). |
| **GHT** | the Govindasamy-Hakoniemi-Tzameret hard family for multilinear IPS. |

## Invariants and methods

| Term | Meaning |
|---|---|
| **lopsided rank** | rank of a set-multilinearized polynomial restricted to a lopsided variable partition. |
| **partial-derivative rank** | rank of the matrix of partial derivatives -- a Razborov-style invariant. |
| **HLT invariant** | the Hakoniemi-Limaye-Tzameret functional invariant at order `d`. |
| **functional lower bound** | a lower bound obtained from average over all field points, via the Boolean-cube restriction. |
| **switching lemma** | the depth-reduction tool that bounds formula width after random restriction. |
| **lifting** | composing a base formula with a gadget so that communication hardness transfers to proof size. |
| **IPS** | Ideal Proof System: proofs are algebraic circuits for `y·f + Σ z_i g_i = 1`. |
| **multilinear IPS** | IPS where every proof polynomial is multilinear. |

## Record-keeping terms

| Term | Meaning in this archive |
|---|---|
| **[cited]** | a theorem from the literature, used not re-proven |
| **[proven]** | proved in this record |
| **[reproduced]** | a committed script re-ran and matched ground truth |
| **[machine-checked]** | verified by TLC on a finite model |
| **[open]** | unresolved |
| **vacuous PASS** | TLC reports success over a 0-state space -- accepted by the tool, meaningless as evidence |
| **negative control** | a deliberately corrupted variant that MUST fail, proving the check can fail |
| **oracle** | the independent ground truth (brute force) a solver is compared against |
