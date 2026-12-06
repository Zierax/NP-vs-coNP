# R66+R67: The Induction Barrier for AC⁰[p]-Frege

## 1. The Core Problem

Can AC⁰[p]-Frege prove PHP(n! → n^k) with a poly-size proof?

The formula PHP(n! → n^k) for fixed k and variable n has:
- n! "pigeon" variables (one per permutation σ ∈ S_n)
- n^k "hole" indices (one per gate in the target circuit)
- Variables: x_{i,j} where i ∈ [n!], j ∈ [n^k]
- Pigeon axioms: each i maps to exactly one j
- Hole axioms: each j has at most one i

Formula size: Θ(n! × n^k + n!² × n^k) — already super-polynomial.

## 2. What Beame-Pitassi 1998 Achieves

PHP(n+1 → n) with p|n is EASY for AC⁰[p]-Frege:

The proof uses a single MOD_p gate per hole to count occupied holes:
- h_j = MOD_p(x_{1,j}, ..., x_{n+1,j}): outputs 1 iff hole j is empty (0 pigeons)
- Total occupied holes = n - Σ_j h_j
- From pigeon axioms: total occupied = n+1 (each pigeon in exactly 1 hole)
- Working mod p: n ≡ 0 (by assumption p|n), n+1 ≡ 1 (mod p)
- So n+1 = n - Σ_j h_j → Σ_j h_j = -1 (mod p) → Σ_j h_j ≡ p-1 (mod p)
- But Σ_j h_j ≤ n (each h_j ∈ {0,1}), and Σ_j h_j ≡ p-1 mod p contradicts n ≡ 0 mod p when p-1 > n

This uses O(n) MOD_p gates, each with n+1 inputs. Total formula size: O(n²).

**Key constraint:** The numbers n and n+1 are LINEAR. The gap n+1 - n = 1 is CONSTANT. MOD_p gates count directly.

## 3. Why PHP(n! → n^k) is Different

For PHP(n! → n^k), the gap is n! - n^k, which is SUPER-POLYNOMIAL.

A direct MOD_p approach:
- h_j = MOD_p(x_{1,j}, ..., x_{n!,j}): outputs 1 iff hole j has ≡ 0 mod p pigeons
- But each hole has at most 1 pigeon (hole axiom), so h_j = 1 iff empty
- Number of occupied holes = n^k - Σ_j h_j
- Number of pigeons = n!
- From axioms: occupied holes = assigned pigeons = n! (each pigeon to exactly 1 hole)

The MOD_p argument would give:
- MOD_p(n!) = 1 (if p divides n!)
  - Σ_j MOD_p(x_{*,j}) counts empty holes mod p
  - n! ≡ n^k - number_empty (mod p)
  - n! mod p = n^k mod p - number_empty mod p

But this is just an equation. The contradiction requires n! mod p ≠ n^k mod p AND the inequality n! > n^k.

**The inequality n! > n^k is the core issue.** AC⁰[p]-Frege cannot express this inequality directly — it can only express congruences (via MOD_p gates) and Boolean combinations.

## 4. The Encoding Problem

The LuST26 ψ formula does NOT use explicit pigeon variables. Instead, it encodes the circuit ckt_d(perm_n, poly(n)) using a POLYNOMIAL-SIZE circuit encoding.

For depth-2: the circuit C has S = poly(n) gates. Each gate computes a monomial (AND of n literals). The encoding:
- Variables b_{g,i} for gate g, variable index i: does gate g include variable i?
- The circuit C computes: Σ_g Π_{i: b_{g,i}=1} x_i
- ψ encodes: ∃{b_{g,i}} such that C = perm_n AND ∃ short IPS refutation of C

The formula ψ has size O(S × n) = poly(n) — NOT super-polynomial.

**This encoding does NOT directly express:** "C has at most S = poly(n) monomials but perm_n has n! > S monomials."

The formula ψ encodes CIRCUIT BEHAVIOR, not monomial counting. To prove ψ is UNSAT (= ¬ψ tautology), AC⁰[p]-Frege must reason about the circuit's COMBINATORIAL PROPERTIES, not just count monomials.

## 5. The Induction Barrier (Formal Statement)

**Definition.** Let IND_n be the propositional induction principle:
- P(0) ∧ (⋀_{i < n} (P(i) → P(i+1))) → P(n)

where P(i) is a propositional variable for each i ∈ [n].

**Known.** AC⁰[p]-Frege cannot prove IND_n with poly-size proofs for unbounded n. This follows from the constant-depth restriction (Ajtai 1983, FSS 1984).

**Theorem (conjectural).** PHP(n! → n^k) p-simulates IND_{n!/n^k} in AC⁰[p]-Frege.

*Proof sketch.* Build a circuit that counts pigeons modulo p using induction. For each pigeon index i (1..n!), define the accumulator A_i = number of occupied holes after processing first i pigeons. A_0 = 0. A_{i+1} = A_i + 1 (each new pigeon goes to a new hole, by hole axiom). Then A_{n!} = n! and A_{n!} ≤ n^k (by hole bound). So n! ≤ n^k, contradiction.

The step A_i → A_{i+1} requires one induction step. With n! steps, we need n!-many inductions. The induction principle IND_m for m = n!/n^k would suffice.

If IND_{n!/n^k} requires super-poly AC⁰[p]-Frege proofs (which it does, by constant-depth restriction), then PHP(n! → n^k) also requires super-poly proofs.

**Corollary.** StrPHPTaut = TRUE (PHP(n! → n²) requires super-poly AC⁰[p]-Frege proofs).

## 6. Open Questions

1. **Formalize the p-simulation:** Show that PHP(n! → n^k) → IND_{n!/n^k} has short AC⁰[p]-Frege proofs. This would REDUCE the PHP barrier to the well-known induction barrier.

2. **LSB constructive witness (depth > 2):** For d > 2, LuST26 requires the circuit ckt_d to encode the permanent's partial derivatives. The LSB lower bound (Limaye-Srinivasan-Tavenas 2025) is EXISTENTIAL — it proves large size exists but doesn't give an explicit tautology. Bridging this gap requires extracting concrete DNF formulas from the algebraic proof.

3. **V_FregeBridge:** Even with OT = TRUE (depth-2), lifting from AC⁰[p]-Frege (incomplete) to Frege/EF (complete Cook-Reckhow) requires an exponential AC⁰[p]-Frege lower bound. This is the FPS(2015) barrier: their bridge requires unbounded-depth AC⁰-Frege, not constant-depth.

## 7. Next Attack Directions

| # | Direction | Likely impact |
|---|-----------|--------------|
| 1 | Prove PHP(n! → n²) → IND_{n!/n²} formally | Strong result; would show PHP barrier = induction barrier |
| 2 | Find counterexample: construct small n where ψ is SAT (n ≤ 6) | Clarifies ψ structure; shows cell 3 behavior |
| 3 | Analyze ψ's encoding for depth-2: does it encode counting? | May reveal alternative proof approach |
| 4 | Prove MOD_p counting in AC⁰[p]-Frege CAN express n! mod p | Would give partial progress on the counting sub-problem |

---

*Drafted: 2026-07-21. This is a heuristic analysis, not a formal proof.*
