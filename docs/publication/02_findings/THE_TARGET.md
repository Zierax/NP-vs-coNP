# The Target

## The statement

> **Prove:** `Frege` is not polynomially bounded.
>
> **Consequence:** `NP ≠ co-NP`.

## Why this is the right target

```
  Cook-Reckhow:   NP = co-NP  ⟺  ∃ COMPLETE pps P, p-bounded

  Reckhow 1979:   every complete pps is p-simulated by Frege

  ⟹ NP = co-NP ⟹ ∃Q complete, p-bounded ⟹ Frege p-simulates Q
                ⟹ Frege is p-bounded

  contrapositive: Frege NOT p-bounded ⟹ NP ≠ co-NP
```

Machine-checked: `tla/TargetReductionA.tla`, **244 states, PASS**.
Negative control: `tla/NegCtrlTarget.tla` (premise removed) -- **VIOLATION**.

## What is NOT required

An earlier round concluded that no single-system method could suffice, because
one would need a family hard for *every* proof system. **That is wrong.** The
p-simulation theorem means one system -- Frege -- is enough. Every method in the
record that targets a single system is targeting the right kind of object.

## What is known

| Fact | Status |
|---|---|
| Frege p-simulates Resolution (Statman 1979) | [cited] -- so Tseitin, pebbling etc. are Frege-easy |
| `AC⁰`-Frege lower bounds for PHP (Ajtai, Krajíček-Pudlák-Woods, Håstad) | [cited] -- incomplete system |
| `AC⁰[p]`-Frege lower bound for an explicit family | **OPEN**, > 3 decades |
| `AC⁰[p]`-Frege LB ⟹ `VNP ≠ VP` (Grochow-Pitassi) | [cited] -- a *different* open problem |
| Frege / EF super-polynomial lower bound | **OPEN** -- this is the target |

## The barrier structure

Every known technique stops at the same wall:

| technique | where it stops | reference |
|---|---|---|
| Switching lemma + width | depth `d ≤ log n / log log n` | R18 |
| Degree amplification | native width LB < `n^Θ(log log n)` | R23 |
| Feasible interpolation | interpolant is NC¹-easy for Tseitin | R26 |
| Algebraic rank invariants | poly(n)-bounded at fixed degree | R43-R47 |
| Finite-field IPS | non-multilinear case is always poly-size (Fermat) | R54-R56 |
| Lifting | caps at `Res(⊕)`, not full `AC⁰`-Frege | R15, R33 |

Each is a *proof* that the technique cannot reach the target, not a conjecture.

## What a solution would need

Either:

1. a genuinely new technique that evades the barriers above, or
2. a lower bound for Frege itself -- which no known method approaches.

The honest assessment in the record: **no method currently in the toolkit is
expected to work.** That is consistent with the field's 50-year lack of progress,
and it is the reason this archive is a boundary map rather than a proof.
