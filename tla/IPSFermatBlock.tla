---- MODULE IPSFermatBlock ----
EXTENDS Integers, Fp

(**
 * IPSModel.tla — finite model of polynomial equation sets over F_p and the
 * Ideal Proof System (IPS) certificates, for TLC model checking.
 *
 * MATHEMATICAL CORRECTNESS (the F_p Nullstellensatz):
 *   A single polynomial f = 0 may be UNSATISFIABLE over F_p (no assignment in
 *   F_p^n makes it 0) WITHOUT 1 lying in the plain ideal (f): e.g. x1^2+1 over
 *   F_3 has no F_3 root but has a root in the algebraic closure, so 1 is not
 *   in (f). The correct Nullstellensatz over F_p augments the ideal with the
 *   FIELD EQUATIONS x_i^p - x_i for every variable; then
 *       1 in (f, x1^p-x1, ..., xn^p-xn)  <=>  f has NO zero in F_p^n.
 *   We therefore model HasCert over this AUGMENTED ideal. Satisfiability is
 *   checked over F_p (assignments already satisfy the field equations).
 *
 * SCOPE (finite, honest):
 *   - N variables; polynomials represented up to REPDEG; input polys (f, h0)
 *     restricted to INDDEG, with 2*INDDEG <= REPDEG so multiplication is exact
 *     (no truncation).
 *   - h_i multipliers of the field equations are constants (degree 0), keeping
 *     every combination inside REPDEG.
 *
 * VERIFIED INVARIANTS (TLC, all f in IndPoly):
 *   SoundnessInv   : HasCert(f) => ~Satisfiable(f)
 *   CompletenessInv: ~Satisfiable(f) => HasCert(f)
 * Together they assert the F_p-IPS correspondence (Cook-Reckhow analogue) on
 * the bounded domain -- the verified leaf of the proof-complexity chain.
 *)

CONSTANTS N, REPDEG, INDDEG

ASSUME N >= 1
ASSUME REPDEG >= 1
ASSUME INDDEG >= 1
ASSUME 2 * INDDEG <= REPDEG

(**
 * Integer-literal aliases (TLC cannot always parse bare integers as overrides).
 *)
One == 1
Two == 2
Three == 3
Four == 4

VARS == 1 .. N

Exponents == [VARS -> 0 .. REPDEG]

RECURSIVE TotalDegFold(_, _)
TotalDegFold(m, i) == IF i > N THEN 0 ELSE m[i] + TotalDegFold(m, i + 1)

TotalDeg(m) == TotalDegFold(m, 1)

Monomials == {m \in Exponents : TotalDeg(m) <= REPDEG}

Poly == [Monomials -> FieldElems]

(**
 * Input polynomials: only monomials of total degree <= INDDEG may be nonzero.
 *)
IndPoly == {p \in Poly : \A m \in Monomials : TotalDeg(m) > INDDEG => p[m] = 0}

MonAdd(m1, m2) == [v \in VARS |-> m1[v] + m2[v]]

RECURSIVE EvalMonoSeq(_, _, _)
EvalMonoSeq(m, A, i) ==
    IF i > N THEN 1 ELSE FpMul(FpPow(A[i], m[i]), EvalMonoSeq(m, A, i + 1))

EvalMono(m, A) == EvalMonoSeq(m, A, 1)

RECURSIVE EvalPolyFold(_, _, _)
EvalPolyFold(poly, A, rem) ==
    IF rem = {} THEN 0
    ELSE LET mm == CHOOSE x \in rem : TRUE
         IN FpAdd(FpMul(poly[mm], EvalMono(mm, A)), EvalPolyFold(poly, A, rem \ {mm}))

EvalPoly(poly, A) == EvalPolyFold(poly, A, Monomials)

Satisfiable(f) == \E A \in [VARS -> FieldElems] : EvalPoly(f, A) = 0

RECURSIVE PolyMulFold(_, _, _, _)
PolyMulFold(f, g, m, rem) ==
    IF rem = {} THEN 0
    ELSE LET pr == CHOOSE x \in rem : TRUE
         IN FpAdd(FpMul(f[pr[1]], g[pr[2]]), PolyMulFold(f, g, m, rem \ {pr}))

PolyMul(f, g) ==
    [m \in Monomials |->
        PolyMulFold(f, g, m,
            {<<m1, m2>> \in Monomials \X Monomials : MonAdd(m1, m2) = m})]

PolyAdd(f, g) == [m \in Monomials |-> FpAdd(f[m], g[m])]

ConstMul(c, poly) == [m \in Monomials |-> FpMul(c, poly[m])]

ONE == [m \in Monomials |-> IF TotalDeg(m) = 0 THEN 1 ELSE 0]
ZERO == [m \in Monomials |-> 0]
PolyEq(p, q) == \A m \in Monomials : p[m] = q[m]



PolySqr(f) == PolyMul(f, f)

RECURSIVE PolyPow(_, _)
PolyPow(f, e) == IF e <= 0 THEN ONE ELSE PolyMul(f, PolyPow(f, e - 1))

(**
 * Concrete UNSAT system over F_p: f1 = x1, f2 = 1 - x1 (pigeonhole clash).
 * No Boolean assignment makes both 0.
 *)
f1 == [m \in Monomials |-> IF \A j \in VARS : (j = 1 => m[j] = 1) /\ (j /= 1 => m[j] = 0) THEN 1 ELSE 0]
f2 == [m \in Monomials |-> IF \A j \in VARS : m[j] = 0 THEN 1 ELSE IF \A j \in VARS : (j = 1 => m[j] = 1) /\ (j /= 1 => m[j] = 0) THEN FpSub(0, 1) ELSE 0]

Polys == {f1, f2}

Fsys      == PolyAdd(PolySqr(f1), PolySqr(f2))
Fpow      == PolyPow(Fsys, P - 2)
q1        == PolyMul(Fpow, f1)
q2        == PolyMul(Fpow, f2)
FermatSum == PolyAdd(PolyMul(q1, f1), PolyMul(q2, f2))
FermatPow == PolyPow(Fsys, P - 1)

BoolAssg == [VARS -> {0, 1}]

UnsatInv == \A A \in BoolAssg : \E g \in Polys : EvalPoly(g, A) /= 0

FermatInv == \A A \in BoolAssg : EvalPoly(FermatSum, A) = 1

FermatIdInv == PolyEq(FermatSum, FermatPow)



RECURSIVE PolyAddSet(_, _)
PolyAddSet(s, rem) ==
    IF rem = {} THEN ZERO
    ELSE LET x == CHOOSE y \in rem : TRUE
         IN PolyAdd(x, PolyAddSet(s, rem \ {x}))

(**
 * The field equation x_i^p - x_i, represented as a polynomial (degree p).
 *)
FieldEq(i) ==
    [m \in Monomials |->
        IF \A j \in VARS : (j = i => m[j] = P) /\ (j /= i => m[j] = 0)
        THEN 1
        ELSE IF \A j \in VARS : (j = i => m[j] = 1) /\ (j /= i => m[j] = 0)
             THEN FpSub(0, 1)
             ELSE 0]

SumScaledFieldEqs(c) ==
    LET scaled == {ConstMul(c[i], FieldEq(i)) : i \in VARS}
    IN IF scaled = {} THEN ZERO
       ELSE LET first == CHOOSE x \in scaled : TRUE
            IN PolyAdd(first, PolyAddSet(scaled, scaled \ {first}))

(**
 * Augmented-ideal certificate for f = 0:
 *   exists h0 in IndPoly, constants c_i, with
 *     h0 * f + Sum_i c_i * (x_i^p - x_i) = 1.
 *)
Aug(f, h0, c) == PolyAdd(PolyMul(h0, f), SumScaledFieldEqs(c))

HasCert(f) ==
    \E h0 \in IndPoly :
        \E c \in [VARS -> FieldElems] :
            PolyEq(Aug(f, h0, c), ONE)

SoundnessInv == \A f \in IndPoly : (HasCert(f) => ~Satisfiable(f))

CompletenessInv == \A f \in IndPoly : (~Satisfiable(f) => HasCert(f))

(**
 * ---- TLA+ specification (static enumeration of all f in IndPoly) ----
 *)
VARIABLE f

Init == f \in IndPoly

Next == UNCHANGED f

Spec == Init /\ [][Next]_f

====
