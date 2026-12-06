---- MODULE AC0FregeToIPS ----
EXTENDS IPSModel

VARIABLE Phi

(**
 * AC0FregeToIPS.tla — the Grochow-Pitassi bridge, machine-checked on a finite
 * domain (R50).
 *
 * Grochow-Pitassi (J.ACM 2018): constant-depth IPS over F_p p-simulates
 * AC0[p]-Frege. The *refutability* content of that simulation is:
 *     a CNF is UNSATISFIABLE  <=>  its arithmetization has an IPS certificate
 *     (1 lies in the augmented ideal of the clause polynomials).
 * This is exactly the bridge that lets the F_p-IPS leaf (IPSModel, R48) serve
 * as the algebraic engine behind the Cook-Reckhow proof system (R49).
 *
 * HONEST SCOPE: IPSModel verified the F_p-IPS soundness/completeness leaf.
 * This module verifies the *bridge* — UNSAT(CNF) <=> HasCertSet(Arithm(CNF)) —
 * on the bounded domain (unit clauses over n=2 variables). The full
 * *size* simulation (small AC0[p]-Frege proof => small IPS proof) is the cited
 * Grochow-Pitassi theorem; only its refutability direction is TLC-checkable
 * here, which is what reconciles the two leaves.
 *
 * We EXTEND IPSModel to reuse Poly, IndPoly, Aug, HasCert, FieldEq, etc.
 * Clause polynomials are arithmetizations over F_p:
 *   literal x_i   -> x_i
 *   literal ~x_i  -> 1 - x_i
 *   clause C      -> Prod_{l in C} (1 - encLit(l))     (satisfied iff = 0)
 *)

(**
 * Extra polynomial operators needed for the bridge.
 *)
PolySub(p, q) == PolyAdd(p, ConstMul(FpSub(0, 1), q))

RECURSIVE PolyMulSetFold(_, _)
PolyMulSetFold(s, rem) ==
    IF rem = {} THEN ONE ELSE LET x == CHOOSE y \in rem : TRUE
         IN PolyMul(x, PolyMulSetFold(s, rem \ {x}))

PolyMulSet(s) == IF s = {} THEN ONE ELSE PolyMulSetFold(s, s)

(**
 * Boolean literals and clauses.
 *)
Lit == {<<i, s>> : i \in VARS, s \in {0, 1}}

UnitClause(i, s) == {<<i, s>>}
EmptyClause == {}

(**
 * Bounded clause universe: the unit clauses plus the empty clause. This keeps
 * the finite model tractable (ClauseUniverse has 2*N+1 elements) while still
 * exercising the full bridge mechanism (complementary units => UNSAT).
 *)
ClauseUniverse == {UnitClause(i, s) : i \in VARS, s \in {0, 1}} \cup {EmptyClause}

CNF == SUBSET ClauseUniverse

encLit(l) ==
    LET i == l[1]
        s == l[2]
    IN IF s = 0
       THEN [m \in Monomials |->
                IF \A j \in VARS : (j = i => m[j] = 1) /\ (j /= i => m[j] = 0)
                THEN 1 ELSE 0]
       ELSE [m \in Monomials |->
                IF \A j \in VARS : m[j] = 0 THEN 1
                ELSE IF \A j \in VARS : (j = i => m[j] = 1) /\ (j /= i => m[j] = 0)
                     THEN FpSub(0, 1)
                ELSE 0]

clausePoly(c) ==
    IF c = {} THEN ONE
    ELSE PolyMulSet({PolySub(ONE, encLit(l)) : l \in c})

Arith(C) == {clausePoly(c) : c \in C}

(**
 * Multi-polynomial IPS certificate: 1 lies in the augmented ideal of the set S
 * of clause polynomials (generalises IPSModel's single-polynomial HasCert).
 *)
HasCertSet(S) ==
    \E hs \in [S -> IndPoly] :
        \E cc \in [VARS -> FieldElems] :
            LET prod == {PolyMul(hs[g], g) : g \in S}
                combined == PolyAddSet(prod, prod)
            IN PolyEq(PolyAdd(combined, SumScaledFieldEqs(cc)), ONE)

(**
 * Boolean satisfiability of a CNF (over {0,1}^n).
 *)
BOOLelems == {0, 1}

litTrue(l, A) == IF l[2] = 0 THEN A[l[1]] = 1 ELSE A[l[1]] = 0

clauseTrue(c, A) == \E l \in c : litTrue(l, A)

cnfTrue(C, A) == \A c \in C : clauseTrue(c, A)

SAT(C) == \E A \in [VARS -> BOOLelems] : cnfTrue(C, A)

UNSAT(C) == ~SAT(C)

(**
 * The Grochow-Pitassi refutability bridge, machine-checked per state (the
 * state variable Phi ranges over all CNFs via BridgeInit, so every CNF is
 * checked exactly once).
 *)
BridgeProp == (UNSAT(Phi) <=> HasCertSet(Arith(Phi)))

(**
 * Soundness-only half (cert => UNSAT) and completeness-only half (UNSAT =>
 * cert) are also checked individually for clarity.
 *)
BridgeSound == (HasCertSet(Arith(Phi)) => UNSAT(Phi))
BridgeComplete == (UNSAT(Phi) => HasCertSet(Arith(Phi)))

(**
 * Specification over the CNF variable (overrides IPSModel's f-based Spec).
 *)
BridgeInit == Phi \in CNF /\ f \in IndPoly

BridgeNext == UNCHANGED <<Phi, f>>

BridgeSpec == BridgeInit /\ [][BridgeNext]_<<Phi, f>>

====
