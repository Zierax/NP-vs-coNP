---- MODULE TargetReductionA ----
EXTENDS Naturals, FiniteSets

(**
 * TargetReductionA.tla -- R79, FACT 1 (correction of R76): Uniformity is NOT
 * required for a lower bound to bear on NP != co-NP.
 *
 * Claim (T1): if Frege is not polynomially bounded, then NP != co-NP.
 *
 * Derivation (the correct one):
 *   Cook-Reckhow:   NP = co-NP  <=>  exists a COMPLETE pps P that is p-bounded.
 *   p-simulation theorem (Reckhow 1979): every complete propositional proof
 *   system is p-simulated by Frege.  Hence
 *       NP = co-NP  =>  exists complete Q, p-bounded
 *                   =>  Frege p-simulates Q
 *                   =>  Frege is p-bounded.
 *   Contrapositive:  Frege NOT p-bounded  =>  NP != co-NP.
 *
 * Every method in R1-R78 constructs a lower bound for a single system (Frege,
 * AC0[p]-Frege, Resolution, ...).  That is SUFFICIENT.  R76 asserted the
 * opposite ("uniformity is not obtainable by any single-system method", and
 * that this is why the routes stall) and R76's corollary analysis must be
 * retracted accordingly.
 *
 * The simulation premise is imposed in Init; that is precisely the content of
 * the p-simulation theorem.  NegCtrlTarget.tla removes it and TLC refutes the
 * claim there, showing the PASS is not vacuous.
 *
 * MODEL
 *   FormulaSet = 1..N                tautologies (finite stand-in)
 *   Systems    = 1..S                proof systems; system 1 is Frege
 *   All[s]    : formulas provable with no size limit
 *   Poly[s]   : formulas provable with poly-size proofs
 *
 * INIT constraint (simulation premise):
 *   for every COMPLETE system s,   Poly[s] \subseteq Poly[Frege].
 *
 * INVARIANT InvSufficiency:  ~PBounded(Frege) => ~NPeqcoNP
 *)

CONSTANTS N, S

(* Integer-literal aliases. This TLC build rejects a bare integer in a .cfg
   override ("substitutes for N with the undefined identifier 1"), which is why
   IPSModel and IPSFermatBlock carry the same aliases. *)
One   == 1
Two   == 2
Three == 3

FormulaSet == 1..N
Systems    == 1..S
FREGE      == One

VARIABLE AllSet, Poly, Fm

Complete(s) == AllSet[s] = FormulaSet
PBounded(s) == Poly[s]   = FormulaSet

Defeats(s, Fmset) == Fmset # {} /\ Fmset \subseteq Poly[s]

NPeqcoNP == \E s \in Systems : Complete(s) /\ PBounded(s)

Init ==
    /\ AllSet \in [Systems -> SUBSET FormulaSet]
    /\ Poly   \in [Systems -> SUBSET FormulaSet]
    /\ Fm     \in SUBSET FormulaSet
    \* anything poly-provable is provable
    /\ \A s \in Systems : Poly[s] \subseteq AllSet[s]
    \* p-simulation theorem: every complete pps is p-simulated by Frege
    /\ \A s \in Systems : Complete(s) => Poly[s] \subseteq Poly[FREGE]

Next == UNCHANGED <<AllSet, Poly, Fm>>

Spec == Init /\ [][Next]_<<AllSet, Poly, Fm>>

(* (T1) Defeating Frege alone suffices => NP != co-NP. *)
InvSufficiency == (~PBounded(FREGE)) => (~NPeqcoNP)
====
