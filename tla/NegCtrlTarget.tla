---- MODULE NegCtrlTarget ----
EXTENDS Naturals, FiniteSets

(**
 * NegCtrlTarget.tla -- negative control for TargetReductionA.
 *
 * TargetReductionA checks InvSufficiency (~PBounded(Frege) => ~NPeqcoNP)
 * UNDER the simulation premise (every complete pps is p-simulated by Frege,
 * poly-bounded into Poly[Frege]).  This control REMOVES that premise.  If the
 * claim still held, its PASS would prove nothing: the invariant would be
 * vacuously true.  The expected VIOLATION shows the premise does the work --
 * i.e. that the simulation argument, not a triviality, yields the result.
 *
 * A system that is complete and p-bounded but NOT p-simulated by Frege
 * refutes the claim exactly when the premise is dropped.  In that world,
 * "Frege is not p-bounded" says nothing about the existence of a p-bounded
 * complete proof system, and NP = co-NP is decided by that OTHER system.
 *)

CONSTANTS N, S

One   == 1
Two   == 2
Three == 3

FormulaSet == 1..N
Systems    == 1..S
FREGE      == One

VARIABLE AllSet, Poly, Fm

Complete(s) == AllSet[s] = FormulaSet
PBounded(s) == Poly[s]   = FormulaSet

NPeqcoNP == \E s \in Systems : Complete(s) /\ PBounded(s)

Init ==
    /\ AllSet \in [Systems -> SUBSET FormulaSet]
    /\ Poly   \in [Systems -> SUBSET FormulaSet]
    /\ Fm     \in SUBSET FormulaSet
    /\ \A s \in Systems : Poly[s] \subseteq AllSet[s]

Next == UNCHANGED <<AllSet, Poly, Fm>>

Spec == Init /\ [][Next]_<<AllSet, Poly, Fm>>

(* INTENTIONALLY VIOLATED.  The simulation premise is absent, so a
   countermodel exists: Frege not p-bounded, yet another complete system is. *)
InvSufficiency == (~PBounded(FREGE)) => (~NPeqcoNP)
====
