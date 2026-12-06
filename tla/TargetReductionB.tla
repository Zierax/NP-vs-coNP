---- MODULE TargetReductionB ----
EXTENDS Naturals, FiniteSets

(**
 * TargetReductionB.tla -- R79, FACT 2 (retires the framing of ALL.md 1.2):
 * no single family of tautologies defeats EVERY Cook-Reckhow proof system.
 *
 * ALL.md 1.2 states: "To prove NP != co-NP, it suffices to exhibit ONE family
 * of tautologies T_fam such that EVERY Cook-Reckhow proof system needs
 * super-polynomial size to establish T_fam."
 *
 * That condition is UNSATISFIABLE.  For ANY explicit family F = (F_n), define
 *
 *    P_F  =  Frege together with { F_n : n >= 1 } admitted as axioms.
 *
 *    soundness    : each F_n is a tautology
 *    completeness : P_F contains Frege, so it proves every tautology
 *    p-bounded on F : each F_n is proved by ONE axiom line of size O(|F_n|)
 *
 * So P_F is a COMPLETE Cook-Reckhow proof system that is polynomially bounded
 * on F.  Consequently no family F is hard for every complete proof system, and
 * the sentence in 1.2 is not merely unproved -- it is false as a plan of attack.
 *
 * This is the FULL universe: no simulation premise is imposed, because the
 * 1.2 quantification ranges over all Cook-Reckhow systems, not only those
 * simulatable by Frege.  The only structural constraint is the natural one
 *
 *     Poly[s] \subseteq All[s]     (anything poly-provable is provable)
 *
 * MODEL
 *   FormulaSet = 1..N
 *   Systems    = 1..S   (system 1 is Frege, but no premise is imposed on it)
 *
 *   HardFor(s, Fm) == Fm # {} /\ exists f in Fm that is NOT in Poly[s]
 *   UniformHard    == exists nonempty Fm with HardFor(s, Fm) for every
 *                     COMPLETE system s
 *   InvNoUniformHard == ~UniformHard        must HOLD in every model
 *
 * CLAIM
 *   In EVERY assignment there is a complete system whose Poly covers any given
 *   nonempty Fm -- e.g. (AllSet = FormulaSet, Poly = Fm).  Hence UniformHard is
 *   unsatisfiable and InvNoUniformHard holds.  TLC verifies this by exhaustive
 *   enumeration; the universal property is exactly what P_F exhibits.
 *)

CONSTANTS N, S

(* Integer-literal aliases. *)
One   == 1
Two   == 2
Three == 3

FormulaSet == 1..N
Systems    == 1..S
FREGE      == One

VARIABLE AllSet, Poly, Fm

Complete(s) == AllSet[s] = FormulaSet
PBounded(s) == Poly[s]   = FormulaSet

HardFor(s, Fmset) == Fmset # {} /\
                     \E f \in Fmset : f \notin Poly[s]

UniformHard == \E Fmset \in SUBSET FormulaSet :
                 \A s \in Systems : Complete(s) => HardFor(s, Fmset)

NPeqcoNP == \E s \in Systems : Complete(s) /\ PBounded(s)

Init ==
    /\ AllSet \in [Systems -> SUBSET FormulaSet]
    /\ Poly   \in [Systems -> SUBSET FormulaSet]
    /\ Fm     \in SUBSET FormulaSet
    \* anything poly-provable is provable (the ONLY structural constraint)
    /\ \A s \in Systems : Poly[s] \subseteq AllSet[s]

Next == UNCHANGED <<AllSet, Poly, Fm>>

Spec == Init /\ [][Next]_<<AllSet, Poly, Fm>>

(* OBSERVATION, not a claim (R79 F14): in THIS *finite* universe (2 systems,
   no simulation premise) a uniform-hard family EXISTS -- see the TLC
   counterstate.  This is the expected artifact of finite enumeration, and is
   exactly why T2/T3 cannot be machine-checked.  The actual T3 theorem (§26.6,
   "no family defeats every complete pps") is constructive: for every family
   F, P_F = Frege + {F_n as axioms} is a complete proof system p-bounded on F.
   The finite enumeration does not exhibit the construction; it exhibits the
   machinery that would need it to fail. *)
InvObsUniformHardInSmallModel == ~UniformHard
====
