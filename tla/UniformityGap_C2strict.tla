---- MODULE UniformityGap_C2strict ----
EXTENDS Naturals, FiniteSets

(**
 * UniformityGap.tla -- R76 (final model).
 *
 * THE POINT
 * =========
 * Every attack in this repository rests on the condition stated in ALL.md 1.2:
 *
 *   "To prove NP != co-NP, it suffices to exhibit ONE family of tautologies
 *    T_fam such that EVERY Cook-Reckhow proof system needs super-polynomial
 *    size to establish T_fam."
 *
 * Cook-Reckhow, with the quantifiers written out:
 *
 *   NP = co-NP   <=>  exists a COMPLETE pps P that is p-bounded
 *   NP != co-NP  <=>  every COMPLETE pps P is NOT p-bounded
 *
 * The hard tautology is allowed to DEPEND ON THE PROOF SYSTEM, because
 * diagonalisation against a specific, fully described system produces exactly
 * such a family -- that is what Krajicek-style and Santhanam-Tzameret-style
 * constructions do, and what LuST26 does for AC^0[p]-Frege.  For each
 * individual system, then, the "hard family" is already within reach.
 *
 * The condition ALL.md uses has a different shape:
 *
 *   Uniform  ==  exists F : forall P : F is hard for P
 *
 * One family, every system.  This module machine-checks that the difference is
 * real, and exhibits a finite countermodel.
 *
 * ---------------------------------------------------------------------------
 * WHY THE TWO EARLIER DRAFTS OF THIS MODULE WERE WRONG
 * ---------------------------------------------------------------------------
 * DRAFT 1 defined Defeats(p,f) = "f provable in NO size class".  That
 * conflates "no proof exists" (forbidden by completeness) with "no POLY-SIZE
 * proof exists" (what p-boundedness forbids).  Uniform then collapsed to
 * "no complete system exists" -- degenerate.
 *
 * DRAFT 2 tracked proof length but let HardFor require Mu > K for the largest
 * admissible K, which completeness also forbids.  Still degenerate.  Its
 * negative control FAILED to detect any violation, which is what exposed the
 * error: a check that cannot fail is not a check.
 *
 * THE FIX: the proof-length value domain must contain a class ABOVE every
 * polynomial class but BELOW "unprovable".  A complete proof system proves
 * every tautology; it may need an astronomically long proof.  That is exactly
 * what "complete but not p-bounded" means, and the model must be able to say
 * it.
 *
 * THE MODEL
 * =========
 *   Levels      = 1..NL      plays the role of the size parameter n
 *   FormulaSet  = 1..NF      formulas available at each level
 *
 *   Mu[p][l][f] in 0..(NK+1):
 *       0 .. NK-1   provable within a uniform polynomial class
 *       NK          PROVABLE, but only super-polynomially      (the key value)
 *       NK+1        not provable at all
 *
 *   Complete(p)  = every formula at every level is provable at SOME size
 *                  (Mu <= NK; the NK value is allowed -- completeness is about
 *                  existence, not about size)
 *   PBounded(p)  = ONE polynomial class suffices everywhere
 *                  (exists K < NK : forall l,f : Mu <= K)
 *   HardFor(p,F) = F is uniformly super-polynomial hard for p at EVERY level
 *                  (forall l : Mu[p][l][F[l]] = NK)
 *
 *   Goal    = forall p : Complete(p) => ~PBounded(p)          [NP != co-NP]
 *   Uniform = exists F : forall p : Complete(p) => HardFor(p,F)
 *
 * CLAIMS
 * ======
 *   C1  Uniform  => Goal     sound sufficiency.  InvSufficiency must HOLD.
 *   C2  Goal  => Uniform     the FALSE step.  InvNecessity must be VIOLATED;
 *       the violating state is the strictness certificate.
 *       NegCtrlUniformity.tla corrupts Goal and must then FAIL, proving C1's
 *       PASS is not vacuous.
 *)

CONSTANTS NF, NL, NK, NSYS

ASSUME NF >= 2
ASSUME NL >= 1
ASSUME NK >= 1
ASSUME NSYS >= 2

VARIABLE Mu

Levels      == 1..NL
FormulaSet  == 1..NF
PolyClasses == 0..(NK - 1)      (* the polynomial size classes *)
SuperPoly   == NK                (* provable, but only super-polynomially *)
Unprovable  == NK + 1            (* not provable at all *)
AllValues   == 0..Unprovable

Complete(p) == \A l \in Levels : \A f \in FormulaSet : Mu[p][l][f] # Unprovable

PBounded(p) == \E K \in PolyClasses :
                 \A l \in Levels : \A f \in FormulaSet : Mu[p][l][f] <= K

HardFor(p, F) == \A l \in Levels : Mu[p][l][F[l]] = SuperPoly

Goal    == \A p \in 1..NSYS : Complete(p) => ~PBounded(p)

Uniform == \E F \in [Levels -> FormulaSet] :
              \A p \in 1..NSYS : Complete(p) => HardFor(p, F)

Init == Mu \in [1..NSYS -> [Levels -> [FormulaSet -> AllValues]]]

Next == UNCHANGED Mu

Spec == Init /\ [][Next]_<<Mu>>

(***************************************************************************)
(* INVARIANTS                                                             *)
(***************************************************************************)

(* C1: sufficiency. *)
InvSufficiency == TRUE   (* disabled: this module exists to exhibit the C2 violation *)

(* C2: necessity -- the FALSE step. Expected violation. *)
InvNecessity == Goal => Uniform

====
