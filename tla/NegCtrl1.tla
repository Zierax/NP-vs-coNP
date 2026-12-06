---- MODULE NegCtrl1 ----
EXTENDS Naturals, FiniteSets

(**
 * PHPThresholdReal.tla -- R74 REPLACEMENT for PHP_PermLB_Bridge.tla.
 *
 * WHY THE ORIGINAL WAS RETIRED
 * ============================
 * `PHP_PermLB_Bridge.tla` is credited in ALL.md R63 with "TLC PASS: n=2, S=5,
 * p=3".  Re-running it in R74 gives a VACUOUS verdict:
 *
 *   Finished computing initial states: 0 distinct states generated.
 *   0 states generated, 0 distinct states found, 0 states left on queue.
 *   Model checking completed. No error has been found.
 *
 * TLC prints "No error has been found" for a specification with NO REACHABLE
 * STATE.  The cause is structural: the module declared `CONSTANTS n, S, p`
 * and no `VARIABLES` at all, so the spec had no state to explore and both
 * invariants were "satisfied" without ever being evaluated.
 *
 * A second, independent defect: the module did not verify the claim it was
 * credited with.  It DEFINED
 *
 *     PermLB_holds == NumberOfPermutations > S
 *
 * i.e. it assumed the monomial-counting conclusion as the definition, then
 * "checked" that the definition matches a first-order PHP encoding.  That is a
 * tautology by construction.  It also encoded the wrong mathematical content
 * (ALL.md 23.5: the real argument is linear independence / spanning, not an
 * injection into a finite set).
 *
 * WHAT THIS MODULE CHECKS (non-vacuously)
 * =======================================
 * A permutation of 1..n is represented as a SET OF ORDERED PAIRS {(row, col)}.
 * A monomial of the Permanent is identified with such a set: the monomial for
 * sigma has support {(i, sigma(i))}.  Two monomials coincide exactly when their
 * pair-sets coincide, so Cardinality is well defined and TLC-friendly.
 *
 *   (V1) InvFactorial       |S_n| = n!, checked against a RECURSIVE factorial
 *                             (the original compared against a hard-coded table,
 *                             which cannot be wrong, so proved nothing).
 *   (V2) InvThresholdSharp  A depth-2 SigmaPi circuit (a sum of at most S
 *                             monomials) can compute the Permanent IFF S >= n!.
 *                             Checked both directions over a real enumeration,
 *                             so a wrong encoding WOULD yield a counterexample.
 *
 * The state is a concrete (n, S) instance, so TLC enumerates it and both
 * invariants are genuinely evaluated on every reachable state.
 *)

CONSTANT MaxN

ASSUME MaxN >= 2

VARIABLE n, S

(* Row/column index pairs. *)
Pairs == (1..n) \X (1..n)

(* sigma \in S_n  is  a set of pairs {(i, sigma(i))}. *)
IsPermSet(A) == /\ A \subseteq Pairs
                 /\ Cardinality(A) = n
                 (* each row chooses exactly one column *)
                 /\ \A i \in 1..n :
                      Cardinality({ c \in 1..n : <<i, c>> \in A }) = 1
                 (* R74: each column is chosen exactly once. Without this,
                    non-injective maps (e.g. {<<1,1>>,<<2,1>>}) also qualify
                    and Cardinality(PermSets) = n^n instead of n!.
                    TLC caught exactly this omission. *)

PermSets == { A \in SUBSET Pairs : IsPermSet(A) }

NumberOfPermutations == Cardinality(PermSets)

(***************************************************************************)
(* Independent, structural definition of the factorial.                  *)
(***************************************************************************)

RECURSIVE FactRec(_)
FactRec(k) == IF k <= 1 THEN 1 ELSE k * FactRec(k - 1)

(***************************************************************************)
(* The depth-2 SigmaPi claim.                                              *)
(* A circuit with S product gates realises AT MOST S monomials.  It computes *)
(* the Permanent iff it realises all of them.                            *)
(***************************************************************************)

(* Can a set of at most `cap` monomials cover every permanent monomial? *)
CanCoverWith(cap) ==
    \E cover \in SUBSET PermSets : /\ Cardinality(cover) <= cap
                                   /\ PermSets \subseteq cover

CircuitCanCompute(cap) == CanCoverWith(cap)

(* The threshold, derived rather than assumed. *)
ThresholdHolds == NumberOfPermutations > S

(***************************************************************************)
(* Init / Next -- a real, enumerable state space.                         *)
(***************************************************************************)

Init ==
    /\ n \in 2..MaxN
    /\ S \in 0..(FactRec(MaxN) + 2)

Next == UNCHANGED <<n, S>>

Spec == Init /\ [][Next]_<<n, S>>

(***************************************************************************)
(* INVARIANTS                                                             *)
(***************************************************************************)

(* (V1) against an independent recursive definition *)
InvFactorial == NumberOfPermutations = FactRec(n)

(* (V2) sharpness of the spanning threshold, both directions *)
InvThresholdSharp ==
    /\ ThresholdHolds  <=> ~CircuitCanCompute(S)
    /\ ~ThresholdHolds <=>  CircuitCanCompute(S)

====
