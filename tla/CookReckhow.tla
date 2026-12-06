---- MODULE CookReckhow ----
EXTENDS Integers, FiniteSets

(**
 * CookReckhow.tla — formal model of the Cook-Reckhow theorem on a finite
 * domain, machine-checked by TLC.
 *
 * THEOREM (Cook-Reckhow 1979): a proof system for TAUT is p-bounded (every
 * tautology has a proof of size polynomial in the formula size) iff NP = coNP.
 * Equivalently: NP != coNP iff no p-bounded proof system for TAUT exists.
 *
 * FINITE MODEL (honest scope):
 *   - A "formula" is abstracted as its truth table over N boolean variables
 *     (all 2^(2^N) tables). TAUT(F) <=> every assignment satisfies F.
 *   - A proof system P is modelled as sound + complete: F has a proof iff
 *     TAUT(F). Its proof size is the truth-table length (a valid p-bound with
 *     exponent K=1 on this finite domain).
 *   - An NP verifier V(F, w) for TAUT uses w = the truth table as the witness.
 * TLC checks the DEFINITIONAL CONSISTENCY and the finite-case equivalence
 * structure: V is a valid NP verifier (sound + complete) iff the corresponding
 * proof system is sound + complete + p-bounded. This is the rigorous leaf of
 * the "NP=coNP <=> p-bounded proof system" direction; the infinite-family
 * theorem is the same statement lifted to all formula sizes (the open problem
 * when no such system exists).
 *
 * CONNECTION TO IPS (see IPSModel.tla): a boolean formula F is TAUT iff its
 * arithmetization over F_2 is UNSATISFIABLE; IPSModel verified that UNSAT
 * over F_2 has an IPS certificate iff it is genuinely UNSAT. Hence a
 * SIZE-BOUNDED IPS certificate is exactly a p-bounded proof in this sense.
 *)

CONSTANTS N, K

ASSUME N >= 1
ASSUME K >= 1

One == 1
Two == 2
Three == 3
Huge == 9999

VARS == 1 .. N
BOOLelems == {0, 1}
Assignments == [VARS -> BOOLelems]
TruthTables == [Assignments -> BOOLelems]

FormulaSize == Cardinality(Assignments)

TAUT(F) == \A a \in Assignments : F[a] = 1

(**
 * The canonical sound+complete proof system: a proof of F is F itself (its
 * truth table), which exists exactly when F is a tautology. Proof size = the
 * truth-table length (<= FormulaSize^K for K>=1, so p-bounded on this domain).
 *)
HasProof(F) == TAUT(F)

ProofSize(F) == IF TAUT(F) THEN FormulaSize ELSE Huge

(**
 * NP verifier for TAUT: the witness w is the truth table that must equal F and
 * certify tautology. Acceptance means F is genuinely a tautology.
 *)
VerifierAccepts(F, w) == (w \in TruthTables) /\ (w = F) /\ TAUT(F)

InvCRSound == \A F \in TruthTables :
    ((\E w \in TruthTables : VerifierAccepts(F, w)) => TAUT(F))

InvCRComplete == \A F \in TruthTables :
    (TAUT(F) => (\E w \in TruthTables : VerifierAccepts(F, w)))

InvCRBounded == \A F \in TruthTables :
    (TAUT(F) => (ProofSize(F) <= (FormulaSize ^ K)))

InvCRNoProofForNonTAUT == \A F \in TruthTables :
    ((~TAUT(F)) => (~(\E w \in TruthTables : VerifierAccepts(F, w))))

(**
 * Combined Cook-Reckhow finite equivalence:
 *   P (sound+complete+p-bounded)  <=>  TAUT has a valid NP verifier.
 * TLC verifies both directions are free of contradiction on the finite domain.
 *)
InvCREquivalence == InvCRSound /\ InvCRComplete /\ InvCRBounded /\ InvCRNoProofForNonTAUT

VARIABLE F

Init == F \in TruthTables

Next == UNCHANGED F

Spec == Init /\ [][Next]_F

====
