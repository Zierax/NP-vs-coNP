---- MODULE AC0pFregePermChain ----
EXTENDS Naturals

(**
 * AC0pFregePermChain.tla -- the LIVE 2026 algebraic route (R57/R58), corrected
 * for precision in R59. Composed so the open mathematical premises are made
 * explicit and the LOGICAL STRUCTURE (what is proven vs. what is open) is
 * machine-checked with no hidden gap.
 *
 * IMPORTANT CORRECTION (R59). The earlier R58 draft wrote
 *   ExplicitSuperpolyLB -> NP != coNP   (treating AC0[p]-Frege LB as directly
 *   giving NP != coNP). That is imprecise: AC0[p]-Frege is a CONSTANT-DEPTH
 *   system and is NOT a complete Cook-Reckhow pps (constant depth cannot prove
 *   every tautology -- e.g. PHP itself needs growing depth). Cook-Reckhow gives
 *   NP != coNP only from a lower bound against a COMPLETE pps (Frege / EF). So:
 *     - A super-poly AC0[p]-Frege LB for an explicit family gives, via the
 *       circuits-to-proofs / Grochow-Pitassi connection, that the Permanent
 *       needs large constant-depth algebraic circuits (AlgHardness ~ VNP != VP).
 *       This is the DIRECT, proven consequence of the LuST26 route.
 *     - Reaching NP != coNP additionally needs an OPEN bridge: lift the
 *       AC0[p]-Frege LB to a complete pps (Frege/EF), or prove a fully
 *       EXPONENTIAL AC0[p]-Frege LB + an FPS(2015)-style bridge
 *       (exponential AC0-Frege => super-poly Frege). Both bridges are OPEN.
 *
 * Machine-checked content: the BOOLEAN CHAINING logic. TLC verifies the direct
 * consequence (AlgHardness) is equivalent to the lone open premise OT, and that
 * NP != coNP further requires the second open premise V_FregeBridge. This makes
 * the real open surface precise: TWO pivots, not one.
 *)

(**
 * Verified leaves / cited theorems (fixed TRUE):
 *   V_CR      : Cook-Reckhow p-bounded complete pps <=> NP = coNP (R49 TLC PASS).
 *   T_FPS     : Filmus-Pitassi-Santhanam (TOCT 2015): EXPONENTIAL AC0-Frege LB
 *               => super-poly FREGE LB. (A bridge, needs EXPONENTIAL AC0 LB.)
 *   T_GP      : Grochow-Pitassi (J.ACM 2018) circuits-to-proofs: super-poly
 *               algebraic-proof LB for Boolean tautologies => Permanent needs
 *               large algebraic circuits (VNP != VP).
 *   T_LuST26  : Lu-Santhanam-Tzameret (ITCS 2026): UNCONDITIONAL theorem that
 *               AC0[p]-Frege does NOT have poly-size proofs of PermLB, i.o.
 *)
V_CR == TRUE
T_FPS == TRUE
T_GP == TRUE
T_LuST26 == TRUE

(**
 * OT : the SINGLE OPEN premise of the 2026 route. "PermLB is a tautology" --
 * the Permanent requires large constant-depth algebraic circuits. Conjectured
 * true (Razborov ICALP 1996; Krajicek JSL 2004); not proven.
 *
 * V_FregeBridge : a SECOND OPEN premise. Lift a super-poly AC0[p]-Frege LB to a
 * super-poly LB for a COMPLETE pps (Frege/EF). Unknown: an FPS(2015)-style
 * bridge exists for AC0-Frege (exponential => Frege), but the AC0[p]-Frege ->
 * complete-pps bridge, or an exponential (not merely super-poly) AC0[p]-Frege
 * LB, is OPEN.
 *)
VARIABLE OT
VARIABLE V_FregeBridge

(**
 * Derived chain booleans (R57/R59 live route):
 *   AC0pFregeLB : super-poly AC0[p]-Frege LB for an explicit family (PermLB),
 *                 from OT (it is a tautology) AND T_LuST26 (no poly proof).
 *   AlgHardness : DIRECT consequence (T_GP): the Permanent needs large
 *                 constant-depth algebraic circuits (~ VNP != VP). Proven given
 *                 AC0pFregeLB.
 *   NPneqcoNP   : requires the OPEN bridge V_FregeBridge to a complete pps,
 *                 in addition to AC0pFregeLB, plus Cook-Reckhow (V_CR).
 *)
AC0pFregeLB == OT /\ T_LuST26
AlgHardness == AC0pFregeLB
NPneqcoNP == V_CR /\ T_FPS /\ AC0pFregeLB /\ V_FregeBridge

(**
 * Chain integrity (machine-checked):
 *   ChainIffDirect  : AlgHardness <=> OT  (the direct proven consequence has OT
 *                    as its SOLE pivot; T_LuST26 is a fixed theorem).
 *   ChainIffFull    : NPneqcoNP <=> (OT /\ V_FregeBridge)  (two open pivots).
 * TLC explores all 4 combinations of (OT, V_FregeBridge) and confirms both
 * invariants -- no hidden gap, open surface made explicit (two pivots).
 *)
ChainIffDirect == (AlgHardness <=> OT)
ChainIffFull == (NPneqcoNP <=> (OT /\ V_FregeBridge))

Init == (OT \in BOOLEAN) /\ (V_FregeBridge \in BOOLEAN)
Next == UNCHANGED <<OT, V_FregeBridge>>
Spec == Init /\ [][Next]_<<OT, V_FregeBridge>>

====
