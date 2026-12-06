---- MODULE Fp ----
EXTENDS Integers

(**
 * Fp.tla — arithmetic over the prime field F_p.
 * Parameterised by the CONSTANT P (a prime). Every operator is total and
 * deterministic; non-invertible inputs return a defined (safe) value rather
 * than erroring, so TLC never aborts on a malformed state.
 *)

CONSTANT P

IsPrime(p) == p >= 2 /\ \A d \in 2..(p - 1) : p % d /= 0

ASSUME IsPrime(P)

FieldElems == 0 .. (P - 1)

(**
 * TLA+'s `%` is the Java integer remainder, which is NEGATIVE when the
 * dividend is negative (e.g. (0 - 1) % 2 = -1). Every field operator must
 * therefore return a value in 0..P-1; FpSub in particular needs correction
 * because subtraction is the only one whose raw remainder can be negative.
 *)
FpAdd(a, b) == (a + b) % P
FpSub(a, b) == LET r == (a - b) % P IN IF r >= 0 THEN r ELSE r + P
FpMul(a, b) == (a * b) % P

RECURSIVE FpPow(_, _)
FpPow(a, e) == IF e <= 0 THEN 1 ELSE FpMul(a, FpPow(a, e - 1))

(**
 * Multiplicative inverse. For a = 0 we return 0 (the additive identity) as a
 * safe sentinel; callers that need a true inverse must guard with a /= 0.
 *)
FpInv(a) == IF a = 0 THEN 0 ELSE (CHOOSE x \in FieldElems : FpMul(a, x) = 1)

====
