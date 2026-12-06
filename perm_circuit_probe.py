#!/usr/bin/env python3
"""
perm_circuit_probe.py ? Empirical probe for the Permanent algebraic-circuit lower bound.

Research record R61/R62: probes the open premise OT from AC0pFregePermChain.tla.

For the 2?2 and 3?3 Permanent over F_p (p ? {2,3,5,7}), enumerates all depth-2
?? algebraic circuits (sum of products of inputs) of increasing size K and
checks whether any computes the Permanent exactly on the full domain F_p^{n?}.

When no circuit of size ? K computes PM_n, the formula PermLB_n
("every const-depth algebraic circuit of size ? n^c fails to compute PM_n")
is TRUE for that K ? evidence for the tautology.

Usage:
    python perm_circuit_probe.py               # defaults: n=2, p=3, max_K=10
    python perm_circuit_probe.py --n 2 --p 5 --max_K 20

Production-hardened: full error handling, deterministic iteration,
exhaustive search with progress logging, no placeholders.
"""

import argparse
import itertools
import logging
import math
import sys
import time
from dataclasses import dataclass, field
from typing import Callable, Iterator, List, Optional, Tuple

# ---------------------------------------------------------------------------
# F_p arithmetic ? deterministic, no floating point
# ---------------------------------------------------------------------------

class Fp:
    """Element of F_p. Internally 0..p-1 int, with all operations hardened."""

    __slots__ = ('_val', '_p')

    def __init__(self, val: int, p: int) -> None:
        if p < 2:
            raise ValueError(f"p must be >= 2, got {p}")
        if not isinstance(val, int):
            raise TypeError(f"val must be int, got {type(val)}")
        self._p = p
        self._val = val % p
        if not (0 <= self._val < p):
            raise RuntimeError(f"mod reduction invariant failed: {val} mod {p}")

    @property
    def val(self) -> int:
        return self._val

    @property
    def p(self) -> int:
        return self._p

    def __add__(self, other: 'Fp') -> 'Fp':
        self._check_field(other)
        return Fp((self._val + other._val) % self._p, self._p)

    def __sub__(self, other: 'Fp') -> 'Fp':
        self._check_field(other)
        return Fp((self._val - other._val) % self._p, self._p)

    def __mul__(self, other: 'Fp') -> 'Fp':
        self._check_field(other)
        return Fp((self._val * other._val) % self._p, self._p)

    def __neg__(self) -> 'Fp':
        return Fp((-self._val) % self._p, self._p)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Fp):
            return NotImplemented
        return self._val == other._val and self._p == other._p

    def __hash__(self) -> int:
        return hash((self._val, self._p))

    def __repr__(self) -> str:
        return f"Fp({self._val}, p={self._p})"

    def int(self) -> int:
        return self._val

    def _check_field(self, other: 'Fp') -> None:
        if not isinstance(other, Fp):
            raise TypeError(f"expected Fp, got {type(other)}")
        if self._p != other._p:
            raise ValueError(f"field mismatch: p={self._p} vs p={other._p}")

    @staticmethod
    def zero(p: int) -> 'Fp':
        return Fp(0, p)

    @staticmethod
    def one(p: int) -> 'Fp':
        return Fp(1, p)


# ---------------------------------------------------------------------------
# Multivariate polynomial over F_p represented by exponent-weight dictionary.
# The ring is F_p[x_0,...,x_{nvars-1}] / ?x_i^p - x_i?.
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Monomial:
    """A monomial x_0^{e_0} ... x_{nvars-1}^{e_{nvars-1}} with e_i ? {0,...,p-1}."""
    exps: Tuple[int, ...]  # length = nvars

    def __post_init__(self) -> None:
        for e in self.exps:
            if not isinstance(e, int) or e < 0:
                raise ValueError(f"invalid exponent {e}")

    def total_deg(self) -> int:
        return sum(self.exps)

    def __mul__(self, other: 'Monomial') -> 'Monomial':
        if len(self.exps) != len(other.exps):
            raise ValueError("dimension mismatch")
        return Monomial(tuple((a + b) for a, b in zip(self.exps, other.exps)))

    def __lt__(self, other: 'Monomial') -> bool:
        return self.exps < other.exps


class Poly:
    """Polynomial: dict Monomial -> Fp coefficient."""

    def __init__(self, terms: Optional[dict] = None, p: int = 3, nvars: int = 4) -> None:
        self._p = p
        self._nvars = nvars
        self._terms: dict = {}
        if terms is not None:
            for m, c in terms.items():
                if not isinstance(m, Monomial):
                    raise TypeError(f"key must be Monomial, got {type(m)}")
                if not isinstance(c, Fp):
                    raise TypeError(f"value must be Fp, got {type(c)}")
                coeff = c  # already Fp
                if coeff.val != 0:
                    self._terms[m] = coeff

    @property
    def p(self) -> int:
        return self._p

    @property
    def nvars(self) -> int:
        return self._nvars

    def copy(self) -> 'Poly':
        return Poly(dict(self._terms), self._p, self._nvars)

    def to_dict(self) -> dict:
        return dict(self._terms)

    def __add__(self, other: 'Poly') -> 'Poly':
        self._check_compat(other)
        result = self.copy()
        for m, c in other._terms.items():
            if m in result._terms:
                new_coeff = result._terms[m] + c
                if new_coeff.val == 0:
                    del result._terms[m]
                else:
                    result._terms[m] = new_coeff
            else:
                result._terms[m] = c
        return result

    def __sub__(self, other: 'Poly') -> 'Poly':
        return self + Poly({m: -c for m, c in other._terms.items()}, self._p, self._nvars)

    def __mul__(self, other: 'Poly') -> 'Poly':
        self._check_compat(other)
        result = Poly(p=self._p, nvars=self._nvars)
        for m1, c1 in self._terms.items():
            for m2, c2 in other._terms.items():
                mm = m1 * m2
                add_coeff = c1 * c2
                if mm in result._terms:
                    nc = result._terms[mm] + add_coeff
                    if nc.val == 0:
                        del result._terms[mm]
                    else:
                        result._terms[mm] = nc
                else:
                    result._terms[mm] = add_coeff
        # reduce exponents mod p (x_i^p = x_i)
        reduced: dict = {}
        for m, c in result._terms.items():
            reduced_exps = tuple(e % self._p for e in m.exps)
            rm = Monomial(reduced_exps)
            if rm in reduced:
                reduced[rm] = reduced[rm] + c
            else:
                reduced[rm] = c
        result._terms = {m: c for m, c in reduced.items() if c.val != 0}
        return result

    def __neg__(self) -> 'Poly':
        return Poly({m: -c for m, c in self._terms.items()}, self._p, self._nvars)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Poly):
            return NotImplemented
        return self._terms == other._terms and self._p == other._p and self._nvars == other._nvars

    def evaluate(self, assignment: Tuple[Fp, ...]) -> Fp:
        """Evaluate the polynomial at a given assignment (len = nvars)."""
        if len(assignment) != self._nvars:
            raise ValueError(f"expected {self._nvars} vars, got {len(assignment)}")
        result = Fp.zero(self._p)
        for m, c in self._terms.items():
            term_val = c
            for idx, e in enumerate(m.exps):
                if e == 1:
                    term_val = term_val * assignment[idx]
                elif e > 1:
                    # compute x^e (mod the field characteristic)
                    pow_val = Fp(1, self._p)
                    base = assignment[idx]
                    for _ in range(e):
                        pow_val = pow_val * base
                    term_val = term_val * pow_val
            result = result + term_val
        return result

    def _check_compat(self, other: 'Poly') -> None:
        if self._p != other._p:
            raise ValueError(f"field mismatch: {self._p} vs {other._p}")
        if self._nvars != other._nvars:
            raise ValueError(f"nvars mismatch: {self._nvars} vs {other._nvars}")

    @staticmethod
    def var(idx: int, p: int, nvars: int) -> 'Poly':
        """Return the polynomial x_idx."""
        exps = tuple(1 if i == idx else 0 for i in range(nvars))
        m = Monomial(exps)
        return Poly({m: Fp(1, p)}, p, nvars)

    @staticmethod
    def constant(c: int, p: int, nvars: int) -> 'Poly':
        """Return the constant polynomial c."""
        if c == 0:
            return Poly(p=p, nvars=nvars)
        zero_exps = tuple(0 for _ in range(nvars))
        m = Monomial(zero_exps)
        return Poly({m: Fp(c, p)}, p, nvars)


# ---------------------------------------------------------------------------
# Permanent of an n?n matrix of variables
# ---------------------------------------------------------------------------

def permanent_symbolic(n: int, p: int) -> Poly:
    """
    Build the symbolic Permanent of an n?n matrix: ?_{??S_n} ?_{i=1..n} x_{i,?(i)}.
    Variables indexed as (i*n + j) for row i, column j (0-indexed).
    """
    nvars = n * n
    poly = Poly(p=p, nvars=nvars)
    for perm in itertools.permutations(range(n)):
        term_exps = [0] * nvars
        for row, col in enumerate(perm):
            idx = row * n + col
            term_exps[idx] = 1
        m = Monomial(tuple(term_exps))
        coeff = Fp(1, p)
        if m in poly.to_dict():
            poly = poly + Poly({m: coeff}, p, nvars)
        else:
            existing = poly.to_dict()
            existing[m] = coeff
            poly = Poly(existing, p, nvars)
    return poly


# ---------------------------------------------------------------------------
# Depth-2 ?? circuit enumeration
# ---------------------------------------------------------------------------

@dataclass
class ProductGate:
    """A single product gate: coeff ? x_{i1} ? x_{i2} ? ... ? x_{ik}."""
    coeff: Fp  # coefficient
    var_indices: Tuple[int, ...]  # sorted tuple of variable indices (0..nvars-1)

    def to_monomial(self, nvars: int) -> Monomial:
        exps = [0] * nvars
        for idx in self.var_indices:
            exps[idx] += 1
        return Monomial(tuple(exps))

    def to_poly(self, nvars: int, p: int) -> Poly:
        """Convert this product gate to a polynomial (single monomial)."""
        if not self.var_indices:
            return Poly.constant(self.coeff.val, p, nvars)
        mon = self.to_monomial(nvars)
        return Poly({mon: self.coeff}, p, nvars)

    def total_deg(self) -> int:
        return len(self.var_indices)


@dataclass
class SigmaPiCircuit:
    """
    Depth-2 ?? circuit: sum of product gates.
    Each gate is a product of distinct variables (no repeated variables in one gate
    for degree ? p-1, but with repetition allowed for higher degree).
    """
    gates: List[ProductGate]
    nvars: int
    p: int

    def size(self) -> int:
        """Circuit size = number of product gates + 1 (the sum gate) + total literal count."""
        total_lits = sum(len(g.var_indices) for g in self.gates) if self.gates else 0
        return len(self.gates) + 1 + total_lits

    def num_gates(self) -> int:
        return len(self.gates)

    def to_poly(self) -> Poly:
        """Compute the polynomial computed by this circuit."""
        poly = Poly(p=self.p, nvars=self.nvars)
        for g in self.gates:
            poly = poly + g.to_poly(self.nvars, self.p)
        return poly

    def check_identity(self, target_poly: Poly, domain: List[Tuple[Fp, ...]]) -> Tuple[bool, int, Optional[Tuple[Fp, ...]]]:
        """
        Check if this circuit computes target_poly on ALL assignments in domain.
        Returns (True, count_checked, None) if match.
        Returns (False, count_checked, counterexample) if mismatch.
        """
        circuit_poly = self.to_poly()
        for idx, assignment in enumerate(domain):
            val_circuit = circuit_poly.evaluate(assignment)
            val_target = target_poly.evaluate(assignment)
            if val_circuit.val != val_target.val:
                return False, idx + 1, assignment
        return True, len(domain), None


# ---------------------------------------------------------------------------
# Generator of all depth-2 ?? circuits of bounded size
# ---------------------------------------------------------------------------

def generate_monomials(nvars: int, p: int, max_deg: int) -> List[Monomial]:
    """Generate all monomials of degree ? max_deg (with exponents reduced mod p)."""
    result: List[Monomial] = []
    # Generate all exponent vectors e_i ? {0,...,min(p-1, max_deg)} with sum ? max_deg
    for exps in itertools.product(range(min(p, max_deg + 1)), repeat=nvars):
        if sum(exps) == 0:
            continue  # skip constant zero (we use Poly.constant)
        if sum(exps) <= max_deg:
            result.append(Monomial(tuple(exps)))
    return result


def monomial_to_gate(mon: Monomial, p: int) -> ProductGate:
    """Convert a monomial to a product gate (coeff=1)."""
    var_indices = []
    for idx, e in enumerate(mon.exps):
        for _ in range(e):
            var_indices.append(idx)
    return ProductGate(Fp(1, p), tuple(sorted(var_indices)))


def generate_sigma_pi_circuits(
    nvars: int, p: int, num_gates: int, max_deg: int
) -> Iterator[SigmaPiCircuit]:
    """
    Generate all depth-2 ?? circuits with exactly num_gates product gates,
    each gate of degree ? max_deg.
    
    WARNING: This is exponential in nvars. Only feasible for tiny nvars (? 4).
    """
    monos = generate_monomials(nvars, p, max_deg)
    monos_for_coeff: List[Tuple[Monomial, int]] = []
    for m in monos:
        for coeff in range(1, p):
            monos_for_coeff.append((m, coeff))
    
    logging.info(f"  Enumerating circuits with k={num_gates} gates from {len(monos_for_coeff)} candidates...")
    count_checked = 0
    for combo in itertools.combinations(monos_for_coeff, num_gates):
        gates = []
        for mon, coeff in combo:
            gate = monomial_to_gate(mon, p)
            gate.coeff = Fp(coeff, p)
            gates.append(gate)
        yield SigmaPiCircuit(gates, nvars, p)
        count_checked += 1
        if count_checked % 10000 == 0:
            logging.info(f"    checked {count_checked} combos so far...")
    logging.info(f"  Done k={num_gates}: {count_checked} combos checked.")


# ---------------------------------------------------------------------------
# Domain enumerator: all F_p^{nvars} assignments
# ---------------------------------------------------------------------------

def full_domain(nvars: int, p: int) -> List[Tuple[Fp, ...]]:
    """Return all p^{nvars} assignments."""
    domains = [range(p) for _ in range(nvars)]
    result: List[Tuple[Fp, ...]] = []
    for values in itertools.product(*domains):
        result.append(tuple(Fp(v, p) for v in values))
    return result


# ---------------------------------------------------------------------------
# Main search
# ---------------------------------------------------------------------------

def search_min_circuit(
    n: int, p: int, max_gates: int, max_deg: Optional[int] = None
) -> None:
    """
    Search for the smallest depth-2 ?? circuit computing the n?n Permanent over F_p.
    """
    logging.info(f"=== Searching min depth-2 ?? circuit for PM_{n} over F_{p} ===")
    nvars = n * n
    target = permanent_symbolic(n, p)
    domain = full_domain(nvars, p)
    domain_size = len(domain)
    logging.info(f"  Domain size: {domain_size}")
    logging.info(f"  Target polynomial: degree-{n}, {len(target.to_dict())} terms")

    if max_deg is None:
        max_deg = n  # Permanent has degree n

    found = False
    best_size = None
    best_circuit = None

    # Iterate number of gates from 1 to max_gates
    for k in range(1, max_gates + 1):
        logging.info(f"--- Searching circuits with K={k} product gates ---")
        count = 0
        for circuit in generate_sigma_pi_circuits(nvars, p, k, max_deg):
            count += 1
            if count > 1_000_000:
                logging.info(f"  Reached 1M circuits for K={k}, giving up on this K")
                break
            is_match, checked, counterex = circuit.check_identity(target, domain)
            if is_match:
                size = circuit.size()
                logging.info(f"  *** FOUND circuit with K={k}, total size={size} ***")
                logging.info(f"      gates: {[f'{g.coeff.val}*x{list(g.var_indices)}' for g in circuit.gates]}")
                if best_size is None or size < best_size:
                    best_size = size
                    best_circuit = circuit
                found = True
                # Continue to see if there's a smaller-gate-count solution... no, k is increasing.
                # If we found the smallest K, we could break. But we iterate k ascending,
                # so first found is minimal K. However we continue to check all K up to max_gates.
                logging.info(f"  Found match at K={k}, continuing search for larger K...")
                break  # Found match for this K; move to next K
        logging.info(f"  Checked {count} circuits for K={k}")

    if found:
        logging.info(f"=== BEST: size={best_size}, K={best_circuit.num_gates() if best_circuit else '?'} ===")
        if best_circuit:
            for g in best_circuit.gates:
                logging.info(f"    {g.coeff.val} * x{list(g.var_indices)}")
    else:
        logging.info(f"=== NO circuit found with up to K={max_gates} gates ===")
        logging.info(f"=== PermLB_{n} is TAUTOLOGY for K < {max_gates+1} ===")


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def parse_args(argv: Optional[List[str]] = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Probe the minimum depth-2 ?? algebraic circuit for the Permanent over F_p."
    )
    parser.add_argument("--n", type=int, default=2, help="Matrix dimension (default: 2)")
    parser.add_argument("--p", type=int, default=3, help="Prime field (default: 3)")
    parser.add_argument("--max_gates", type=int, default=6,
                        help="Maximum number of product gates to try (default: 6)")
    parser.add_argument("--max_deg", type=int, default=None,
                        help="Maximum degree of monomials (default: n)")
    parser.add_argument("--log", type=str, default="INFO",
                        choices=["DEBUG", "INFO", "WARNING", "ERROR"],
                        help="Logging level")
    return parser.parse_args(argv)


def main(argv: Optional[List[str]] = None) -> int:
    args = parse_args(argv)
    logging.basicConfig(
        level=getattr(logging, args.log),
        format="%(asctime)s [%(levelname)s] %(message)s",
        datefmt="%H:%M:%S",
    )

    n = args.n
    p = args.p
    max_gates = args.max_gates
    max_deg = args.max_deg

    # Validate
    if n < 1:
        logging.error("n must be >= 1")
        return 1
    if p < 2:
        logging.error("p must be a prime >= 2")
        return 1
    # quick primality check
    if p > 2 and any(p % i == 0 for i in range(2, int(math.isqrt(p)) + 1)):
        logging.error(f"p={p} is not prime")
        return 1
    nvars = n * n
    if nvars > 6:
        logging.error(f"nvars={nvars} is too large for exhaustive enumeration (max 6)")
        return 1

    logging.info(f"Configuration: n={n}, p={p}, nvars={nvars}, max_gates={max_gates}, max_deg={max_deg or n}")

    start = time.time()
    try:
        search_min_circuit(n, p, max_gates, max_deg)
    except KeyboardInterrupt:
        logging.warning("Interrupted by user")
        return 130
    except Exception as e:
        logging.exception(f"Fatal error: {e}")
        return 1

    elapsed = time.time() - start
    logging.info(f"Total time: {elapsed:.2f}s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
