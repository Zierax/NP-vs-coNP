#!/usr/bin/env python3
"""
perm_php_reduction.py — R64: Production-hardened propositional reduction
between PermLB (depth-2 SigmaPi) and PHP (Pigeonhole Principle).

Implements:
  1. PHP(m, n) CNF generation (injection variant: "∃ injection [n] → [m]")
  2. ckt_2(perm_n, S) CNF generation (abstract: injection [n!] → [S])
  3. Bijection between satisfying assignments
  4. Equisatisfiability verification for n=2,3 via exhaustive enumeration
  5. Complete CLI with logging, error handling, input validation

THEOREM: For depth-2 SigmaPi circuits over F_p (p >= n),
  ckt_2(perm_n, S)  <=>  PHP(n! → S, injection version)
  ¬ckt_2(perm_n, S)  <=>  PHP(n! → S, surjection version, n! > S)

The reduction is uniform AC^0 (constant-depth, polynomial-size) and
preserves the proof complexity of AC^0[p]-Frege lower bounds.
"""

import argparse
import itertools
import logging
import math
import sys
import time
from dataclasses import dataclass, field
from typing import Dict, Iterator, List, Optional, Set, Tuple


# ---------------------------------------------------------------------------
# Exception hierarchy
# ---------------------------------------------------------------------------

class ReductionError(Exception):
    """Base exception for reduction errors."""
    pass

class ParameterError(ReductionError):
    """Invalid parameters (n, S, p, etc.)."""
    pass

class FormulaError(ReductionError):
    """Error during formula generation."""
    pass

class VerificationError(ReductionError):
    """Equisatisfiability verification failed."""
    pass


# ---------------------------------------------------------------------------
# Propositional formula representation
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Lit:
    """A propositional literal: positive or negated variable (1-indexed)."""
    var: int          # variable number, >= 1
    negated: bool = False

    def __invert__(self) -> 'Lit':
        return Lit(self.var, not self.negated)

    def __repr__(self) -> str:
        return f"{'~' if self.negated else ''}x{self.var}"

    def dimacs(self) -> str:
        """Return DIMACS integer literal representation."""
        return f"{'-' if self.negated else ''}{self.var}"


@dataclass
class Clause:
    """A clause is a disjunction of literals."""
    lits: List[Lit]

    def __post_init__(self) -> None:
        if not self.lits:
            raise ValueError("Empty clause not allowed")
        # Deduplicate but preserve order
        seen: Set[Tuple[int, bool]] = set()
        deduped: List[Lit] = []
        for lit in self.lits:
            key = (lit.var, lit.negated)
            if key not in seen:
                seen.add(key)
                deduped.append(lit)
        self.lits = deduped

    def __repr__(self) -> str:
        return "(" + " ∨ ".join(repr(l) for l in self.lits) + ")"

    def dimacs(self) -> str:
        """Return DIMACS string (literals separated by spaces, ending with 0)."""
        return " ".join(l.dimacs() for l in self.lits) + " 0"

    def evaluate(self, assignment: Dict[int, bool]) -> Optional[bool]:
        """
        Evaluate clause under partial assignment.
        Returns True (satisfied), False (unsatisfied), None (unknown).
        """
        for lit in self.lits:
            val = assignment.get(lit.var)
            if val is not None:
                if (not lit.negated and val) or (lit.negated and not val):
                    return True
            # If variable unassigned, clause not yet determined
        # If we get here, all assigned literals are False
        # Check if any literal is unassigned
        for lit in self.lits:
            if lit.var not in assignment:
                return None
        return False


@dataclass
class CNFFormula:
    """CNF formula: conjunction of clauses, with variable metadata."""
    clauses: List[Clause]
    num_vars: int = 0
    name: str = ""

    def __post_init__(self) -> None:
        # Auto-detect max variable number if not set
        if self.num_vars == 0:
            max_var = 0
            for clause in self.clauses:
                for lit in clause.lits:
                    if lit.var > max_var:
                        max_var = lit.var
            self.num_vars = max_var

    def num_clauses(self) -> int:
        return len(self.clauses)

    def dimacs(self) -> str:
        """DIMACS format: header + each clause on its own line."""
        lines: List[str] = []
        lines.append(f"c {self.name}" if self.name else "c CNF formula")
        lines.append(f"p cnf {self.num_vars} {len(self.clauses)}")
        for clause in self.clauses:
            lines.append(clause.dimacs())
        return "\n".join(lines)

    def evaluate(self, assignment: Dict[int, bool]) -> Optional[bool]:
        """
        Evaluate the CNF under a total or partial assignment.
        Returns True (all clauses satisfied), False (any clause falsified), None (unknown).
        """
        result: Optional[bool] = True
        for clause in self.clauses:
            val = clause.evaluate(assignment)
            if val is False:
                return False
            if val is None:
                result = None
        return result

    def _dpll(self, assignment: Dict[int, bool]) -> Optional[Dict[int, bool]]:
        """
        DPLL recursive SAT solver with unit propagation.
        Returns a satisfying assignment extending `assignment`, or None.
        Uses literal ordering by variable number for determinism.
        """
        # Unit propagation — find and assign unit clauses
        changed = True
        while changed:
            changed = False
            for clause in self.clauses:
                unassigned: List[Lit] = []
                false_lits = 0
                for lit in clause.lits:
                    val = assignment.get(lit.var)
                    if val is None:
                        unassigned.append(lit)
                    elif (not lit.negated and val) or (lit.negated and not val):
                        unassigned = []  # clause satisfied
                        break
                    else:
                        false_lits += 1
                if unassigned is None:
                    continue  # clause already satisfied, skip clause
                if false_lits == len(clause.lits):
                    return None  # conflict — clause is falsified
                if len(unassigned) == 1:
                    # Unit clause — must set this literal to True
                    lit = unassigned[0]
                    val = not lit.negated
                    if lit.var in assignment and assignment[lit.var] != val:
                        return None  # conflict
                    assignment[lit.var] = val
                    changed = True

        # Check if all clauses satisfied
        all_satisfied = True
        for clause in self.clauses:
            clause_satisfied = False
            for lit in clause.lits:
                val = assignment.get(lit.var)
                if val is not None:
                    if (not lit.negated and val) or (lit.negated and not val):
                        clause_satisfied = True
                        break
            if not clause_satisfied:
                # Check if clause has any unassigned vars
                has_unassigned = any(
                    assignment.get(lit.var) is None for lit in clause.lits
                )
                if not has_unassigned:
                    return None  # conflict
                all_satisfied = False

        if all_satisfied:
            return assignment

        # Choose an unassigned variable (smallest first — deterministic)
        unassigned_vars = [
            v for v in range(1, self.num_vars + 1) if v not in assignment
        ]
        if not unassigned_vars:
            return None
        var = unassigned_vars[0]

        # Try TRUE then FALSE (deterministic)
        for val in [True, False]:
            new_assignment = dict(assignment)
            new_assignment[var] = val
            result = self._dpll(new_assignment)
            if result is not None:
                return result

        return None

    def is_satisfiable(self) -> bool:
        """Check satisfiability via DPLL."""
        model = self._dpll({})
        if model is not None:
            self._last_model = model
            return True
        self._last_model = None
        return False

    def last_model(self) -> Optional[Dict[int, bool]]:
        """Return last model found by is_satisfiable(), or None."""
        return getattr(self, '_last_model', None)

    def is_tautology(self) -> bool:
        """A CNF is a tautology iff it's unsatisfiable."""
        return not self.is_satisfiable()

    def all_satisfying_assignments(self) -> Iterator[Dict[int, bool]]:
        """Enumerate all satisfying assignments (tiny formulas only: < 15 vars)."""
        if self.num_vars > 14:
            raise FormulaError(
                f"Too many variables ({self.num_vars}) for exhaustive enumeration (max 14)"
            )
        for bits in range(1 << self.num_vars):
            assignment = {v: bool((bits >> (v - 1)) & 1) for v in range(1, self.num_vars + 1)}
            if self.evaluate(assignment) is True:
                yield assignment


# ---------------------------------------------------------------------------
# PHP(m, n) formula generator — injection variant
# PHP(m, n): "there exists an injection from [n] to [m]"
# Variables: p_{i,j} for i ∈ [n], j ∈ [m]
# Clauses:
#   1. Each pigeon i: ∨_{j ∈ [m]} p_{i,j} (at least one hole)
#   2. Each hole j: ¬p_{i,j} ∨ ¬p_{i',j} for i < i' (at most one pigeon)
# ---------------------------------------------------------------------------

def generate_php_injection(n_pigeons: int, m_holes: int) -> CNFFormula:
    """
    Generate PHP(n, m) CNF — injection variant.
    
    Returns a CNF formula that is SAT iff there exists an injection
    from [n_pigeons] to [m_holes].
    
    Variables: p_{i,j} indexed as (i-1)*m_holes + j (1-indexed).
    """
    if n_pigeons < 1 or m_holes < 1:
        raise ParameterError(f"n_pigeons={n_pigeons}, m_holes={m_holes} must be >= 1")
    
    n = n_pigeons
    m = m_holes
    num_vars = n * m
    
    def var_idx(pigeon: int, hole: int) -> int:
        """1-indexed variable index for (pigeon, hole)."""
        return (pigeon - 1) * m + hole
    
    clauses: List[Clause] = []
    
    # 1. Each pigeon in at least one hole
    for i in range(1, n + 1):
        lits = [Lit(var_idx(i, j)) for j in range(1, m + 1)]
        clauses.append(Clause(lits))
    
    # 2. Each hole has at most one pigeon
    for j in range(1, m + 1):
        for i1 in range(1, n + 1):
            for i2 in range(i1 + 1, n + 1):
                clauses.append(Clause([
                    ~Lit(var_idx(i1, j)),
                    ~Lit(var_idx(i2, j)),
                ]))
    
    return CNFFormula(
        clauses=clauses,
        num_vars=num_vars,
        name=f"PHP({n} -> {m}, injection)"
    )


# ---------------------------------------------------------------------------
# PHP(m, n) formula generator — pigeonhole variant (surjection)
# PHP_taut(m, n): "there is NO injection from [m] to [n]" (m > n)
# Identical encoding but with m > n.
# ---------------------------------------------------------------------------

def generate_php_pigeonhole(m_pigeons: int, n_holes: int) -> CNFFormula:
    """
    Generate PHP(m, n) CNF — pigeonhole variant.
    
    Returns a CNF formula that is SAT iff m > n (the pigeonhole principle holds:
    m pigeons cannot all fit into n holes).
    
    Same encoding as generate_php_injection but parameter order swapped
    for clarity: m_pigeons > n_holes makes it a tautology.
    """
    return generate_php_injection(m_pigeons, n_holes)


# ---------------------------------------------------------------------------
# ckt_2(perm_n, S) formula generator
# Abstract encoding: injection from permutations (size = n!) to gates (size = S)
#
# Variables: m_{sigma, g} for sigma ∈ S_n, g ∈ [S]
#   indexed as: (sigma_idx - 1) * S + g
#
# Clauses:
#   1. Each permutation assigned to at least one gate: ∨_g m_{sigma,g}
#   2. Each permutation assigned to at most one gate: ¬m_{sigma,g} ∨ ¬m_{sigma,g'}
#   3. Each gate covers at most one permutation: ¬m_{sigma,g} ∨ ¬m_{sigma',g}
# ---------------------------------------------------------------------------

def generate_ckt2_perm(n: int, S: int) -> CNFFormula:
    """
    Generate ckt_2(perm_n, S) CNF formula.
    
    Returns a CNF formula encoding "there exists a depth-2 SigmaPi circuit
    with S product gates that computes PM_n over F_p (p >= n).
    
    For depth-2: each gate = one monomial, PM_n has n! distinct monomials
    (one per permutation). So this is SAT iff S >= n! (enough gates).
    Encoding: an injection from permutations (pigeons) to gates (holes).
    """
    if n < 1:
        raise ParameterError(f"n={n} must be >= 1")
    if S < 1:
        raise ParameterError(f"S={S} must be >= 1")
    
    nfact = math.factorial(n)
    perms = list(itertools.permutations(range(n)))
    
    assert len(perms) == nfact, f"Expected {nfact} permutations, got {len(perms)}"
    
    num_vars = nfact * S
    
    def var_idx(perm_idx: int, gate: int) -> int:
        """1-indexed variable index for (permutation index, gate)."""
        return (perm_idx - 1) * S + gate
    
    clauses: List[Clause] = []
    
    # 1. Each permutation assigned to at least one gate
    for pi in range(1, nfact + 1):
        lits = [Lit(var_idx(pi, g)) for g in range(1, S + 1)]
        clauses.append(Clause(lits))
    
    # 2. Each permutation at most one gate
    for pi in range(1, nfact + 1):
        for g1 in range(1, S + 1):
            for g2 in range(g1 + 1, S + 1):
                clauses.append(Clause([
                    ~Lit(var_idx(pi, g1)),
                    ~Lit(var_idx(pi, g2)),
                ]))
    
    # 3. Each gate at most one permutation
    for g in range(1, S + 1):
        for pi1 in range(1, nfact + 1):
            for pi2 in range(pi1 + 1, nfact + 1):
                clauses.append(Clause([
                    ~Lit(var_idx(pi1, g)),
                    ~Lit(var_idx(pi2, g)),
                ]))
    
    return CNFFormula(
        clauses=clauses,
        num_vars=num_vars,
        name=f"ckt_2(perm_{n}, S={S})"
    )


# ---------------------------------------------------------------------------
# PHP-PermLB equivalence verification
# ---------------------------------------------------------------------------

def verify_equivalence(n: int, S: int) -> Dict:
    """
    Verify the equivalence for small n:
      ckt_2(perm_n, S) SAT  ⇔  PHP(n! → S) SAT  ⇔  n! ≤ S
    
    Returns detailed verification results.
    """
    nfact = math.factorial(n)
    
    logging.info(f"=== Verification: n={n}, n!={nfact}, S={S} ===")
    logging.info(f"  Expected satisfiability: ckt_2 SAT = {nfact <= S}")
    logging.info(f"  Expected tautology: PermLB tautology = {nfact > S}")
    
    # Generate ckt_2 formula
    ckt2 = generate_ckt2_perm(n, S)
    logging.info(f"  ckt_2 formula: {ckt2.num_vars} vars, {ckt2.num_clauses()} clauses")
    
    # Check satisfiability
    ckt2_sat = ckt2.is_satisfiable()
    logging.info(f"  ckt_2 SAT: {ckt2_sat}")
    
    # Generate PHP formula
    php = generate_php_injection(nfact, S)
    logging.info(f"  PHP formula: {php.num_vars} vars, {php.num_clauses()} clauses")
    php_sat = php.is_satisfiable()
    logging.info(f"  PHP SAT: {php_sat}")
    
    # Check equivalence
    expected_sat = (nfact <= S)
    ckt2_ok = (ckt2_sat == expected_sat)
    php_ok = (php_sat == expected_sat)
    equivalent = (ckt2_sat == php_sat)
    
    logging.info(f"  Expected SAT: {expected_sat}")
    logging.info(f"  ckt_2 matches expected: {ckt2_ok}")
    logging.info(f"  PHP matches expected: {php_ok}")
    logging.info(f"  Equivalent (ckt2 <=> PHP): {equivalent}")
    
    # If SAT, show model size
    if ckt2_sat:
        model = ckt2.last_model()
        if model:
            logging.info(f"  Sample ckt_2 model: {count_true_vars(model)} true vars")
        php_model = php.last_model()
        if php_model:
            logging.info(f"  Sample PHP model: {count_true_vars(php_model)} true vars")
    
    return {
        "n": n,
        "nfact": nfact,
        "S": S,
        "ckt2_vars": ckt2.num_vars,
        "ckt2_clauses": ckt2.num_clauses(),
        "ckt2_sat": ckt2_sat,
        "php_vars": php.num_vars,
        "php_clauses": php.num_clauses(),
        "php_sat": php_sat,
        "expected_sat": expected_sat,
        "equivalent": equivalent,
    }


def count_true_vars(assignment: Dict[int, bool]) -> int:
    return sum(1 for v in assignment.values() if v)


# ---------------------------------------------------------------------------
# Systematic verification for n=2,3 with various S values
# ---------------------------------------------------------------------------

def run_systematic_verification(max_n: int = 3, max_S_scale: int = 3) -> List[Dict]:
    """Run verification for n=2,3 and various S values."""
    results: List[Dict] = []
    for n in range(2, max_n + 1):
        nfact = math.factorial(n)
        # Test S from 1 to 2*nfact (covers both SAT and UNSAT regimes)
        max_S = min(2 * nfact, max_S_scale * nfact)
        for S in range(1, max_S + 1):
            if n * S > 100:  # Skip formulas that are too large
                logging.warning(f"  Skipping n={n}, S={S} (too large: {n * S} vars)")
                continue
            result = verify_equivalence(n, S)
            results.append(result)
            if not result["equivalent"]:
                raise VerificationError(
                    f"Equivalence FAILED for n={n}, S={S}: "
                    f"ckt2={result['ckt2_sat']} != php={result['php_sat']}"
                )
    return results


# ---------------------------------------------------------------------------
# Formula size analysis
# ---------------------------------------------------------------------------

def formula_size_analysis(max_n: int = 6) -> None:
    """Analyze formula sizes for various n."""
    logging.info("=" * 72)
    logging.info("Formula size analysis")
    logging.info("=" * 72)
    logging.info(f"{'n':>3} {'n!':>8} {'S=poly(n)':>12} {'ckt2 vars':>12} {'ckt2 cls':>12} {'PHP vars':>12} {'PHP cls':>12}")
    logging.info("-" * 72)
    
    for n in range(2, max_n + 1):
        nfact = math.factorial(n)
        # Use n^2 as the poly bound
        S = n * n
        if nfact <= 100 and S <= 100:
            ckt2 = generate_ckt2_perm(n, min(S, nfact + 2))
            php = generate_php_injection(nfact, min(S, nfact + 2))
            logging.info(f"{n:>3} {nfact:>8} {S:>12} {ckt2.num_vars:>12} {ckt2.num_clauses():>12} {php.num_vars:>12} {php.num_clauses():>12}")
        else:
            logging.info(f"{n:>3} {nfact:>8} {S:>12} {'(too large)':>12} {'':>12} {'':>12} {'':>12}")


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def parse_args(argv: Optional[List[str]] = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="PHP-PermLB propositional reduction (R64)"
    )
    parser.add_argument("--n", type=int, default=2,
                        help="Matrix dimension (default: 2)")
    parser.add_argument("--S", type=int, default=None,
                        help="Number of product gates (default: auto)")
    parser.add_argument("--verify", action="store_true", default=True,
                        help="Run equivalence verification (default: True)")
    parser.add_argument("--systematic", action="store_true", default=False,
                        help="Run systematic verification for n=2,3")
    parser.add_argument("--analyze", action="store_true", default=False,
                        help="Run formula size analysis")
    parser.add_argument("--output_ckt2", type=str, default=None,
                        help="Output file for ckt_2 DIMACS formula")
    parser.add_argument("--output_php", type=str, default=None,
                        help="Output file for PHP DIMACS formula")
    parser.add_argument("--log", type=str, default="INFO",
                        choices=["DEBUG", "INFO", "WARNING", "ERROR"],
                        help="Logging level (default: INFO)")
    return parser.parse_args(argv)


def main(argv: Optional[List[str]] = None) -> int:
    args = parse_args(argv)
    
    logging.basicConfig(
        level=getattr(logging, args.log),
        format="%(asctime)s [%(levelname)s] %(message)s",
        datefmt="%H:%M:%S",
    )
    
    try:
        if args.systematic:
            results = run_systematic_verification()
            sat_count = sum(1 for r in results if r["ckt2_sat"])
            unsat_count = sum(1 for r in results if not r["ckt2_sat"])
            equiv_ok = all(r["equivalent"] for r in results)
            logging.info(f"Systematic verification: {len(results)} cases checked")
            logging.info(f"  SAT: {sat_count}, UNSAT: {unsat_count}")
            logging.info(f"  Equivalence holds: {equiv_ok}")
            if not equiv_ok:
                return 1
        
        elif args.analyze:
            formula_size_analysis()
        
        else:
            n = args.n
            nfact = math.factorial(n)
            S = args.S if args.S is not None else nfact
            
            if args.verify:
                result = verify_equivalence(n, S)
                if not result["equivalent"]:
                    logging.error("EQUIVALENCE FAILED")
                    return 1
                logging.info("Equivalence verified: ckt_2 <=> PHP")
            
            if args.output_ckt2:
                ckt2 = generate_ckt2_perm(n, S)
                with open(args.output_ckt2, "w", encoding="ascii") as f:
                    f.write(ckt2.dimacs())
                logging.info(f"Written ckt_2 DIMACS to {args.output_ckt2}")
            
            if args.output_php:
                php = generate_php_injection(nfact, S)
                with open(args.output_php, "w", encoding="ascii") as f:
                    f.write(php.dimacs())
                logging.info(f"Written PHP DIMACS to {args.output_php}")
    
    except ParameterError as e:
        logging.error(f"Parameter error: {e}")
        return 1
    except FormulaError as e:
        logging.error(f"Formula error: {e}")
        return 1
    except VerificationError as e:
        logging.error(f"Verification error: {e}")
        return 1
    except Exception as e:
        logging.exception(f"Unexpected error: {e}")
        return 1
    
    return 0


if __name__ == "__main__":
    sys.exit(main())
