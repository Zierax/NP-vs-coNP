"""
R53 probe: EGLT "knapsack mod p" instance ks_{w,p} generator + Nullstellensatz-degree
refutation checker over F_p.

Faithful to EGLT (arXiv:2506.17210v1), section 3.1-3.2, for a *simple structured word
family*: balanced words w in {+1,-1}^d with |w_i|=1 (b=1), so every block contributes
exactly 2 variables (x_0,x_1 per positive block; y_0,y_1 per negative block). Blocks
are wired so consecutive positive/negative blocks overlap on a single shared bit, which
yields a connected overlap graph and a trivial scattered partition P_w = {singletons}
with r = |P_w| < p.

This is HONEST INFRASTRUCTURE, not a proof of (OT):
  - It computes the Nullstellensatz refutation degree of ks_{w,p} over F_p.
  - Because the Boolean quotient F_p[x]/(x_i^2-x_i) is inherently multilinear, the
    inverse of ks_{w,p} is automatically a multilinear polynomial of degree <= n.
    => The Nullstellensatz DEGREE does NOT separate the multilinear from the
       non-multilinear setting. The genuine EGLT hardness is CONSTANT-DEPTH CIRCUIT
       SIZE (super-polynomial), which this linear-algebra probe cannot measure.
  - So the probe (a) sanity-checks that ks_{w,p} is UNSAT (1 in the ideal) and reports
    its refutation degree, and (b) documents precisely WHY degree-probing cannot
    resolve the open seam (OT) = non-multilinear constant-depth IPS lower bound.

Run:  python3 probe_kswp.py
"""

import itertools
from functools import lru_cache


def mod_coeff(c, p):
    return c % p


class Poly:
    """Sparse polynomial over F_p in n variables. monomial = tuple of exponents (len n)."""

    __slots__ = ("p", "n", "terms")

    def __init__(self, p, n, terms=None):
        self.p = p
        self.n = n
        self.terms = {}
        if terms:
            for m, c in terms.items():
                c = mod_coeff(c, p)
                if c != 0:
                    self.terms[tuple(m)] = c

    def zero(p, n):
        return Poly(p, n)

    def one(p, n):
        return Poly(p, n, {tuple([0] * n): 1})

    def var(p, n, i):
        m = [0] * n
        m[i] = 1
        return Poly(p, n, {tuple(m): 1})

    def add(self, other):
        t = dict(self.terms)
        for m, c in other.terms.items():
            t[m] = mod_coeff(t.get(m, 0) + c, self.p)
            if t[m] == 0:
                del t[m]
        return Poly(self.p, self.n, t)

    def neg(self):
        return Poly(self.p, self.n, {m: mod_coeff(-c, self.p) for m, c in self.terms.items()})

    def mul(self, other):
        t = {}
        for m1, c1 in self.terms.items():
            for m2, c2 in other.terms.items():
                m = tuple(a + b for a, b in zip(m1, m2))
                c = mod_coeff(c1 * c2, self.p)
                t[m] = mod_coeff(t.get(m, 0) + c, self.p)
                if t[m] == 0:
                    del t[m]
        return Poly(self.p, self.n, t)

    def scalar(self, c):
        c = mod_coeff(c, self.p)
        return Poly(self.p, self.n, {m: mod_coeff(cc * c, self.p) for m, cc in self.terms.items()})

    def pow_mod(self, e):
        # exponentiate then reduce mod Boolean ideal (x_i^2 -> x_i) => multilinearisation
        r = Poly.one(self.p, self.n)
        base = self.reduce_boolean()
        for _ in range(e):
            r = r.mul(base)
            r = r.reduce_boolean()
        return r

    def reduce_boolean(self):
        # x_i^e -> x_i for e>=1 (unique multilinear representative mod x_i^2-x_i)
        t = {}
        for m, c in self.terms.items():
            mm = tuple(1 if e >= 1 else 0 for e in m)
            t[mm] = mod_coeff(t.get(mm, 0) + c, self.p)
            if t[mm] == 0:
                del t[mm]
        return Poly(self.p, self.n, t)

    def degree(self):
        if not self.terms:
            return -1
        return max(sum(m) for m in self.terms)

    def eval(self, point):
        # point: tuple of 0/1 length n
        total = 0
        for m, c in self.terms.items():
            v = 1
            for e, bit in zip(m, point):
                if e:
                    v = (v * bit) % self.p
            total = (total + c * v) % self.p
        return total

    def __repr__(self):
        if not self.terms:
            return "0"
        parts = []
        for m, c in sorted(self.terms.items()):
            if sum(m) == 0:
                parts.append(str(c))
            else:
                vs = "".join(f"x{i}^{e}" if e > 1 else f"x{i}" for i, e in enumerate(m) if e)
                parts.append(f"{c}*{vs}" if vs else str(c))
        return " + ".join(parts)


def build_kswp(p, d, b=1):
    """
    Build the EGLT knapsack-mod-p instance ks_{w,p} for the simple word family:
      w = (+1,-1,+1,-1,...) of length d (balanced, |w_i|=1).
    Variables: for each positive block i (0-based among positives) two vars x0,x1;
               for each negative block j two vars y0,y1.
    Overlap: block k overlaps block k+1 on a single shared bit (chain wiring).
    Returns (Poly ks, int n, int r).
    """
    assert p >= 5, "EGLT requires prime p >= 5"
    assert b == 1, "this probe implements only the b=1 structured family"
    # positive blocks at even positions, negative at odd positions
    pos_blocks = [i for i in range(d) if i % 2 == 0]
    neg_blocks = [i for i in range(d) if i % 2 == 1]
    r = len(pos_blocks)  # scattered partition into singletons; need r < p
    assert r < p, f"need r={r} < p={p}"

    # assign variable indices
    var_of = {}  # ('x', block_idx, bit) or ('y', block_idx, bit) -> global index
    idx = 0
    for bi in pos_blocks:
        for bit in (0, 1):
            var_of[("x", bi, bit)] = idx
            idx += 1
    for bj in neg_blocks:
        for bit in (0, 1):
            var_of[("y", bj, bit)] = idx
            idx += 1
    n = idx

    # For each positive block i, the overlap bit shared with its adjacent negative block(s).
    # With chain wiring, positive block at position 2k overlaps negative block at 2k+1 on bit 0.
    def f_sigma(i_block, sigma_bit):
        # f_sigma^(i) = product over overlapping negative blocks j of f_sigma^(i,j)
        # each f_sigma^(i,j) = 1 - prod_{sigma_j : sigma_j==sigma_bit} (1 - y_{sigma_j})
        prod = Poly.one(p, n)
        # find adjacent negative block(s): in chain, positive block 2k adjacent to negative 2k+1
        for jb in neg_blocks:
            if abs(jb - i_block) == 1:  # adjacent in the chain
                y_idx = var_of[("y", jb, sigma_bit)]
                y = Poly.var(p, n, y_idx)
                inner = Poly.one(p, n).add(y.neg())  # (1 - y)
                prod = prod.mul(inner)
        return prod

    # ks^{(i)} = 1 - ml( (sum_sigma x_sigma * f_sigma)^{p-1} )
    ks_blocks = []
    for i_block in pos_blocks:
        inner = Poly.zero(p, n)
        for sigma_bit in (0, 1):
            x_idx = var_of[("x", i_block, sigma_bit)]
            x = Poly.var(p, n, x_idx)
            inner = inner.add(x.mul(f_sigma(i_block, sigma_bit)))
        powered = inner.pow_mod(p - 1)
        ks_i = Poly.one(p, n).add(powered.neg())
        ks_blocks.append(ks_i.reduce_boolean())

    # ks_{w,p} = sum_j ( prod_{i in P_w^(j)} ks^{(i)} ) - beta,  beta not in {0..r}
    beta = (r + 1) % p  # r+1 not in {0,...,r}
    ks = Poly.zero(p, n)
    for ks_i in ks_blocks:
        ks = ks.add(ks_i)
    ks = ks.add(Poly(p, n, {tuple([0] * n): mod_coeff(-beta, p)}))
    ks = ks.reduce_boolean()
    return ks, n, r


def zhegalkin(poly, p, n):
    """Convert a (multilinear) polynomial to its value table on {0,1}^n, then to the
    inverse value table, then back to a multilinear polynomial via Mobius inversion."""
    N = 1 << n
    val = [poly.eval(tuple((v >> i) & 1 for i in range(n))) for v in range(N)]
    # verify UNSAT: ks != 0 on every Boolean point
    nonzero = all(v != 0 for v in val)
    inv = [pow(v, p - 2, p) if v != 0 else 0 for v in val]  # Fermat inverse
    # Mobius / Zhegalkin inversion: coeff of monomial m (bitmask) = sum_{sub \subseteq m} (-1)^{|m|-|sub|} inv[sub]
    coeffs = [0] * N
    for mask in range(N):
        s = 0
        sub = mask
        while True:
            # parity of bits in (mask XOR sub)
            x = mask ^ sub
            parity = bin(x).count("1")
            s = (s + ((1 if parity % 2 == 0 else -1)) * inv[sub]) % p
            if sub == 0:
                break
            sub = (sub - 1) & mask
        coeffs[mask] = s % p
    terms = {}
    for mask, c in enumerate(coeffs):
        if c != 0:
            m = tuple((mask >> i) & 1 for i in range(n))
            terms[m] = c
    inv_poly = Poly(p, n, terms)
    return inv_poly, nonzero


def main():
    print("=" * 72)
    print("R53 probe: EGLT knapsack-mod-p instance ks_{w,p}  (b=1 structured family)")
    print("=" * 72)
    print("NOTE: this measures NULLSTELLENSATZ DEGREE, which cannot separate")
    print("      multilinear vs non-multilinear (Boolean quotient is multilinear).")
    print("      The genuine EGLT hardness is CONSTANT-DEPTH CIRCUIT SIZE (open OT).")
    print("-" * 72)
    for p in (5, 7):
        for d in (2, 4, 6):
            try:
                ks, n, r = build_kswp(p, d, b=1)
            except AssertionError as e:
                print(f"p={p} d={d}: skip ({e})")
                continue
            inv_poly, nonzero = zhegalkin(ks, p, n)
            deg_total = ks.degree() + inv_poly.degree()
            status = "UNSAT (1 in ideal)" if nonzero else "SAT (probe ERROR)"
            print(f"p={p:2d} d={d:2d}  n={n:2d} r={r}  "
                  f"deg(ks)={ks.degree()}  deg(mult inverse)={inv_poly.degree()}  "
                  f"NS-degree={deg_total}  -> {status}")
    print("-" * 72)
    print("Interpretation: NS-degree grows ~linearly with n (<= n + deg(ks)); both the")
    print("multilinear and non-multilinear settings give the SAME multilinear inverse,")
    print("so degree-probing cannot exhibit EGLT's super-polynomial SIZE separation.")
    print("Resolving (OT) requires a constant-depth circuit SIZE lower bound -- a pure")
    print("mathematics open problem, not an empirical one.")


if __name__ == "__main__":
    main()
