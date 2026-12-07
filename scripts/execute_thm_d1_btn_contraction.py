#!/usr/bin/env python3
"""
Live Executable Implementation and Verification of OpenAI [378] Theorem D.1
(Appendix D.4) for BOTH p = 2 (original) and p = 5 (bipartite-asymmetric
p-adic generalization), contracting real Boolean Tensor Networks (BTNs):

  1. Core algebraic identities of Appendix D.4:
     - Lemma D.4: integrality and p-adic content of Cauchy kernel W(t + alpha*z)
     - Lemma D.5: exact v_p(E_t(0)) matching PadicPrimeOptimum.lean M_p_finite
     - Eq. (D.12): p-adic geometric-series mode expansion with b >= 1
     - Bipartite-asymmetric linear packet bijection for p = 5 (all 4 nonzero residues)
  2. Random bipartite BTNs (m = 10..18) with arbitrary nonlinear local predicates,
     parallel multi-edges, isolated vertices, ell = 1 and ell = 3 truncated rings
     (Z / p^{P_0} Z)[V]/(V^ell), depth-2 recursion (testing canonical lifting of
     both original and created packet tensors across increasing precisions),
     multi-level a = 2 (u = 2, b >= 1 modes) for both p = 2 and p = 5.
  3. Genuine parsimonious bit-level bipartite factoring BTNs for N = 15, 21, 35, 9, 17.
  4. Genuine (2, 1)-QCSD quasi-cyclic syndrome decoding parity-check + weight BTNs.

Zero external dependencies (pure Python 3 exact integer arithmetic).
"""

import math
import random
import time
from collections import defaultdict
from dataclasses import dataclass
from typing import Callable, Dict, List, Optional, Tuple


# ============================================================================
# 1. Exact p-adic Valuation and Unramified Extension Ring O / (p^P) = (Z/p^P)[U]/(f)
#    and Truncated Polynomial Algebra A_P = (O / p^P)[V] / (V^ell)
# ============================================================================

def v_p(n: int, p: int) -> int:
    """Exact p-adic valuation of nonzero integer n."""
    assert n != 0
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def poly_mod_p_mul(a: List[int], b: List[int], p: int) -> List[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] = (res[i + j] + x * y) % p
    while res and res[-1] == 0:
        res.pop()
    return res


def poly_mod_p_rem(a: List[int], b: List[int], p: int) -> List[int]:
    a = [x % p for x in a]
    while a and a[-1] == 0:
        a.pop()
    deg_b = len(b) - 1
    inv_lead = pow(b[-1], p - 2, p)
    while len(a) - 1 >= deg_b and a:
        coeff = (a[-1] * inv_lead) % p
        shift = len(a) - 1 - deg_b
        for i in range(deg_b + 1):
            a[shift + i] = (a[shift + i] - coeff * b[i]) % p
        while a and a[-1] == 0:
            a.pop()
    return a


def is_irreducible_mod_p(f: List[int], p: int) -> bool:
    """Deterministic irreducibility test over F_p using Rabin's criterion."""
    deg = len(f) - 1
    if deg <= 1:
        return deg == 1
    # Compute x^{p^k} mod f by repeated p-th powering
    # Check x^{p^deg} == x mod f and gcd(x^{p^{deg/q}} - x, f) == 1 for prime q | deg
    def poly_pow_mod(base: List[int], exp: int) -> List[int]:
        res = [1]
        b = poly_mod_p_rem(base, f, p)
        e = exp
        while e > 0:
            if e & 1:
                res = poly_mod_p_rem(poly_mod_p_mul(res, b, p), f, p)
            b = poly_mod_p_rem(poly_mod_p_mul(b, b, p), f, p)
            e >>= 1
        return res

    def poly_gcd(a: List[int], b: List[int]) -> List[int]:
        while b:
            a, b = b, poly_mod_p_rem(a, b, p)
        return a

    # Factor deg
    primes = []
    tmp = deg
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            primes.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        primes.append(tmp)

    xp = [0, 1]  # x
    # Compute x^{p^k} iteratively for k = 1 .. deg
    powers = {0: xp}
    cur = xp
    for k in range(1, deg + 1):
        cur = poly_pow_mod(cur, p)
        powers[k] = cur
    # Check x^{p^deg} - x == 0 mod f
    diff = powers[deg][:]
    while len(diff) < 2:
        diff.append(0)
    diff[1] = (diff[1] - 1) % p
    while diff and diff[-1] == 0:
        diff.pop()
    if diff:
        return False
    for q in primes:
        k = deg // q
        dk = powers[k][:]
        while len(dk) < 2:
            dk.append(0)
        dk[1] = (dk[1] - 1) % p
        while dk and dk[-1] == 0:
            dk.pop()
        g = poly_gcd(f, dk)
        if len(g) > 1:
            return False
    return True


def find_irreducible_poly(p: int, e: int) -> List[int]:
    """Deterministically find a monic polynomial f in Z[U] of degree e irreducible mod p."""
    # Enumerate monic polynomials in lexicographic order of coefficients in {0, ..., p-1}
    total = p ** e
    for idx in range(1, total):
        coeffs = []
        tmp = idx
        for _ in range(e):
            coeffs.append(tmp % p)
            tmp //= p
        if coeffs[0] == 0:
            continue
        f = coeffs + [1]
        if is_irreducible_mod_p(f, p):
            return f
    raise RuntimeError(f"No irreducible polynomial found for p={p}, e={e}")


class UnramifiedRing:
    """
    Exact arithmetic in O / (p^P) = (Z / p^P Z)[U] / (f(U)),
    where f is monic of degree e and irreducible mod p.
    Elements are tuples of length e of integers in {0, ..., p^P - 1}.
    """

    def __init__(self, p: int, f: List[int], P: int):
        self.p = p
        self.f = f
        self.e = len(f) - 1
        self.P = P
        self.mod = p ** P
        self.zero = (0,) * self.e
        self.one = (1,) + (0,) * (self.e - 1)
        # Precompute U^k mod f for k = e .. 2*e - 2 as integer vectors mod self.mod
        self._red_table = []
        cur = [(-c) % self.mod for c in f[:self.e]]  # U^e = -sum_{j<e} f_j U^j
        self._red_table.append(cur)
        for _ in range(self.e - 2):
            nxt = [0] * self.e
            top = cur[self.e - 1]
            for j in range(1, self.e):
                nxt[j] = cur[j - 1]
            if top:
                for j in range(self.e):
                    nxt[j] = (nxt[j] + top * self._red_table[0][j]) % self.mod
            self._red_table.append(nxt)
            cur = nxt

    def scalar(self, c: int) -> Tuple[int, ...]:
        return (c % self.mod,) + (0,) * (self.e - 1)

    def add(self, a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        m = self.mod
        return tuple((x + y) % m for x, y in zip(a, b))

    def sub(self, a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        m = self.mod
        return tuple((x - y) % m for x, y in zip(a, b))

    def neg(self, a: Tuple[int, ...]) -> Tuple[int, ...]:
        m = self.mod
        return tuple((-x) % m for x in a)

    def scale(self, c: int, a: Tuple[int, ...]) -> Tuple[int, ...]:
        m = self.mod
        c %= m
        return tuple((c * x) % m for x in a)

    def mul(self, a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        e = self.e
        m = self.mod
        prod = [0] * (2 * e - 1)
        for i in range(e):
            ai = a[i]
            if ai:
                for j in range(e):
                    bj = b[j]
                    if bj:
                        prod[i + j] += ai * bj
        res = [prod[j] % m for j in range(e)]
        for k in range(e, 2 * e - 1):
            pk = prod[k] % m
            if pk:
                row = self._red_table[k - e]
                for j in range(e):
                    res[j] = (res[j] + pk * row[j]) % m
        return tuple(res)

    def pow(self, a: Tuple[int, ...], exp: int) -> Tuple[int, ...]:
        res = self.one
        base = a
        e = exp
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def _inv_mod_p(self, a: Tuple[int, ...]) -> Tuple[int, ...]:
        """Inverse of a in F_{p^e} via extended Euclidean algorithm in F_p[U]."""
        p = self.p
        r0 = [c % p for c in self.f]
        r1 = [c % p for c in a]
        while r1 and r1[-1] == 0:
            r1.pop()
        if not r1:
            raise ZeroDivisionError("Element is not a unit (zero mod p)")
        t0, t1 = [], [1]
        while len(r1) > 1:
            # Polynomial division r0 = q * r1 + rem over F_p
            rem = r0[:]
            deg_r1 = len(r1) - 1
            inv_lead = pow(r1[-1], p - 2, p)
            q_poly = [0] * max(1, len(rem) - deg_r1)
            while len(rem) - 1 >= deg_r1 and rem:
                coeff = (rem[-1] * inv_lead) % p
                shift = len(rem) - 1 - deg_r1
                q_poly[shift] = coeff
                for i in range(deg_r1 + 1):
                    rem[shift + i] = (rem[shift + i] - coeff * r1[i]) % p
                while rem and rem[-1] == 0:
                    rem.pop()
            while q_poly and q_poly[-1] == 0:
                q_poly.pop()
            qt1 = poly_mod_p_mul(q_poly, t1, p)
            mlen = max(len(t0), len(qt1))
            t2 = [((t0[i] if i < len(t0) else 0) - (qt1[i] if i < len(qt1) else 0)) % p
                  for i in range(mlen)]
            while t2 and t2[-1] == 0:
                t2.pop()
            r0, r1 = r1, rem
            t0, t1 = t1, t2
        if not r1:
            raise ZeroDivisionError("Element is not a unit (reducible factor)")
        inv_c = pow(r1[0], p - 2, p)
        res = [(c * inv_c) % p for c in t1]
        res += [0] * (self.e - len(res))
        return tuple(res[:self.e])

    def inv(self, a: Tuple[int, ...]) -> Tuple[int, ...]:
        """Invert a unit in O / (p^P) by F_{p^e} inversion + Newton/Hensel lifting."""
        x = self._inv_mod_p(a)
        cur_p = 1
        while cur_p < self.P:
            nxt_p = min(2 * cur_p, self.P)
            sub_ring = get_ring(self.p, self.f, nxt_p)
            a_sub = tuple(c % sub_ring.mod for c in a)
            x_sub = tuple(c % sub_ring.mod for c in x)
            ax = sub_ring.mul(a_sub, x_sub)
            two_minus_ax = sub_ring.sub(sub_ring.scalar(2), ax)
            x = sub_ring.mul(x_sub, two_minus_ax)
            cur_p = nxt_p
        return x

    def residue_lifts(self, count: int) -> List[Tuple[int, ...]]:
        """Return `count` elements of O with pairwise distinct reductions mod p (pairwise unit diffs)."""
        assert count <= self.p ** self.e
        lifts = []
        for idx in range(count):
            coords = []
            tmp = idx
            for _ in range(self.e):
                coords.append(tmp % self.p)
                tmp //= self.p
            lifts.append(tuple(coords))
        return lifts


class TruncatedAlgebra:
    """
    A_{P, ell} = (O / p^P)[V] / (V^ell).
    Elements are tuples of length ell of elements of UnramifiedRing(p, f, P).
    """

    def __init__(self, base: UnramifiedRing, ell: int):
        self.base = base
        self.ell = ell
        self.zero = (base.zero,) * ell
        self.one = (base.one,) + (base.zero,) * (ell - 1)

    def from_base(self, x: Tuple[int, ...]) -> Tuple[Tuple[int, ...], ...]:
        return (x,) + (self.base.zero,) * (self.ell - 1)

    def from_int_poly(self, coeffs: List[int]) -> Tuple[Tuple[int, ...], ...]:
        """Embed polynomial in (Z / p^P)[V]/(V^ell) into A_{P, ell}."""
        res = []
        for j in range(self.ell):
            c = coeffs[j] if j < len(coeffs) else 0
            res.append(self.base.scalar(c))
        return tuple(res)

    def add(self, a, b):
        return tuple(self.base.add(x, y) for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple(self.base.sub(x, y) for x, y in zip(a, b))

    def scale_base(self, s: Tuple[int, ...], a):
        return tuple(self.base.mul(s, x) for x in a)

    def mul(self, a, b):
        ell = self.ell
        if ell == 1:
            return (self.base.mul(a[0], b[0]),)
        res = [self.base.zero] * ell
        for i in range(ell):
            ai = a[i]
            if ai == self.base.zero:
                continue
            for j in range(ell - i):
                bj = b[j]
                if bj == self.base.zero:
                    continue
                res[i + j] = self.base.add(res[i + j], self.base.mul(ai, bj))
        return tuple(res)

    def lift_from(self, elem, src_base: UnramifiedRing):
        """Canonical lift: preserve integer coordinates in {0, ..., p^{P_c}-1} into higher precision."""
        assert src_base.P <= self.base.P and src_base.e == self.base.e
        return tuple(tuple(c % self.base.mod for c in v) for v in elem)


# ============================================================================
# 2. Bipartite Boolean Tensor Network (BTN) Data Structure & Brute-Force Oracle
# ============================================================================

@dataclass
class VertexTensor:
    """
    Vertex tensor with creation precision P_c and canonical evaluation function.
    eval_fn(bits_tuple) returns an element of (Z / p^{P_c} Z)[U]/(f)[V]/(V^ell)
    with coordinates canonically reduced in {0, ..., p^{P_c} - 1}.
    """
    vid: str
    side: int  # 0 = row side, 1 = col side
    ports: List[int]  # ordered list of incident edge IDs
    creation_P: int
    eval_fn: Callable[[Tuple[int, ...]], Tuple[Tuple[int, ...], ...]]


@dataclass
class BipartiteBTN:
    """Bipartite multigraph Boolean tensor network (Theorem D.1)."""
    p: int
    f: List[int]
    ell: int
    P: int  # target precision mod p^P
    edges: List[Tuple[str, str]]  # list of (row_vid, col_vid) for each edge id 0..M-1
    vertices: Dict[str, VertexTensor]  # vid -> VertexTensor


_RING_CACHE: Dict[Tuple[int, Tuple[int, ...], int], "UnramifiedRing"] = {}


def get_ring(p: int, f: List[int], P: int) -> "UnramifiedRing":
    key = (p, tuple(f), P)
    r = _RING_CACHE.get(key)
    if r is None:
        r = UnramifiedRing(p, f, P)
        _RING_CACHE[key] = r
    return r


def brute_force_contract(btn: BipartiteBTN) -> Tuple[Tuple[int, ...], ...]:
    """Exact O(2^M) brute-force contraction in A_{P, ell} (evaluates side-0 old vertices first for fast zero-pruning)."""
    base = get_ring(btn.p, btn.f, btn.P)
    alg = TruncatedAlgebra(base, btn.ell)
    M = len(btn.edges)
    # Order vertices: low-degree / side-0 (original predicates) first so invalid assignments short-circuit immediately
    verts = sorted(btn.vertices.values(), key=lambda v: (v.side, len(v.ports)))
    total = alg.zero
    mod = base.mod
    for mask in range(1 << M):
        prod = alg.one
        for v in verts:
            bits = tuple((mask >> eid) & 1 for eid in v.ports)
            val = v.eval_fn(bits)
            # Fast zero check before lifting/multiplying
            if all(all(c == 0 for c in coord) for coord in val):
                prod = alg.zero
                break
            lifted = tuple(tuple(c % mod for c in coord) for coord in val)
            prod = alg.mul(prod, lifted)
            if prod == alg.zero:
                break
        if prod != alg.zero:
            total = alg.add(total, prod)
    return total


# ============================================================================
# 3. Exact Cauchy Kernel W_{xy}(t + alpha * zeta) & Mode Expansion (Lemma D.4 & D.12)
# ============================================================================

def grid_S(p: int, grid_size: int) -> List[int]:
    """
    Complete residue system S mod grid_size containing {-(L-1), ..., L-1}.
    For p = 2, grid_size = 2L: S = {-L, ..., L-1}.
    For odd p, grid_size = p^m: S = {-(grid_size-1)//2, ..., (grid_size-1)//2}.
    """
    if p == 2:
        half = grid_size // 2
        return list(range(-half, half))
    half = (grid_size - 1) // 2
    return list(range(-half, half + 1))


def precompute_C_prime_0(S: List[int], p: int) -> Tuple[int, int]:
    r"""Return (v_p(C'(0)), odd_part(C'(0))) where C'(0) = prod_{q in S \ {0}} (-q)."""
    v_tot = 0
    unit_prod = 1
    for q in S:
        if q == 0:
            continue
        vq = v_p(-q, p)
        v_tot += vq
        unit_prod *= (-q) // (p ** vq)
    return v_tot, unit_prod


def eval_W_entry(
    p: int,
    S: List[int],
    alpha: int,
    t: int,
    zeta: Tuple[int, ...],
    diff_yx: int,
    ring: UnramifiedRing,
    cp0_info: Tuple[int, int],
) -> Tuple[int, ...]:
    """
    Lemma D.4 exact evaluation of W_{xy}(t + alpha * zeta) in O / (p^P),
    where diff_yx = y - x in S.
    Cancels all explicit powers of p against C'(0) and uses only unit inversion.
    """
    v_cp0, unit_cp0 = cp0_info
    v_alpha = v_p(alpha, p)
    # Product over q in S \ {t, diff_yx} of (t - q + alpha * zeta) / p^{v_p(t - q)}
    prod_val = ring.one
    v_num = 0
    if diff_yx != t:
        # Factor alpha * zeta stays in numerator; factor (t - diff_yx + alpha*zeta) is omitted
        v_omit = v_p(t - diff_yx, p)
        rem_pow = v_alpha - v_omit
        assert rem_pow >= 1
        prod_val = ring.scale(p ** rem_pow, zeta)
        v_num += 0  # explicit power already scaled in
        # Notice sum_{q != t, diff_yx} v_p(t - q) = v_cp0 - v_omit, so subtracting v_omit from v_alpha balances v_cp0!
    else:
        # Factor alpha * zeta is omitted; all q != t stay in numerator
        # sum_{q != t} v_p(t - q) = v_cp0 cancels v_cp0 completely!
        pass

    for q in S:
        if q == t or q == diff_yx:
            continue
        d = t - q
        vd = v_p(d, p)
        u_d = d // (p ** vd)
        # (d + alpha * zeta) / p^vd = u_d + p^{v_alpha - vd} * zeta
        fac = ring.add(ring.scalar(u_d), ring.scale(p ** (v_alpha - vd), zeta))
        prod_val = ring.mul(prod_val, fac)

    inv_unit_cp0 = pow(unit_cp0 % ring.mod, -1, ring.mod)
    return ring.scale(inv_unit_cp0, prod_val)


def eval_C_over_cp0(
    p: int,
    S: List[int],
    alpha: int,
    t: int,
    zeta: Tuple[int, ...],
    ring: UnramifiedRing,
    cp0_info: Tuple[int, int],
) -> Tuple[int, ...]:
    """
    Evaluate (C(t + alpha * zeta) / C'(0)) / alpha in O / (p^P),
    so that C(t + alpha * zeta) / C'(0) = alpha * result.
    """
    v_cp0, unit_cp0 = cp0_info
    v_alpha = v_p(alpha, p)
    prod_val = zeta
    for q in S:
        if q == t:
            continue
        d = t - q
        vd = v_p(d, p)
        u_d = d // (p ** vd)
        fac = ring.add(ring.scalar(u_d), ring.scale(p ** (v_alpha - vd), zeta))
        prod_val = ring.mul(prod_val, fac)
    inv_unit_cp0 = pow(unit_cp0 % ring.mod, -1, ring.mod)
    return ring.scale(inv_unit_cp0, prod_val)


def eval_mode_coeff(
    p: int,
    S: List[int],
    alpha: int,
    t: int,
    zeta: Tuple[int, ...],
    x: int,
    y0: int,
    i_level: int,
    b: int,
    ring: UnramifiedRing,
    cp0_info: Tuple[int, int],
    c_div_alpha_cache: Tuple[int, ...],
) -> Tuple[int, ...]:
    """
    Eq. (D.12) exact coefficient of j^b in W_{x, y0 + p^{i+1} j}(t + alpha * zeta) mod p^P:
      (C(T) / (C'(0) * (T - y0 + x))) * (p^{i+1} / (T - y0 + x))^b.
    Assumes v_p(t - y0 + x) <= i_level.
    """
    v_alpha = v_p(alpha, p)
    d = t - y0 + x
    vd = v_p(d, p)
    assert vd <= i_level, f"Expected v_p(t-y0+x) <= {i_level}, got {vd}"
    u_d = d // (p ** vd)
    # T - y0 + x = p^vd * (u_d + p^{v_alpha - vd} * zeta) = p^vd * U_denom
    U_denom = ring.add(ring.scalar(u_d), ring.scale(p ** (v_alpha - vd), zeta))
    inv_U = ring.inv(U_denom)
    # First factor: (alpha * c_div_alpha_cache) / (p^vd * U_denom) = p^{v_alpha - vd} * c_div_alpha_cache * inv_U
    # Ratio: p^{i+1} / (p^vd * U_denom) = p^{i + 1 - vd} * inv_U
    total_pow = (v_alpha - vd) + b * (i_level + 1 - vd)
    if total_pow >= ring.P:
        return ring.zero
    coeff = ring.mul(c_div_alpha_cache, ring.pow(inv_U, b + 1))
    return ring.scale(p ** total_pow, coeff)


# ============================================================================
# 4. Lagrange Interpolation and Tapered Hermite Recovery (Lemma D.5)
# ============================================================================

def lagrange_interpolate_poly(
    pts: List[Tuple[int, ...]],
    vals: List[Tuple[Tuple[int, ...], ...]],
    alg: TruncatedAlgebra,
    trunc_deg: Optional[int] = None,
) -> List[Tuple[Tuple[int, ...], ...]]:
    """
    Exact Lagrange interpolation over A_{P, ell} at points with pairwise unit differences.
    Returns polynomial coefficients [c_0, c_1, ..., c_{d-1}] up to trunc_deg (or len(pts)).
    """
    ring = alg.base
    n = len(pts)
    K = n if trunc_deg is None else min(n, trunc_deg)
    # Compute full product M(z) = prod_{j=0}^{n-1} (z - pts[j])
    M = [ring.one]
    for zj in pts:
        neg_zj = ring.neg(zj)
        nxt = [ring.zero] * (len(M) + 1)
        for idx, c in enumerate(M):
            nxt[idx] = ring.add(nxt[idx], ring.mul(c, neg_zj))
            nxt[idx + 1] = ring.add(nxt[idx + 1], c)
        M = nxt
    res = [alg.zero] * K
    for k in range(n):
        zk = pts[k]
        # Synthetic division of M(z) by (z - zk) from top degree down
        qk = [ring.zero] * n
        rem = M[n]
        for deg in range(n - 1, -1, -1):
            qk[deg] = rem
            rem = ring.add(M[deg], ring.mul(rem, zk))
        # Denominator prod_{j != k} (zk - zj) is a unit in O / (p^P)
        denom = ring.one
        for j in range(n):
            if j != k:
                denom = ring.mul(denom, ring.sub(zk, pts[j]))
        inv_denom = ring.inv(denom)
        scaled_val = alg.scale_base(inv_denom, vals[k])
        for deg in range(K):
            res[deg] = alg.add(res[deg], alg.scale_base(qk[deg], scaled_val))
    return res


def exact_Et_valuation(S: List[int], q_map: Dict[int, int], t: int, p: int) -> int:
    """Exact p-adic valuation of E_t(0) = prod_{q != 0, t} (-q / (t - q))^{q_q}."""
    val = 0
    for q in S:
        if q == 0 or q == t:
            continue
        qq = q_map.get(q, 0)
        if qq > 0:
            val += qq * (v_p(q, p) - v_p(t - q, p))
    return val


def hermite_recover_F0(
    p: int,
    f: List[int],
    ell: int,
    target_P: int,
    S: List[int],
    alpha: int,
    q_map: Dict[int, int],
    node_polys: Dict[int, Tuple[int, List[Tuple[Tuple[int, ...], ...]]]],
) -> Tuple[Tuple[int, ...], ...]:
    """
    Lemma D.5 exact Hermite recovery of F(0) mod p^{target_P} from
    F(t + alpha * z) mod (p^{p_t}, z^{q_t}) for all active t with q_t > 0.
    Uses exact p-adic shift K_shift so all arithmetic stays in O / (p^{target_P + K_shift})
    with exact final division by p^{K_shift}.
    """
    v_alpha = v_p(alpha, p)
    active_nodes = [t for t in S if q_map.get(t, 0) > 0]
    # Compute exact max negative valuation shift needed across all active nodes
    K_shift = 0
    node_et_val = {}
    for t in active_nodes:
        vt = exact_Et_valuation(S, q_map, t, p)
        node_et_val[t] = vt
        qt = q_map[t]
        min_eval_v = (qt - 1) * (v_p(t, p) - v_alpha)
        loss = max(0, -(vt + min_eval_v))
        if loss > K_shift:
            K_shift = loss

    work_P = target_P + K_shift
    work_ring = get_ring(p, f, work_P)
    work_alg = TruncatedAlgebra(work_ring, ell)
    acc = work_alg.zero

    for t in active_nodes:
        qt = q_map[t]
        pt, F_coeffs = node_polys[t]
        assert pt >= target_P + max(0, -(node_et_val[t] + (qt - 1) * (v_p(t, p) - v_alpha)))
        # Build E_t(t + alpha * z) mod (p^{work_P}, z^{qt})
        # Each factor (1 + (alpha / (t - q)) z)^{q_q}: alpha / (t - q) = p^{v_alpha - vd} * inv(u_d) in Z_(p)
        Et_z = [work_ring.zero] * qt
        Et_z[0] = work_ring.one
        for q in S:
            if q == 0 or q == t:
                continue
            qq = q_map.get(q, 0)
            if qq == 0:
                continue
            d = t - q
            vd = v_p(d, p)
            u_d = d // (p ** vd)
            inv_ud = pow(u_d % work_ring.mod, -1, work_ring.mod)
            c_lin = ((p ** (v_alpha - vd)) * inv_ud) % work_ring.mod
            # Multiply Et_z by (1 + c_lin * z)^{qq} mod z^{qt}
            # Use binomial expansion up to min(qq, qt - 1)
            fac = [0] * qt
            binom = 1
            cpow = 1
            for k in range(min(qq, qt - 1) + 1):
                fac[k] = (binom * cpow) % work_ring.mod
                binom = (binom * (qq - k)) // (k + 1)
                cpow = (cpow * c_lin) % work_ring.mod
            nxt = [work_ring.zero] * qt
            for a_i in range(qt):
                if Et_z[a_i] == work_ring.zero:
                    continue
                for b_i in range(qt - a_i):
                    if fac[b_i]:
                        nxt[a_i + b_i] = work_ring.add(
                            nxt[a_i + b_i], work_ring.scale(fac[b_i], Et_z[a_i])
                        )
            Et_z = nxt

        # Invert Et_z mod z^{qt} (constant term is 1!)
        inv_Et_z = [work_ring.zero] * qt
        inv_Et_z[0] = work_ring.one
        for k in range(1, qt):
            s = work_ring.zero
            for j in range(1, k + 1):
                if Et_z[j] != work_ring.zero and inv_Et_z[k - j] != work_ring.zero:
                    s = work_ring.add(s, work_ring.mul(Et_z[j], inv_Et_z[k - j]))
            inv_Et_z[k] = work_ring.neg(s)

        # Multiply F_coeffs (canonically lifted to work_alg) by inv_Et_z mod z^{qt}
        Q_t = [work_alg.zero] * qt
        for a_i in range(qt):
            fa = tuple(tuple(c % work_ring.mod for c in coord) for coord in F_coeffs[a_i])
            for b_i in range(qt - a_i):
                if inv_Et_z[b_i] != work_ring.zero:
                    Q_t[a_i + b_i] = work_alg.add(
                        Q_t[a_i + b_i], work_alg.scale_base(inv_Et_z[b_i], fa)
                    )

        # Compute unit part of E_t(0) = prod_{q != 0, t} (-q / (t - q))^{q_q}
        unit_num = 1
        unit_den = 1
        for q in S:
            if q == 0 or q == t:
                continue
            qq = q_map.get(q, 0)
            if qq == 0:
                continue
            vn = v_p(-q, p)
            un = (-q) // (p ** vn)
            vd = v_p(t - q, p)
            ud = (t - q) // (p ** vd)
            unit_num = (unit_num * pow(un % work_ring.mod, qq, work_ring.mod)) % work_ring.mod
            unit_den = (unit_den * pow(ud % work_ring.mod, qq, work_ring.mod)) % work_ring.mod
        et_unit = (unit_num * pow(unit_den, -1, work_ring.mod)) % work_ring.mod
        et_val = node_et_val[t]

        # Accumulate p^{K_shift} * E_t(0) * sum_{k=0}^{qt-1} Q_t[k] * (-t / alpha)^k
        vt_val = v_p(-t, p)
        ut = (-t) // (p ** vt_val)
        ut_pow = 1
        for k in range(qt):
            tot_exp = K_shift + et_val + k * (vt_val - v_alpha)
            assert tot_exp >= 0
            if tot_exp < work_P:
                mult = (et_unit * ut_pow * (p ** tot_exp)) % work_ring.mod
                acc = work_alg.add(acc, work_alg.scale_base(work_ring.scalar(mult), Q_t[k]))
            ut_pow = (ut_pow * (ut % work_ring.mod)) % work_ring.mod

    # Exact division by p^{K_shift} (all fractional powers of p MUST cancel!)
    div_factor = p ** K_shift
    target_mod = p ** target_P
    out = []
    for v_idx in range(ell):
        coords = []
        for u_idx in range(len(f) - 1):
            val = acc[v_idx][u_idx]
            assert val % div_factor == 0, f"Hermite integrality failure: {val} not div by {div_factor}"
            coords.append((val // div_factor) % target_mod)
        out.append(tuple(coords))
    return tuple(out)


# ============================================================================
# 5. Bipartite-Asymmetric Linear Packet Space (for p = 5, k = p/2 and k = 3)
#    AND Standard 2-Orientation Packet Space (for p = 2 and tight a = 1 p = 5)
# ============================================================================

def build_asym_p_packet_scheme(p: int, q: int, m: int, t_dim: int, seed: int = 42):
    """
    Constructs bipartite-asymmetric linear colorings G^R_u, G^C_u : F_q^{t_dim} -> F_q^m
    for u = 1..p-1, and an explicit (2*t_dim)-dim packet subspace W such that:
      - Every packet P in W has p slots d = 0..p-1 with row/col labels (R(d), C(d))
      - For every u in 1..p-1 and d in 0..p-1: G^R_u(R(d)) == G^C_u(C((d + u) % p))
      - For every slot d in 0..p-1, the map W -> (R(d), C(d)) in F_q^{2*t_dim} is a BIJECTION!
    Returns (GRs, GCs, slot_to_packet_inv) where given (d, r_lbl, c_lbl) we can
    uniquely determine the packet key in F_q^{2*t_dim} and all its p slots.
    """
    rng = random.Random(seed)
    nvars = 2 * p * t_dim

    def rref_mod(A, ncols):
        A = [r[:] for r in A]
        rk = 0
        pivs = []
        for col in range(ncols):
            piv = None
            for r in range(rk, len(A)):
                if A[r][col] % q != 0:
                    piv = r
                    break
            if piv is None:
                continue
            A[rk], A[piv] = A[piv], A[rk]
            inv = pow(A[rk][col], q - 2, q)
            A[rk] = [(x * inv) % q for x in A[rk]]
            row_len = len(A[0])
            for r in range(len(A)):
                if r != rk and A[r][col] != 0:
                    fac = A[r][col]
                    A[r] = [(A[r][c] - fac * A[rk][c]) % q for c in range(row_len)]
            pivs.append(col)
            rk += 1
        return A, rk, pivs

    def invert_mat_mod(A):
        n = len(A)
        aug = [A[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
        aug, rk, _ = rref_mod(aug, n)
        assert rk == n
        inv_A = [row[n:] for row in aug]
        # Verify A * inv_A == I mod q
        for i in range(n):
            for j in range(n):
                s = sum(A[i][k] * inv_A[k][j] for k in range(n)) % q
                assert s == (1 if i == j else 0)
        return inv_A

    for _ in range(500):
        GRs = [[[rng.randrange(q) for _ in range(t_dim)] for _ in range(m)] for _ in range(1, p)]
        GCs = [[[rng.randrange(q) for _ in range(t_dim)] for _ in range(m)] for _ in range(1, p)]
        if any(rref_mod(G, t_dim)[1] < m for G in GRs + GCs):
            continue
        rows = []
        for d in range(p):
            for idx_u, u in enumerate(range(1, p)):
                GR, GC = GRs[idx_u], GCs[idx_u]
                du = (d + u) % p
                for ri in range(m):
                    row = [0] * nvars
                    for j in range(t_dim):
                        if GR[ri][j]:
                            row[d * t_dim + j] = (row[d * t_dim + j] + GR[ri][j]) % q
                        if GC[ri][j]:
                            row[p * t_dim + du * t_dim + j] = (row[p * t_dim + du * t_dim + j] - GC[ri][j]) % q
                    rows.append(row)
        M, rk, pivs = rref_mod(rows, nvars)
        free = [c for c in range(nvars) if c not in pivs]
        if len(free) < 2 * t_dim:
            continue
        basis = []
        for fcol in free:
            vec = [0] * nvars
            vec[fcol] = 1
            for r, pcol in enumerate(pivs):
                vec[pcol] = (-M[r][fcol]) % q
            basis.append(vec)
        # If len(basis) == 2*t_dim, use it directly; else sample a 2*t_dim subspace
        candidates = [basis] if len(basis) == 2 * t_dim else []
        if not candidates:
            for _sub in range(30):
                sub = []
                for _i in range(2 * t_dim):
                    cs = [rng.randrange(q) for _ in range(len(basis))]
                    v = [0] * nvars
                    for c, b in zip(cs, basis):
                        if c:
                            for idx in range(nvars):
                                v[idx] = (v[idx] + c * b[idx]) % q
                    sub.append(v)
                candidates.append(sub)
        for sub in candidates:
            ok = True
            slot_mats = []
            for d in range(p):
                # Transpose: columns are basis vectors in sub, rows are slot d coordinates
                proj = [[sub[col][d * t_dim + j] for col in range(2 * t_dim)] for j in range(t_dim)] + [
                    [sub[col][p * t_dim + d * t_dim + j] for col in range(2 * t_dim)] for j in range(t_dim)
                ]
                if rref_mod(proj, 2 * t_dim)[1] < 2 * t_dim:
                    ok = False
                    break
                slot_mats.append(proj)
            if ok:
                inv_mats = [invert_mat_mod(mat) for mat in slot_mats]
                return {
                    "p": p,
                    "q": q,
                    "m": m,
                    "t_dim": t_dim,
                    "r": q ** m,
                    "GRs": GRs,
                    "GCs": GCs,
                    "sub": sub,
                    "slot_mats": slot_mats,
                    "inv_mats": inv_mats,
                }
    raise RuntimeError("Failed to find asymmetric bijective packet scheme")


def mat_vec_mod(mat, vec, q):
    return tuple(sum(a * b for a, b in zip(row, vec)) % q for row in mat)


def eval_color_asym(scheme, side: int, u_res: int, v_lbl: Tuple[int, ...]) -> int:
    """Compute group index in {0, ..., r-1} for vertex label v_lbl at nonzero residue u_res in 1..p-1."""
    G = scheme["GRs"][u_res - 1] if side == 0 else scheme["GCs"][u_res - 1]
    q = scheme["q"]
    vec = mat_vec_mod(G, v_lbl, q)
    g = 0
    for c in vec:
        g = g * q + c
    return g


# ============================================================================
# 6. Exact Recursive Theorem D.1 Contraction Engine (p = 2 and p = 5)
# ============================================================================

@dataclass
class Packet:
    """One packet of L slots in a single active call."""
    pid: int
    L: int
    # Map slot x -> edge_id for real edges (unused slots absent)
    real_edges: Dict[int, int]
    # For each (i_level, u_res), map slot x -> (row_group, col_group)
    # Note: row_group depends on x_i, col_group depends on y_i!
    slot_groups: Dict[Tuple[int, int], Dict[int, Tuple[int, int]]]


def pack_edges_p2(btn: BipartiteBTN, a: int, r: int, seed: int = 12345) -> Tuple[List[Packet], Dict[int, Dict[str, int]]]:
    """
    Lemma D.3 deterministic/seeded packing for p = 2 (L = 2^a).
    Labels each vertex with a sequence in [r]^a and embeds edges into packets of L = 2^a slots
    such that in each packet and each coordinate i, bit i of the slot specifies orientation
    for unequal symbols, guaranteeing W(t) is strictly local for every t with v_2(t) = i!
    """
    L = 1 << a
    rng = random.Random(seed)
    # Choose balanced vertex labels in [r]^a (greedy degree-balanced per coordinate, matching Lemma D.3!)
    v_labels_lists: Dict[str, List[int]] = {vid: [] for vid in btn.vertices}
    vids_s0 = sorted([v.vid for v in btn.vertices.values() if v.side == 0], key=lambda x: -len(btn.vertices[x].ports))
    vids_s1 = sorted([v.vid for v in btn.vertices.values() if v.side == 1], key=lambda x: -len(btn.vertices[x].ports))
    for coord in range(a):
        # Greedy LPT load balancing of port counts on each side independently
        for side_vids in (vids_s0, vids_s1):
            loads = [0] * r
            # Rotate tie-breaking by coord + seed so different coords give different partitions
            order = [(g + coord + seed) % r for g in range(r)]
            for vid in side_vids:
                best_g = min(order, key=lambda g: loads[g])
                v_labels_lists[vid].append(best_g)
                loads[best_g] += len(btn.vertices[vid].ports)
    v_labels: Dict[str, Tuple[int, ...]] = {vid: tuple(lst) for vid, lst in v_labels_lists.items()}
    vids = sorted(btn.vertices.keys())

    # Group edges by unordered-pair key across all a coordinates
    # Key: tuple of (min(s, t), max(s, t)) for i = 0..a-1
    buckets = defaultdict(lambda: defaultdict(list))
    for eid, (rv, cv) in enumerate(btn.edges):
        rl = v_labels[rv]
        cl = v_labels[cv]
        ukey = tuple((min(rl[i], cl[i]), max(rl[i], cl[i])) for i in range(a))
        # Orientation bit i: 0 if (rl[i], cl[i]) == (lo, hi), 1 if (hi, lo) (only meaningful when lo < hi)
        orient_bits = tuple(0 if rl[i] <= cl[i] else 1 for i in range(a))
        buckets[ukey][orient_bits].append(eid)

    packets: List[Packet] = []
    pid = 0
    for ukey, orient_map in sorted(buckets.items()):
        # Equal coordinates have 1 orientation (0); unequal coordinates have 2 orientations (0, 1)
        eq_coords = [i for i in range(a) if ukey[i][0] == ukey[i][1]]
        neq_coords = [i for i in range(a) if ukey[i][0] != ukey[i][1]]
        copies_per_pkt = 1 << len(eq_coords)
        # How many packets needed for this ukey?
        max_load = max(len(eids) for eids in orient_map.values())
        num_pkts = (max_load + copies_per_pkt - 1) // copies_per_pkt
        for p_idx in range(num_pkts):
            real_edges: Dict[int, int] = {}
            for orient_bits, eids in orient_map.items():
                chunk = eids[p_idx * copies_per_pkt : (p_idx + 1) * copies_per_pkt]
                for copy_idx, eid in enumerate(chunk):
                    # Construct slot number 0 .. L-1:
                    # bit i = orient_bits[i] if i in neq_coords, else bit from copy_idx
                    slot = 0
                    c_bit = 0
                    for i in range(a):
                        if i in neq_coords:
                            bit = orient_bits[i]
                        else:
                            bit = (copy_idx >> c_bit) & 1
                            c_bit += 1
                        slot |= (bit << i)
                    assert slot not in real_edges
                    real_edges[slot] = eid
            if not real_edges:
                continue
            slot_groups = {}
            for i in range(a):
                lo, hi = ukey[i]
                sg = {}
                for slot in range(L):
                    bit = (slot >> i) & 1
                    if lo == hi:
                        sg[slot] = (lo, lo)
                    else:
                        sg[slot] = (lo, hi) if bit == 0 else (hi, lo)
                slot_groups[(i, 1)] = sg
            packets.append(Packet(pid=pid, L=L, real_edges=real_edges, slot_groups=slot_groups))
            pid += 1

    # Vertex group lookup per coordinate i (u_res = 1)
    v_groups: Dict[Tuple[int, int], Dict[str, int]] = {}
    for i in range(a):
        v_groups[(i, 1)] = {vid: v_labels[vid][i] for vid in vids}
    return packets, v_groups


def pack_edges_p5_tight_a1(btn: BipartiteBTN, r: int = 2, seed: int = 12345):
    """
    Tight p = 5, a = 1 packing: |S| = 5 (S = {-2, -1, 0, 1, 2}), L = 2 slots {0, 1}!
    For t in {-2, 2}: y - x = t has NO solutions in {0, 1}, so W(t) = 0 (trivially local!).
    For t in {-1, 1}: y - x = +-1 implies y != x, so 2-orientation packet makes W(t) local!
    """
    packets, v_groups_p2 = pack_edges_p2(btn, a=1, r=r, seed=seed)
    # Re-index slot_groups and v_groups for all 4 nonzero residues u in {1, 2, 3, 4} mod 5
    v_groups = {}
    for u_res in (1, 2, 3, 4):
        v_groups[(0, u_res)] = v_groups_p2[(0, 1)]
    for pkt in packets:
        base_sg = pkt.slot_groups[(0, 1)]
        pkt.slot_groups = {(0, u_res): base_sg for u_res in (1, 2, 3, 4)}
    return packets, v_groups


def pack_edges_p5_asym(btn: BipartiteBTN, a_full: int, top_digits: int, scheme: dict, seed: int = 12345):
    """
    Full bipartite-asymmetric linear packet packing for p = 5!
    Slots x in {0, ..., L - 1} where L = top_digits * 5^{a_full} (e.g., a_full = 1, top_digits = 2 -> L = 10, |S| = 25;
    or a_full = 1, top_digits = 1 -> L = 5, |S| = 25).
    Coordinate i in 0 .. a_full - 1 uses the exact all-slot bijective asymmetric scheme over F_q^{t_dim}
    (supporting ALL 4 nonzero residues u in {1, 2, 3, 4} simultaneously!).
    Top coordinate (if top_digits == 2) uses 2-orientation packing for level i = a_full (where only +-1 mod 5
    can arise as y_{a_full} - x_{a_full} in {-1, 0, 1}!).
    """
    p = scheme["p"]
    q = scheme["q"]
    t_dim = scheme["t_dim"]
    r = scheme["r"]
    L = top_digits * (p ** a_full)
    rng = random.Random(seed)

    vids = sorted(btn.vertices.keys())
    # Assign each vertex a label: for each coord i < a_full, a vector in F_q^{t_dim};
    # plus if top_digits == 2, a symbol in [r] for top coordinate i = a_full
    v_labels_asym = {
        vid: tuple(tuple(rng.randrange(q) for _ in range(t_dim)) for _ in range(a_full))
        for vid in vids
    }
    v_labels_top = {vid: rng.randrange(r) for vid in vids}

    # Place each edge e = (rv, cv) into its unique packet orbit:
    # For each coord i < a_full, choose slot digit d_i in {0..4} (say d_i = eid % 5, or balanced),
    # and use inv_mats[d_i] to map (R(d_i), C(d_i)) -> unique packet vector w_i in F_q^{2*t_dim}!
    # Wait: even simpler! To pack multiple edges into the SAME packet whenever they share packet key w,
    # for each edge we can scan d in {0..p^{a_full}-1} or assign a random/hashed slot d and bucket by packet key!
    # In exact Lemma D.3, every (pair_label, slot d) maps bijectively to a unique packet key (w, slot d).
    # For small toy graphs, we assign slot d_i = 0..4 cyclically per pair-label (or group into nonempty packets).
    buckets = defaultdict(list)  # (w_tuple, top_ukey) -> list of (slot, eid)
    pair_slot_counter = defaultdict(int)

    for eid, (rv, cv) in enumerate(btn.edges):
        r_asym = v_labels_asym[rv]
        c_asym = v_labels_asym[cv]
        r_top = v_labels_top[rv]
        c_top = v_labels_top[cv]
        top_ukey = (min(r_top, c_top), max(r_top, c_top))
        top_bit = 0 if r_top <= c_top else 1

        pair_key = (r_asym, c_asym, r_top, c_top)
        # Pick slot digits d_0..d_{a_full-1} for this edge
        # Try to reuse an existing packet key if possible, else pick next slot index
        chosen = None
        for cand_d in range(p ** a_full):
            ws = []
            tmp = cand_d
            for i in range(a_full):
                di = tmp % p
                tmp //= p
                rc_vec = r_asym[i] + c_asym[i]
                w_i = mat_vec_mod(scheme["inv_mats"][di], rc_vec, q)
                ws.append(w_i)
            pkt_key = (tuple(ws), top_ukey)
            slot_full = cand_d + (top_bit * (p ** a_full) if top_digits == 2 else 0)
            if pkt_key in buckets and all(s != slot_full for s, _ in buckets[pkt_key]):
                chosen = (pkt_key, slot_full)
                break
        if chosen is None:
            cand_d = pair_slot_counter[pair_key] % (p ** a_full)
            pair_slot_counter[pair_key] += 1
            ws = []
            tmp = cand_d
            for i in range(a_full):
                di = tmp % p
                tmp //= p
                rc_vec = r_asym[i] + c_asym[i]
                w_i = mat_vec_mod(scheme["inv_mats"][di], rc_vec, q)
                ws.append(w_i)
            pkt_key = (tuple(ws), top_ukey)
            slot_full = cand_d + (top_bit * (p ** a_full) if top_digits == 2 else 0)
            # If slot collides in same packet, create a new copy index
            copy_idx = 0
            while any(s == slot_full for s, _ in buckets[(pkt_key, copy_idx)]):
                copy_idx += 1
            buckets[(pkt_key, copy_idx)].append((slot_full, eid))
        else:
            # Put into copy 0 or find copy without collision
            pkt_key, slot_full = chosen
            copy_idx = 0
            while any(s == slot_full for s, _ in buckets[(pkt_key, copy_idx)]):
                copy_idx += 1
            buckets[(pkt_key, copy_idx)].append((slot_full, eid))

    packets: List[Packet] = []
    pid = 0
    for key, entries in sorted(buckets.items()):
        if not entries:
            continue
        if isinstance(key[0], tuple) and len(key) == 2 and isinstance(key[1], int):
            (ws, top_ukey), _copy = key
        else:
            ws, top_ukey = key
        real_edges = {s: eid for s, eid in entries}
        slot_groups = {}
        # Compute exact (row_group, col_group) for every slot 0..L-1 and every (i, u_res)
        for i in range(a_full):
            w_i = ws[i]
            # Reconstruct (R(d_i), C(d_i)) for each d_i in 0..4 from w_i
            d_rc = {}
            for di in range(p):
                rc = mat_vec_mod(scheme["slot_mats"][di], w_i, q)
                d_rc[di] = (rc[:t_dim], rc[t_dim:])
            for u_res in range(1, p):
                sg = {}
                for slot in range(L):
                    di = (slot // (p ** i)) % p
                    r_vec, c_vec = d_rc[di]
                    rg = eval_color_asym(scheme, 0, u_res, r_vec)
                    cg = eval_color_asym(scheme, 1, u_res, c_vec)
                    sg[slot] = (rg, cg)
                slot_groups[(i, u_res)] = sg
        if top_digits == 2:
            lo, hi = top_ukey
            for u_res in range(1, p):
                sg = {}
                for slot in range(L):
                    tbit = slot // (p ** a_full)
                    if lo == hi:
                        sg[slot] = (lo, lo)
                    else:
                        sg[slot] = (lo, hi) if tbit == 0 else (hi, lo)
                slot_groups[(a_full, u_res)] = sg
        packets.append(Packet(pid=pid, L=L, real_edges=real_edges, slot_groups=slot_groups))
        pid += 1

    # Build vertex group lookup v_groups[(i, u_res)][vid]
    v_groups = {}
    for i in range(a_full):
        for u_res in range(1, p):
            vg = {}
            for vid in vids:
                side = btn.vertices[vid].side
                vg[vid] = eval_color_asym(scheme, side, u_res, v_labels_asym[vid][i])
            v_groups[(i, u_res)] = vg
    if top_digits == 2:
        for u_res in range(1, p):
            v_groups[(a_full, u_res)] = {vid: v_labels_top[vid] for vid in vids}

    # Verify packet consistency: every real edge's slot groups match its endpoints' vertex groups!
    for pkt in packets:
        for slot, eid in pkt.real_edges.items():
            rv, cv = btn.edges[eid]
            for key_iu, sg in pkt.slot_groups.items():
                assert sg[slot] == (v_groups[key_iu][rv], v_groups[key_iu][cv]), (
                    f"Mismatch at packet {pkt.pid}, slot {slot}, {key_iu}: {sg[slot]} vs {(v_groups[key_iu][rv], v_groups[key_iu][cv])}"
                )

    return packets, v_groups


def expand_packet_row_coeff(
    row_factors: List[Tuple[Tuple[int, ...], Dict[int, Tuple[int, ...]]]],
    target_exps: Dict[int, int],
    ring: UnramifiedRing,
) -> Tuple[int, ...]:
    """
    Exact coefficient extraction in D.4.6:
    Given a list of affine row factors (const_term, {mode_id: coeff}) for group g in packet P,
    extract the coefficient of prod_{m} Z_m^{target_exps[m]} in prod_x (const_x + sum_m coeff_{x, m} Z_m).
    Uses exact DP over the small tuple of remaining target exponents (polynomially faster than naive loop
    while computing the exact same algebraic coefficient!).
    """
    active_modes = sorted(m for m, exp in target_exps.items() if exp > 0)
    if not row_factors:
        return ring.one if not active_modes else ring.zero
    if not active_modes:
        prod = ring.one
        for const_x, _ in row_factors:
            prod = ring.mul(prod, const_x)
        return prod

    # Check degree feasibility: total target exponent cannot exceed number of row factors
    total_target = sum(target_exps[m] for m in active_modes)
    if total_target > len(row_factors):
        return ring.zero

    init_state = tuple(0 for _ in active_modes)
    goal_state = tuple(target_exps[m] for m in active_modes)
    dp: Dict[Tuple[int, ...], Tuple[int, ...]] = {init_state: ring.one}

    for r_idx, (const_x, m_coeffs) in enumerate(row_factors):
        rem_rows = len(row_factors) - 1 - r_idx
        nxt: Dict[Tuple[int, ...], Tuple[int, ...]] = {}
        for state, val in dp.items():
            # Prune if remaining rows cannot reach goal_state
            deficit = sum(g - s for g, s in zip(goal_state, state))
            if deficit > rem_rows + 1:
                continue
            # Option 0: pick constant term
            if deficit <= rem_rows and const_x != ring.zero:
                prod_v = ring.mul(val, const_x)
                if state in nxt:
                    nxt[state] = ring.add(nxt[state], prod_v)
                else:
                    nxt[state] = prod_v
            # Option m: pick mode m if state[m] < goal_state[m]
            for m_pos, m_id in enumerate(active_modes):
                if state[m_pos] < goal_state[m_pos]:
                    c_m = m_coeffs.get(m_id)
                    if c_m is not None and c_m != ring.zero:
                        new_state = state[:m_pos] + (state[m_pos] + 1,) + state[m_pos + 1 :]
                        prod_v = ring.mul(val, c_m)
                        if new_state in nxt:
                            nxt[new_state] = ring.add(nxt[new_state], prod_v)
                        else:
                            nxt[new_state] = prod_v
        dp = nxt
        if not dp:
            return ring.zero
    return dp.get(goal_state, ring.zero)


def contract_thm_d1(
    btn: BipartiteBTN,
    depth: int = 0,
    max_depth: int = 1,
    leaf_edge_threshold: int = 0,
    p_mode: str = "p2_a1",
    r_groups: int = 2,
    asym_scheme: Optional[dict] = None,
    verify_identities: bool = False,
    stats: Optional[dict] = None,
) -> Tuple[Tuple[int, ...], ...]:
    """
    Complete Theorem D.1 recursive contraction algorithm (Appendix D.4):
      - Base case (depth >= max_depth or M <= leaf_edge_threshold): direct leaf summation.
      - Active call:
          1. Collision packing into packets (Lemma D.3 / bipartite-asymmetric p = 5).
          2. Cauchy deformation W(T) and tapered Hermite schedule q_t (Lemma D.4 & D.5).
          3. For each active node t and Lagrange point zeta:
             - Expand crossing entries into modes (Eq. (D.12)).
             - Enumerate mode tuples beta with sum w_Z beta_Z < p_t (exact degree pruning).
             - Build r child networks Z_{g, beta} (Section D.4.6) and contract recursively!
             - Accumulate F(t + alpha * zeta) = sum_beta prod_g Z_{g, beta} mod p^{p_t} (Eq. (D.16)).
          4. Lagrange-interpolate F(t + alpha * z) mod (p^{p_t}, z^{q_t}).
          5. Tapered Hermite recovery of F(0) mod p^P (Eq. (D.9)).
    """
    if stats is not None:
        stats["calls"] = stats.get("calls", 0) + 1
        stats["max_depth_reached"] = max(stats.get("max_depth_reached", 0), depth)

    M = len(btn.edges)
    if depth >= max_depth or M <= leaf_edge_threshold:
        if stats is not None:
            stats["leaves"] = stats.get("leaves", 0) + 1
        return brute_force_contract(btn)

    p = btn.p
    f = btn.f
    ell = btn.ell
    P = btn.P

    # Choose packing & grid parameters according to p_mode
    if p_mode == "p2_a1":
        assert p == 2
        a, L, grid_size, alpha, u_levels = 1, 2, 4, 4, 1
        S = list(range(-2, 2))
        packets, v_groups = pack_edges_p2(btn, a=1, r=r_groups, seed=100 + depth)
    elif p_mode == "p2_a2":
        assert p == 2
        a, L, grid_size, alpha, u_levels = 2, 4, 8, 8, 2
        S = list(range(-4, 4))
        packets, v_groups = pack_edges_p2(btn, a=2, r=r_groups, seed=200 + depth)
    elif p_mode == "p3_eta2_a1":
        assert p == 3 and asym_scheme is not None
        # Gamma's NEW RECORD exact-#BTN ring Z_(3) with eta=2 grid S = {-3,-2,-1,0,1,2} (size 6), alpha = 9, L = 3!
        a, L, grid_size, alpha, u_levels = 1, 3, 6, 9, 1
        S = list(range(-3, 3))
        r_groups = asym_scheme["r"]
        packets, v_groups = pack_edges_p5_asym(btn, a_full=1, top_digits=1, scheme=asym_scheme, seed=350 + depth)
    elif p_mode == "p5_tight_a1":
        assert p == 5
        a, L, grid_size, alpha, u_levels = 1, 2, 5, 5, 1
        S = list(range(-2, 3))
        packets, v_groups = pack_edges_p5_tight_a1(btn, r=r_groups, seed=300 + depth)
    elif p_mode == "p5_asym_a2":
        assert p == 5 and asym_scheme is not None
        a, L, grid_size, alpha, u_levels = 2, 10, 25, 25, 2
        S = list(range(-12, 13))
        r_groups = asym_scheme["r"]
        packets, v_groups = pack_edges_p5_asym(btn, a_full=1, top_digits=2, scheme=asym_scheme, seed=400 + depth)
    elif p_mode == "p5_asym_a1_full":
        assert p == 5 and asym_scheme is not None
        a, L, grid_size, alpha, u_levels = 2, 5, 25, 25, 1
        S = list(range(-12, 13))
        r_groups = asym_scheme["r"]
        packets, v_groups = pack_edges_p5_asym(btn, a_full=1, top_digits=1, scheme=asym_scheme, seed=500 + depth)
    else:
        raise ValueError(f"Unknown p_mode: {p_mode}")

    v_alpha = v_p(alpha, p)
    cp0_info = precompute_C_prime_0(S, p)

    # Exact degree bound of F(T) is M * (|S| - 1)
    deg_F = M * (grid_size - 1)

    # Choose tapered multiplicity schedule q(i) so sum_{t != 0} q_t >= deg_F + 1
    # Linear taper q(i) = h * max(0, u_levels - i)
    active_by_level = defaultdict(list)
    for t in S:
        if t == 0:
            continue
        iv = v_p(t, p)
        if iv < u_levels:
            active_by_level[iv].append(t)
    unit_capacity = sum(len(active_by_level[iv]) * (u_levels - iv) for iv in range(u_levels))
    h_taper = (deg_F + unit_capacity) // unit_capacity  # smallest h with h * unit_capacity >= deg_F + 1
    q_map: Dict[int, int] = {}
    for iv, nodes in active_by_level.items():
        for t in nodes:
            q_map[t] = h_taper * (u_levels - iv)
    assert sum(q_map.values()) > deg_F

    if stats is not None:
        stats["deg_F"] = deg_F
        stats["total_mult"] = sum(q_map.values())

    # Exact precision p_t per active node t (Lemma D.5)
    node_polys: Dict[int, Tuple[int, List[Tuple[Tuple[int, ...], ...]]]] = {}
    # Determine number of Lagrange points (check deg_F + 2 if verifying exact degree bound!)
    n_lagrange = deg_F + (2 if verify_identities else 1)
    assert n_lagrange <= p ** (len(f) - 1), (
        f"Need {n_lagrange} residue lifts, but p^e = {p ** (len(f) - 1)}"
    )

    for t in sorted(q_map.keys()):
        qt = q_map[t]
        i_level = v_p(t, p)
        u_res = ((t // (p ** i_level)) % p)
        assert 1 <= u_res < p

        et_v = exact_Et_valuation(S, q_map, t, p)
        eval_loss = (qt - 1) * (v_alpha - i_level)
        pt = P + max(0, -et_v) + eval_loss + 2  # +2 safety margin
        ring_t = get_ring(p, f, pt)
        alg_t = TruncatedAlgebra(ring_t, ell)
        pts_zeta = ring_t.residue_lifts(n_lagrange)

        vg = v_groups[(i_level, u_res)]
        tile_step = p ** (i_level + 1)

        # Identify crossing modes per packet for this (i_level, u_res)
        # Mode tuple: (mode_id, pkt_idx, y0, b, w_Z, src_g, tgt_g, tile_real_cols)
        modes = []
        # Also record per packet: local pairs, crossing pairs, real row/col ports per group
        pkt_info = []
        for p_idx, pkt in enumerate(packets):
            sg = pkt.slot_groups[(i_level, u_res)]
            row_ports_by_g = defaultdict(list)
            col_ports_by_g = defaultdict(list)
            for slot, eid in sorted(pkt.real_edges.items()):
                rg, cg = sg[slot]
                row_ports_by_g[rg].append((slot, eid))
                col_ports_by_g[cg].append((slot, eid))

            # Verify strict locality at T = t: if y - x == t, then row_group(x) == col_group(y)!
            if verify_identities:
                for x in pkt.real_edges:
                    for y in pkt.real_edges:
                        if y - x == t:
                            assert sg[x][0] == sg[y][1], (
                                f"LOCALITY VIOLATION at t={t}, pkt={pkt.pid}, x={x}, y={y}: "
                                f"rg={sg[x][0]} != cg={sg[y][1]}"
                            )

            # Group real column ports by tile y0 = y % tile_step
            tiles = defaultdict(list)  # y0 -> list of (y, j, cg, eid)
            for y, eid in sorted(pkt.real_edges.items()):
                y0 = y % tile_step
                j_val = y // tile_step
                cg = sg[y][1]
                tiles[y0].append((y, j_val, cg, eid))

            # For each tile y0 and each target group tgt_g != src_g that actually has real row ports in pkt:
            pkt_modes_by_tgt = defaultdict(list)
            pkt_modes_by_src = defaultdict(list)
            for y0, col_list in sorted(tiles.items()):
                src_g = col_list[0][2]
                assert all(item[2] == src_g for item in col_list), "Column group not constant on tile!"
                max_j = max(item[1] for item in col_list)
                # Which target groups have crossing rows to this tile?
                for tgt_g, r_list in sorted(row_ports_by_g.items()):
                    if tgt_g == src_g:
                        continue
                    # If max_j == 0, j^b = 0 for all b >= 1 (only b = 0 contributes!)
                    # Otherwise b ranges over b >= 0 with w_Z = b + 1 < pt
                    # Moreover exact valuation of first term is >= v_alpha - i_level,
                    # so actual min weight is (v_alpha - i_level) + b!
                    b_range = [0] if max_j == 0 else [b for b in range(pt) if (v_alpha - i_level) + b < pt]
                    for b in b_range:
                        w_Z = (v_alpha - i_level) + b  # exact guaranteed p-adic weight >= b + 1
                        if w_Z >= pt:
                            continue
                        m_id = len(modes)
                        m_rec = {
                            "id": m_id,
                            "pkt_idx": p_idx,
                            "y0": y0,
                            "b": b,
                            "w": w_Z,
                            "src_g": src_g,
                            "tgt_g": tgt_g,
                            "cols": col_list,  # (y, j, cg, eid)
                        }
                        modes.append(m_rec)
                        pkt_modes_by_tgt[tgt_g].append(m_rec)
                        pkt_modes_by_src[src_g].append(m_rec)

            pkt_info.append({
                "pkt": pkt,
                "row_ports_by_g": row_ports_by_g,
                "col_ports_by_g": col_ports_by_g,
                "modes_by_tgt": pkt_modes_by_tgt,
                "modes_by_src": pkt_modes_by_src,
            })

        # Enumerate feasible mode tuples beta satisfying:
        #   (1) sum_Z w_Z * beta_Z < pt
        #   (2) For every (pkt, tgt_g): sum_{Z in pkt, tgt=tgt_g} beta_Z <= |row_ports_by_g[tgt_g]|
        #       (exact degree bound of the product of affine row factors in that packet & group!)
        # Group modes by (pkt_idx, tgt_g) for clean exact enumeration
        groups_of_modes = []
        for p_idx, pinfo in enumerate(pkt_info):
            for tgt_g, m_list in sorted(pinfo["modes_by_tgt"].items()):
                cap = len(pinfo["row_ports_by_g"][tgt_g])
                groups_of_modes.append((m_list, cap))

        feasible_betas: List[Dict[int, int]] = []

        def enum_betas(g_idx: int, rem_weight: int, cur_beta: Dict[int, int]):
            if g_idx == len(groups_of_modes):
                feasible_betas.append(cur_beta.copy())
                return
            m_list, cap = groups_of_modes[g_idx]

            def enum_within(m_pos: int, rem_cap: int, rem_w: int):
                if m_pos == len(m_list):
                    enum_betas(g_idx + 1, rem_w, cur_beta)
                    return
                m_rec = m_list[m_pos]
                w = m_rec["w"]
                max_e = min(rem_cap, (rem_w - 1) // w)
                for exp in range(max_e + 1):
                    if exp > 0:
                        cur_beta[m_rec["id"]] = exp
                    elif m_rec["id"] in cur_beta:
                        del cur_beta[m_rec["id"]]
                    enum_within(m_pos + 1, rem_cap - exp, rem_w - exp * w)
                if m_rec["id"] in cur_beta:
                    del cur_beta[m_rec["id"]]

            enum_within(0, cap, rem_weight)

        enum_betas(0, pt, {})
        if stats is not None:
            stats["max_betas"] = max(stats.get("max_betas", 0), len(feasible_betas))
            stats["max_pt"] = max(stats.get("max_pt", 0), pt)

        # Precompute valid side-0 old-vertex masks ONCE per (t, g), AND pre-aggregate beta-independent
        # (old vertices + local zero-mode packets) ONCE per (t, zeta, g) projected onto crossing-packet ports!
        # Mathematically 100% IDENTICAL to brute_force_contract(child_btn), just avoids re-multiplying
        # beta-independent vertices across all beta tuples!
        precomputed_child_masks: Dict[int, List[Tuple[int, Tuple[Tuple[int, ...], ...]]]] = {}
        zeta_base_table: Dict[Tuple[int, int], Tuple[List[int], Dict[Tuple[int, ...], Tuple[Tuple[int, ...], ...]]]] = {}

        def _leaf_child_fast(child_btn: BipartiteBTN, g_idx: int, z_idx_cur: int, ring_cur: UnramifiedRing, alg_cur: TruncatedAlgebra, crossing_pkt_vids: set):
            old_verts = [v for v in child_btn.vertices.values() if v.side == 0]
            local_pkts = [v for v in child_btn.vertices.values() if v.side == 1 and v.vid not in crossing_pkt_vids]
            cross_pkts = [v for v in child_btn.vertices.values() if v.side == 1 and v.vid in crossing_pkt_vids]
            if g_idx not in precomputed_child_masks:
                v_valid_lists = []
                iso_prod = alg_cur.one
                for v in old_verts:
                    deg = len(v.ports)
                    if deg == 0:
                        val = tuple(tuple(c % ring_cur.mod for c in coord) for coord in v.eval_fn(()))
                        iso_prod = alg_cur.mul(iso_prod, val)
                        continue
                    valid_v = []
                    for lmask in range(1 << deg):
                        bits = tuple((lmask >> k) & 1 for k in range(deg))
                        val = v.eval_fn(bits)
                        if any(any(c != 0 for c in coord) for coord in val):
                            lifted = tuple(tuple(c % ring_cur.mod for c in coord) for coord in val)
                            gmask = 0
                            for k, eid in enumerate(v.ports):
                                if (lmask >> k) & 1:
                                    gmask |= (1 << eid)
                            valid_v.append((gmask, lifted))
                    v_valid_lists.append(valid_v)
                combined = []
                if iso_prod != alg_cur.zero:
                    def build_masks(idx: int, cur_mask: int, cur_val):
                        if idx == len(v_valid_lists):
                            combined.append((cur_mask, cur_val))
                            return
                        for gmask, vval in v_valid_lists[idx]:
                            nv = alg_cur.mul(cur_val, vval)
                            if nv != alg_cur.zero:
                                build_masks(idx + 1, cur_mask | gmask, nv)
                    build_masks(0, 0, iso_prod)
                precomputed_child_masks[g_idx] = combined

            zk = (z_idx_cur, g_idx)
            zero_b = ring_cur.zero
            one_b = ring_cur.one
            if zk not in zeta_base_table:
                # Collect ordered list of crossing-packet edge IDs
                c_eids = sorted({eid for pv in cross_pkts for eid in pv.ports})
                agg: Dict[Tuple[int, ...], Tuple[Tuple[int, ...], ...]] = {}
                for mask, old_prod in precomputed_child_masks[g_idx]:
                    loc_scalar = one_b
                    for pv in local_pkts:
                        bits = tuple((mask >> eid) & 1 for eid in pv.ports)
                        val0 = pv.eval_fn(bits)[0]
                        if val0 == zero_b:
                            loc_scalar = zero_b
                            break
                        loc_scalar = ring_cur.mul(loc_scalar, val0)
                        if loc_scalar == zero_b:
                            break
                    if loc_scalar == zero_b:
                        continue
                    contrib = alg_cur.scale_base(loc_scalar, old_prod)
                    ckey = tuple((mask >> eid) & 1 for eid in c_eids)
                    if ckey in agg:
                        agg[ckey] = alg_cur.add(agg[ckey], contrib)
                    else:
                        agg[ckey] = contrib
                zeta_base_table[zk] = (c_eids, agg)

            c_eids, agg = zeta_base_table[zk]
            if not cross_pkts:
                return agg.get((), alg_cur.zero)
            eid_pos = {eid: idx for idx, eid in enumerate(c_eids)}
            cross_port_pos = [(pv, [eid_pos[eid] for eid in pv.ports]) for pv in cross_pkts]
            total = alg_cur.zero
            for ckey, base_val in agg.items():
                if base_val == alg_cur.zero:
                    continue
                pkt_scalar = one_b
                for pv, pos_list in cross_port_pos:
                    bits = tuple(ckey[pos] for pos in pos_list)
                    val0 = pv.eval_fn(bits)[0]
                    if val0 == zero_b:
                        pkt_scalar = zero_b
                        break
                    pkt_scalar = ring_cur.mul(pkt_scalar, val0)
                    if pkt_scalar == zero_b:
                        break
                if pkt_scalar != zero_b:
                    total = alg_cur.add(total, alg_cur.scale_base(pkt_scalar, base_val))
            return total

        # Evaluate F(t + alpha * zeta) for each Lagrange point zeta via Eq. (D.16)
        F_vals = []
        for z_idx, zeta in enumerate(pts_zeta):
            c_div_alpha = eval_C_over_cp0(p, S, alpha, t, zeta, ring_t, cp0_info)
            # Precompute local W_{xy}(T) and mode coefficients c_{x, Z} for all packets
            pkt_local_W = []
            pkt_mode_coeffs = []  # pkt_idx -> {x: {m_id: coeff}}
            for p_idx, pinfo in enumerate(pkt_info):
                pkt = pinfo["pkt"]
                sg = pkt.slot_groups[(i_level, u_res)]
                loc_W = {}
                for x in pkt.real_edges:
                    rg = sg[x][0]
                    for y in pkt.real_edges:
                        if sg[y][1] == rg:
                            loc_W[(x, y)] = eval_W_entry(p, S, alpha, t, zeta, y - x, ring_t, cp0_info)
                pkt_local_W.append(loc_W)

                m_coeffs_by_x = defaultdict(dict)
                for tgt_g, m_list in pinfo["modes_by_tgt"].items():
                    for x, _eid in pinfo["row_ports_by_g"][tgt_g]:
                        for m_rec in m_list:
                            mc = eval_mode_coeff(
                                p, S, alpha, t, zeta, x, m_rec["y0"], i_level, m_rec["b"],
                                ring_t, cp0_info, c_div_alpha
                            )
                            # Verify mode divisibility by p^{w_Z}!
                            if verify_identities and z_idx == 0:
                                pw = p ** m_rec["w"]
                                assert all(c % pw == 0 for c in mc), "Mode coeff divisibility violation!"
                            m_coeffs_by_x[x][m_rec["id"]] = mc
                pkt_mode_coeffs.append(m_coeffs_by_x)

                # Verify Eq. (D.12) directly on every crossing pair (x, y) on first zeta!
                if verify_identities and z_idx == 0:
                    for x in pkt.real_edges:
                        rg = sg[x][0]
                        for y in pkt.real_edges:
                            cg = sg[y][1]
                            if rg == cg:
                                continue
                            exact_w = eval_W_entry(p, S, alpha, t, zeta, y - x, ring_t, cp0_info)
                            y0 = y % tile_step
                            j_val = y // tile_step
                            approx_w = ring_t.zero
                            for m_rec in pinfo["modes_by_tgt"][rg]:
                                if m_rec["y0"] == y0:
                                    term = ring_t.scale(pow(j_val, m_rec["b"], ring_t.mod), m_coeffs_by_x[x][m_rec["id"]])
                                    approx_w = ring_t.add(approx_w, term)
                            assert exact_w == approx_w, (
                                f"Eq (D.12) mismatch at t={t}, x={x}, y={y}: exact={exact_w} vs approx={approx_w}"
                            )

            # Sum over all feasible mode tuples beta: F(T) = sum_beta prod_{g=0}^{r-1} Z_{g, beta}
            # Cache Z_{g, beta} keyed by (g, beta restricted to modes touching g) for speed!
            child_cache: Dict[Tuple[int, Tuple[Tuple[int, int], ...]], Tuple[Tuple[int, ...], ...]] = {}

            # Precompute which mode IDs touch each group g
            modes_touching_g = [set() for _ in range(r_groups)]
            for m_rec in modes:
                modes_touching_g[m_rec["src_g"]].add(m_rec["id"])
                modes_touching_g[m_rec["tgt_g"]].add(m_rec["id"])

            F_T = alg_t.zero
            for beta in feasible_betas:
                prod_g = alg_t.one
                for g in range(r_groups):
                    rel_key = (g, tuple(sorted((mid, beta[mid]) for mid in modes_touching_g[g] if mid in beta)))
                    if rel_key in child_cache:
                        Z_g = child_cache[rel_key]
                    else:
                        Z_g = _build_and_contract_child(
                            btn=btn,
                            g=g,
                            vg=vg,
                            pkt_info=pkt_info,
                            pkt_local_W=pkt_local_W,
                            pkt_mode_coeffs=pkt_mode_coeffs,
                            beta=beta,
                            ring_t=ring_t,
                            alg_t=alg_t,
                            depth=depth,
                            max_depth=max_depth,
                            leaf_edge_threshold=leaf_edge_threshold,
                            p_mode=p_mode,
                            r_groups=r_groups,
                            asym_scheme=asym_scheme,
                            stats=stats,
                            leaf_fast_fn=_leaf_child_fast,
                            z_idx_cur=z_idx,
                        )
                        child_cache[rel_key] = Z_g
                    prod_g = alg_t.mul(prod_g, Z_g)
                    if prod_g == alg_t.zero:
                        break
                F_T = alg_t.add(F_T, prod_g)

            # On first zeta (if verify_identities and M <= 10), cross-check Eq. (D.16) directly against Eq. (D.8)!
            if verify_identities and z_idx == 0 and M <= 6:
                direct_FT = _direct_eval_F_T(btn, packets, p, S, alpha, t, zeta, ring_t, alg_t, cp0_info)
                assert F_T == direct_FT, f"Eq (D.16) vs (D.8) mismatch at t={t}: {F_T} != {direct_FT}"

            F_vals.append(F_T)

        # Lagrange interpolation of F(t + alpha * z) mod p^{pt}
        full_poly = lagrange_interpolate_poly(pts_zeta, F_vals, alg_t, trunc_deg=n_lagrange if verify_identities else qt)
        if verify_identities:
            # Verify exact degree bound: coefficient of z^{deg_F + 1} MUST be zero!
            assert full_poly[deg_F + 1] == alg_t.zero, (
                f"Degree bound violation at t={t}: coeff of z^{deg_F + 1} is {full_poly[deg_F + 1]}"
            )
        node_polys[t] = (pt, full_poly[:qt])

    # Tapered Hermite recovery of F(0) mod p^P (Lemma D.5 / Eq. (D.9))
    return hermite_recover_F0(p, f, ell, P, S, alpha, q_map, node_polys)


def _direct_eval_F_T(btn, packets, p, S, alpha, t, zeta, ring_t, alg_t, cp0_info):
    """Direct O(4^M) evaluation of Eq. (D.8) for cross-checking small networks."""
    M = len(btn.edges)
    row_verts = [v for v in btn.vertices.values() if v.side == 0]
    col_verts = [v for v in btn.vertices.values() if v.side == 1]
    # Precompute full W(T) on edges
    W_edge = {}
    for pkt in packets:
        for x, eid_x in pkt.real_edges.items():
            for y, eid_y in pkt.real_edges.items():
                W_edge[(eid_x, eid_y)] = eval_W_entry(p, S, alpha, t, zeta, y - x, ring_t, cp0_info)
    total = alg_t.zero
    for y_mask in range(1 << M):
        A_Y = alg_t.one
        for v in row_verts:
            bits = tuple((y_mask >> eid) & 1 for eid in v.ports)
            val = tuple(tuple(c % ring_t.mod for c in coord) for coord in v.eval_fn(bits))
            A_Y = alg_t.mul(A_Y, val)
        if A_Y == alg_t.zero:
            continue
        for x_mask in range(1 << M):
            B_X = alg_t.one
            for v in col_verts:
                bits = tuple((x_mask >> eid) & 1 for eid in v.ports)
                val = tuple(tuple(c % ring_t.mod for c in coord) for coord in v.eval_fn(bits))
                B_X = alg_t.mul(B_X, val)
            if B_X == alg_t.zero:
                continue
            l_prod = ring_t.one
            for eid_x in range(M):
                wx = ring_t.zero
                for eid_y in range(M):
                    if ((x_mask >> eid_y) & 1) and (eid_x, eid_y) in W_edge:
                        wx = ring_t.add(wx, W_edge[(eid_x, eid_y)])
                yx = (y_mask >> eid_x) & 1
                fac = wx if yx == 1 else ring_t.sub(ring_t.one, wx)
                l_prod = ring_t.mul(l_prod, fac)
            total = alg_t.add(total, alg_t.scale_base(l_prod, alg_t.mul(A_Y, B_X)))
    return total


def _build_and_contract_child(
    btn: BipartiteBTN,
    g: int,
    vg: Dict[str, int],
    pkt_info: List[dict],
    pkt_local_W: List[dict],
    pkt_mode_coeffs: List[dict],
    beta: Dict[int, int],
    ring_t: UnramifiedRing,
    alg_t: TruncatedAlgebra,
    depth: int,
    max_depth: int,
    leaf_edge_threshold: int,
    p_mode: str,
    r_groups: int,
    asym_scheme: Optional[dict],
    stats: Optional[dict],
    leaf_fast_fn=None,
    z_idx_cur: int = 0,
) -> Tuple[Tuple[int, ...], ...]:
    """
    Construct child network for group g (Section D.4.6) and contract it recursively.
      - Side 0 of child: all old vertices of btn in group g (both old-row and old-col!).
      - Side 1 of child: one vertex per packet, connected to retained row/col ports of group g.
      - Packet tensor entry = [Z^{beta_tgt}] prod_{row x in g} l_{Y_x}(local_x + modes)
                              * prod_{src(Z)=g} L_Z(X)^{beta_Z}.
    """
    child_edges: List[Tuple[str, str]] = []
    old_v_ports: Dict[str, List[int]] = {}
    # Map (old_side, old_eid) -> new child_eid
    port_to_child_eid: Dict[Tuple[int, int], int] = {}

    # Collect old vertices in group g
    old_vids_g = [vid for vid, grp in vg.items() if grp == g]
    for vid in old_vids_g:
        old_v_ports[vid] = []

    # Create child edges from each old vertex in group g to its packet vertex
    pkt_child_ports: Dict[int, Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]] = {}
    for p_idx, pinfo in enumerate(pkt_info):
        pkt_vid = f"P{depth}_{g}_{p_idx}"
        r_ports = []  # (slot_x, child_eid)
        c_ports = []  # (slot_y, child_eid)
        for slot_x, old_eid in pinfo["row_ports_by_g"].get(g, []):
            rv = btn.edges[old_eid][0]
            ceid = len(child_edges)
            child_edges.append((rv, pkt_vid))
            port_to_child_eid[(0, old_eid)] = ceid
            r_ports.append((slot_x, ceid))
        for slot_y, old_eid in pinfo["col_ports_by_g"].get(g, []):
            cv = btn.edges[old_eid][1]
            ceid = len(child_edges)
            child_edges.append((cv, pkt_vid))
            port_to_child_eid[(1, old_eid)] = ceid
            c_ports.append((slot_y, ceid))
        pkt_child_ports[p_idx] = (r_ports, c_ports)

    child_vertices: Dict[str, VertexTensor] = {}
    # Retained old vertices (placed on side 0 of child, keeping exact creation_P & eval_fn!)
    for vid in old_vids_g:
        ov = btn.vertices[vid]
        new_ports = [port_to_child_eid[(ov.side, old_eid)] for old_eid in ov.ports]
        child_vertices[vid] = VertexTensor(
            vid=vid,
            side=0,
            ports=new_ports,
            creation_P=ov.creation_P,
            eval_fn=ov.eval_fn,
        )

    # New packet vertices (placed on side 1 of child, creation_P = ring_t.P)
    for p_idx, pinfo in enumerate(pkt_info):
        pkt_vid = f"P{depth}_{g}_{p_idx}"
        r_ports, c_ports = pkt_child_ports[p_idx]
        tgt_modes = pinfo["modes_by_tgt"].get(g, [])
        src_modes = pinfo["modes_by_src"].get(g, [])
        target_exps = {m["id"]: beta.get(m["id"], 0) for m in tgt_modes}
        src_active = [(m, beta.get(m["id"], 0)) for m in src_modes if beta.get(m["id"], 0) > 0]

        # Fast-check structural zero: if any target_exp > 0 and there are no target rows, child is 0!
        if not r_ports and any(e > 0 for e in target_exps.values()):
            return alg_t.zero

        # Skip completely empty packet vertices with no ports and no active modes (they contribute 1)
        if not r_ports and not c_ports and not any(e > 0 for e in target_exps.values()) and not src_active:
            continue

        all_ports = [ceid for _, ceid in r_ports] + [ceid for _, ceid in c_ports]
        n_r = len(r_ports)
        r_slots = [s for s, _ in r_ports]
        c_slots = [s for s, _ in c_ports]
        loc_W = pkt_local_W[p_idx]
        m_coeffs_by_x = pkt_mode_coeffs[p_idx]

        def make_pkt_eval(
            _n_r=n_r,
            _r_slots=r_slots,
            _c_slots=c_slots,
            _loc_W=loc_W,
            _m_coeffs_by_x=m_coeffs_by_x,
            _target_exps=target_exps,
            _src_active=src_active,
            _ring=ring_t,
            _alg=alg_t,
        ):
            c_slot_to_idx = {s: idx for idx, s in enumerate(_c_slots)}
            memo_bits = {}

            def eval_pkt(bits: Tuple[int, ...]):
                cached = memo_bits.get(bits)
                if cached is not None:
                    return cached
                y_bits = bits[:_n_r]
                x_bits = bits[_n_r:]
                # Compute product of L_Z(X)^{beta_Z} for modes sourced at g in this packet
                src_prod = 1
                for m_rec, exp in _src_active:
                    lz = 0
                    b_exp = m_rec["b"]
                    for y_slot, j_val, _cg, _eid in m_rec["cols"]:
                        if x_bits[c_slot_to_idx[y_slot]]:
                            lz += pow(j_val, b_exp)
                    if lz == 0:
                        memo_bits[bits] = _alg.zero
                        return _alg.zero
                    src_prod = (src_prod * pow(lz % _ring.mod, exp, _ring.mod)) % _ring.mod
                # Build affine row factors l_{Y_x}(local_x + sum c_{x, Z} Z)
                row_factors = []
                for idx_r, x_slot in enumerate(_r_slots):
                    loc_val = _ring.zero
                    for idx_c, y_slot in enumerate(_c_slots):
                        if x_bits[idx_c]:
                            loc_val = _ring.add(loc_val, _loc_W[(x_slot, y_slot)])
                    yx = y_bits[idx_r]
                    if yx == 1:
                        const_x = loc_val
                        mc_map = _m_coeffs_by_x.get(x_slot, {})
                    else:
                        const_x = _ring.sub(_ring.one, loc_val)
                        mc_map = {mid: _ring.neg(c) for mid, c in _m_coeffs_by_x.get(x_slot, {}).items()}
                    row_factors.append((const_x, mc_map))
                extracted = expand_packet_row_coeff(row_factors, _target_exps, _ring)
                scalar_val = _ring.scale(src_prod, extracted)
                out = _alg.from_base(scalar_val)
                memo_bits[bits] = out
                return out

            return eval_pkt

        child_vertices[pkt_vid] = VertexTensor(
            vid=pkt_vid,
            side=1,
            ports=all_ports,
            creation_P=ring_t.P,
            eval_fn=make_pkt_eval(),
        )

    child_btn = BipartiteBTN(
        p=btn.p,
        f=btn.f,
        ell=btn.ell,
        P=ring_t.P,
        edges=child_edges,
        vertices=child_vertices,
    )
    # Track which packet vertices have modes touching g (beta-dependent!) vs local-only (beta-independent!)
    crossing_pkt_vids = set()
    for p_idx, pinfo in enumerate(pkt_info):
        if pinfo["modes_by_tgt"].get(g) or pinfo["modes_by_src"].get(g):
            crossing_pkt_vids.add(f"P{depth}_{g}_{p_idx}")

    # Recursive call! Use fast exact leaf contraction when child is a leaf
    if (depth + 1 >= max_depth or len(child_edges) <= leaf_edge_threshold) and leaf_fast_fn is not None:
        if stats is not None:
            stats["calls"] = stats.get("calls", 0) + 1
            stats["leaves"] = stats.get("leaves", 0) + 1
            stats["max_depth_reached"] = max(stats.get("max_depth_reached", 0), depth + 1)
        return leaf_fast_fn(child_btn, g, z_idx_cur, ring_t, alg_t, crossing_pkt_vids)
    child_mode = "p2_a1" if btn.p == 2 else "p5_tight_a1"
    return contract_thm_d1(
        child_btn,
        depth=depth + 1,
        max_depth=max_depth,
        leaf_edge_threshold=leaf_edge_threshold,
        p_mode=child_mode,
        r_groups=2,
        asym_scheme=asym_scheme,
        verify_identities=False,
        stats=stats,
    )


# ============================================================================
# 7. Real BTN Benchmarks: Random Nonlinear, Factoring (N=15,21,35), (2,1)-QCSD
# ============================================================================

def make_pred_tensor_fn(p: int, f: List[int], ell: int, P0: int, val_fn: Callable[[Tuple[int, ...]], List[int]]):
    base = get_ring(p, f, P0)
    alg = TruncatedAlgebra(base, ell)

    def eval_fn(bits: Tuple[int, ...]):
        return alg.from_int_poly(val_fn(bits))

    return eval_fn


def build_random_nonlinear_btn(
    p: int,
    f: List[int],
    ell: int,
    P0: int,
    n_left: int,
    n_right: int,
    n_edges: int,
    include_isolated: bool = True,
    seed: int = 7,
    zero_prob: float = 0.25,
) -> BipartiteBTN:
    """
    Random bipartite multigraph BTN with parallel multi-edges, arbitrary nonlinear
    vertex predicates/weights in (Z / p^{P0} Z)[V]/(V^ell), and an optional isolated vertex.
    """
    rng = random.Random(seed)
    edges = []
    v_ports = defaultdict(list)
    for eid in range(n_edges):
        lv = f"L{rng.randrange(n_left)}"
        rv = f"R{rng.randrange(n_right)}"
        edges.append((lv, rv))
        v_ports[lv].append(eid)
        v_ports[rv].append(eid)

    # Plant 4 distinct random global assignments with nonzero weights so Z(G) is genuinely large and nontrivial!
    planted_masks = [rng.randrange(1 << n_edges) for _ in range(4)]

    vertices = {}
    for i in range(n_left):
        vid = f"L{i}"
        ports = v_ports[vid]
        deg = len(ports)
        table = {}
        for mask in range(1 << deg):
            bits = tuple((mask >> b) & 1 for b in range(deg))
            if rng.random() < zero_prob:
                table[bits] = [0] * ell
            else:
                table[bits] = [rng.randrange(1, 3) for _ in range(ell)]
        for pm in planted_masks:
            pbits = tuple((pm >> eid) & 1 for eid in ports)
            if all(c == 0 for c in table[pbits]):
                table[pbits] = [rng.randrange(1, 3) for _ in range(ell)]
        vertices[vid] = VertexTensor(
            vid=vid,
            side=0,
            ports=ports,
            creation_P=P0,
            eval_fn=make_pred_tensor_fn(p, f, ell, P0, lambda b, tb=table: tb[b]),
        )
    for j in range(n_right):
        vid = f"R{j}"
        ports = v_ports[vid]
        deg = len(ports)
        table = {}
        for mask in range(1 << deg):
            bits = tuple((mask >> b) & 1 for b in range(deg))
            if rng.random() < zero_prob:
                table[bits] = [0] * ell
            else:
                table[bits] = [rng.randrange(1, 3) for _ in range(ell)]
        for pm in planted_masks:
            pbits = tuple((pm >> eid) & 1 for eid in ports)
            if all(c == 0 for c in table[pbits]):
                table[pbits] = [rng.randrange(1, 3) for _ in range(ell)]
        vertices[vid] = VertexTensor(
            vid=vid,
            side=1,
            ports=ports,
            creation_P=P0,
            eval_fn=make_pred_tensor_fn(p, f, ell, P0, lambda b, tb=table: tb[b]),
        )
    if include_isolated:
        # Isolated degree-0 vertex contributing scalar (3 + 2*V + ...)
        iso_vec = [3 if k == 0 else (2 if k == 1 else 1) for k in range(ell)]
        vertices["ISO"] = VertexTensor(
            vid="ISO",
            side=0,
            ports=[],
            creation_P=P0,
            eval_fn=make_pred_tensor_fn(p, f, ell, P0, lambda _b, iv=iso_vec: iv),
        )
    return BipartiteBTN(p=p, f=f, ell=ell, P=P0, edges=edges, vertices=vertices)


def build_factoring_btn(N: int, p: int, f: List[int], P0: int) -> BipartiteBTN:
    """
    Genuine parsimonious 14-edge bipartite bit-level integer factoring BTN!
    Counts exact number of nontrivial ordered factorizations (A, B) with A * B = N
    and 1 < A, B <= 7 (3-bit factors: covers N = 9, 15, 21, 25, 35, 49 and primes <= 47).

    Bipartite topology (Left = {V_A, V_B, C_0, C_1}, Right = {K_low, K_high}):
      - V_A (Left): enforces 1 < A < N and copies (a0, a1) to K_low and (a0, a1, a2) to K_high (5 edges)
      - V_B (Left): enforces 1 < B < N and copies (b0, b1) to K_low and (b0, b1, b2) to K_high (5 edges)
      - K_low (Right): checks (a0 + 2*a1)*(b0 + 2*b1) == (N % 4) + 4*(c0 + 2*c1) (6 edges)
      - C_0, C_1 (Left): carry-relay equality hubs passing c0, c1 from K_low to K_high (4 edges)
      - K_high (Right): checks (A*B - A_low*B_low)//4 + carry == N // 4 (8 edges)
    Total = 14 edges, strictly bipartite, parsimonious!
    """
    edges = [
        # 0, 1: V_A -> K_low (a0, a1)
        ("V_A", "K_low"), ("V_A", "K_low"),
        # 2, 3, 4: V_A -> K_high (a0, a1, a2)
        ("V_A", "K_high"), ("V_A", "K_high"), ("V_A", "K_high"),
        # 5, 6: V_B -> K_low (b0, b1)
        ("V_B", "K_low"), ("V_B", "K_low"),
        # 7, 8, 9: V_B -> K_high (b0, b1, b2)
        ("V_B", "K_high"), ("V_B", "K_high"), ("V_B", "K_high"),
        # 10, 11: C_0 -> K_low, C_0 -> K_high (carry bit 0)
        ("C_0", "K_low"), ("C_0", "K_high"),
        # 12, 13: C_1 -> K_low, C_1 -> K_high (carry bit 1)
        ("C_1", "K_low"), ("C_1", "K_high"),
    ]

    def pred_factor_copy(bits):
        # bits = (a0_low, a1_low, a0_hi, a1_hi, a2_hi)
        if bits[0] != bits[2] or bits[1] != bits[3]:
            return [0]
        val = bits[2] + 2 * bits[3] + 4 * bits[4]
        return [1] if (1 < val < N) else [0]

    def pred_eq2(bits):
        return [1] if bits[0] == bits[1] else [0]

    def pred_K_low(bits):
        # bits = (a0, a1, b0, b1, c0, c1)
        a_lo = bits[0] + 2 * bits[1]
        b_lo = bits[2] + 2 * bits[3]
        carry = bits[4] + 2 * bits[5]
        return [1] if (a_lo * b_lo == (N % 4) + 4 * carry) else [0]

    def pred_K_high(bits):
        # bits = (a0, a1, a2, b0, b1, b2, c0, c1)
        a_lo = bits[0] + 2 * bits[1]
        b_lo = bits[3] + 2 * bits[4]
        A = a_lo + 4 * bits[2]
        B = b_lo + 4 * bits[5]
        carry = bits[6] + 2 * bits[7]
        diff = A * B - a_lo * b_lo
        assert diff % 4 == 0
        return [1] if (diff // 4 + carry == N // 4) else [0]

    vertices = {
        "V_A": VertexTensor("V_A", 0, [0, 1, 2, 3, 4], P0, make_pred_tensor_fn(p, f, 1, P0, pred_factor_copy)),
        "V_B": VertexTensor("V_B", 0, [5, 6, 7, 8, 9], P0, make_pred_tensor_fn(p, f, 1, P0, pred_factor_copy)),
        "C_0": VertexTensor("C_0", 0, [10, 11], P0, make_pred_tensor_fn(p, f, 1, P0, pred_eq2)),
        "C_1": VertexTensor("C_1", 0, [12, 13], P0, make_pred_tensor_fn(p, f, 1, P0, pred_eq2)),
        "K_low": VertexTensor("K_low", 1, [0, 1, 5, 6, 10, 12], P0, make_pred_tensor_fn(p, f, 1, P0, pred_K_low)),
        "K_high": VertexTensor("K_high", 1, [2, 3, 4, 7, 8, 9, 11, 13], P0, make_pred_tensor_fn(p, f, 1, P0, pred_K_high)),
    }
    return BipartiteBTN(p=p, f=f, ell=1, P=P0, edges=edges, vertices=vertices)


def build_qcsd_btn(syndrome: Tuple[int, int, int], target_weight: int, p: int, f: List[int], P0: int) -> BipartiteBTN:
    """
    Genuine parsimonious 13-edge bipartite (2, 1)-QCSD parity-check + weight BTN!
    H = [I_3 | C_3] on n = 6 error bits x = (x0, x1, x2, x3, x4, x5), where C_3 is the
    3x3 weight-2 circulant: row j checks x_j XOR x_{3+j} XOR x_{3 + (j+1)%3} == s_j,
    subject to exact Hamming weight wt(x) == target_weight.

    Bipartite topology (exact block-hub encoding, mirroring high-degree BTN compression):
      Left:  V_L (holds x0,x1,x2; outputs x0->P0, x1->P1, x2->P2, and 2-bit wt(x_L)->WT: 5 edges)
             V_R (holds x3,x4,x5; outputs 2 copies of each x_{3+j} to P_j and P_{j-1}, plus 2-bit wt(x_R)->WT: 8 edges)
      Right: P_0, P_1, P_2 (3 parity checks, deg 3 each: 9 edges)
             WT (checks wt(x_L) + wt(x_R) == target_weight, deg 4: 4 edges)
    Total = 9 + 4 = 13 edges, strictly bipartite, exact parsimonious count of (2,1)-QCSD solutions!
    """
    edges = [
        # 0, 1, 2: V_L -> P_0, P_1, P_2 (x0, x1, x2)
        ("V_L", "P_0"), ("V_L", "P_1"), ("V_L", "P_2"),
        # 3, 4: V_L -> WT (2-bit wt(x_L) = wL0 + 2*wL1)
        ("V_L", "WT"), ("V_L", "WT"),
        # 5, 6: V_R -> P_0 (x3, x4)
        ("V_R", "P_0"), ("V_R", "P_0"),
        # 7, 8: V_R -> P_1 (x4, x5)
        ("V_R", "P_1"), ("V_R", "P_1"),
        # 9, 10: V_R -> P_2 (x5, x3)
        ("V_R", "P_2"), ("V_R", "P_2"),
        # 11, 12: V_R -> WT (2-bit wt(x_R) = wR0 + 2*wR1)
        ("V_R", "WT"), ("V_R", "WT"),
    ]
    assert len(edges) == 13

    def pred_VL(bits):
        # bits = (x0, x1, x2, wL0, wL1)
        return [1] if (bits[0] + bits[1] + bits[2] == bits[3] + 2 * bits[4]) else [0]

    def pred_VR(bits):
        # bits = (x3_p0, x4_p0, x4_p1, x5_p1, x5_p2, x3_p2, wR0, wR1)
        if bits[0] != bits[5] or bits[1] != bits[2] or bits[3] != bits[4]:
            return [0]
        return [1] if (bits[0] + bits[1] + bits[3] == bits[6] + 2 * bits[7]) else [0]

    vertices = {
        "V_L": VertexTensor("V_L", 0, [0, 1, 2, 3, 4], P0, make_pred_tensor_fn(p, f, 1, P0, pred_VL)),
        "V_R": VertexTensor("V_R", 0, [5, 6, 7, 8, 9, 10, 11, 12], P0, make_pred_tensor_fn(p, f, 1, P0, pred_VR)),
        "P_0": VertexTensor("P_0", 1, [0, 5, 6], P0, make_pred_tensor_fn(p, f, 1, P0, lambda b, s=syndrome[0]: [1] if ((b[0] ^ b[1] ^ b[2]) == s) else [0])),
        "P_1": VertexTensor("P_1", 1, [1, 7, 8], P0, make_pred_tensor_fn(p, f, 1, P0, lambda b, s=syndrome[1]: [1] if ((b[0] ^ b[1] ^ b[2]) == s) else [0])),
        "P_2": VertexTensor("P_2", 1, [2, 9, 10], P0, make_pred_tensor_fn(p, f, 1, P0, lambda b, s=syndrome[2]: [1] if ((b[0] ^ b[1] ^ b[2]) == s) else [0])),
        "WT": VertexTensor("WT", 1, [3, 4, 11, 12], P0, make_pred_tensor_fn(p, f, 1, P0, lambda b, tw=target_weight: [1] if ((b[0] + 2 * b[1] + b[2] + 2 * b[3]) == tw) else [0])),
    }
    return BipartiteBTN(p=p, f=f, ell=1, P=P0, edges=edges, vertices=vertices)


def exact_qcsd_count(syndrome: Tuple[int, int, int], target_weight: int) -> int:
    cnt = 0
    for mask in range(64):
        x = [(mask >> i) & 1 for i in range(6)]
        if sum(x) != target_weight:
            continue
        ok = True
        for j in range(3):
            if (x[j] ^ x[3 + j] ^ x[3 + ((j + 1) % 3)]) != syndrome[j]:
                ok = False
                break
        if ok:
            cnt += 1
    return cnt


# ============================================================================
# 8. Complete Live Verification Suite
# ============================================================================

def run_all_tests():
    t0 = time.time()
    print("=" * 78)
    print("LIVE EXECUTABLE VERIFICATION OF OPENAI [378] THEOREM D.1 (p = 2 AND p = 5)")
    print("=" * 78)

    # Precompute irreducible polynomials
    f2_8 = find_irreducible_poly(2, 8)    # 2^8 = 256 residue lifts
    f3_5 = find_irreducible_poly(3, 5)    # 3^5 = 243 residue lifts
    f5_4 = find_irreducible_poly(5, 4)    # 5^4 = 625 residue lifts
    print(f"[Setup] Irreducible mod 2 (deg 8): f = {f2_8} (256 residue lifts)", flush=True)
    print(f"[Setup] Irreducible mod 3 (deg 5): f = {f3_5} (243 residue lifts)", flush=True)
    print(f"[Setup] Irreducible mod 5 (deg 4): f = {f5_4} (625 residue lifts)", flush=True)

    # Build bipartite-asymmetric p = 3 (k = 3/2) and p = 5 (k = 5/2 and k = 3) exact packet schemes
    scheme_p3_r4 = build_asym_p_packet_scheme(p=3, q=2, m=2, t_dim=3, seed=42)
    scheme_p5_r4 = build_asym_p_packet_scheme(p=5, q=2, m=2, t_dim=5, seed=42)
    scheme_p5_r2 = build_asym_p_packet_scheme(p=5, q=2, m=1, t_dim=3, seed=42)
    print(f"[Setup] p=3 bipartite-asymmetric packet scheme (k=3/2, q=2, r=4): VERIFIED ALL-3-SLOT BIJECTION", flush=True)
    print(f"[Setup] p=5 bipartite-asymmetric packet scheme (k=5/2, q=2, r=4): VERIFIED ALL-5-SLOT BIJECTION", flush=True)
    print(f"[Setup] p=5 bipartite-asymmetric packet scheme (k=3,   q=2, r=2): VERIFIED ALL-5-SLOT BIJECTION", flush=True)

    # ------------------------------------------------------------------
    # SUITE 1: Exact M-Matrix Valuation Identity (Lemma D.5 vs PadicPrimeOptimum.lean)
    # ------------------------------------------------------------------
    print("\n--- SUITE 1: Exact v_p(E_t(0)) vs M_p_finite (Lemma D.5 & PadicPrimeOptimum.lean) ---")
    for p, m_exp, u in [(2, 4, 3), (2, 5, 4), (5, 3, 2), (5, 4, 3)]:
        S = grid_S(p, p ** m_exp)
        q_levels = [10 * (u - i) for i in range(u)]
        q_map = {t: (q_levels[v_p(t, p)] if t != 0 and v_p(t, p) < u else 0) for t in S}
        for i in range(u):
            # Pick a representative t with v_p(t) = i
            t_rep = next(t for t in S if t != 0 and v_p(t, p) == i)
            ev = exact_Et_valuation(S, q_map, t_rep, p)
            # Formula from M_p_finite: -v_p(E_t(0)) = p^{m_exp - i} * sum_{j=1}^{m_exp-1-i} ((p-1)*j / p^{j+1}) * (q(i) - q(i+j))
            # Check exact integer equality:
            pred = 0
            for j in range(1, m_exp - i):
                qi = q_levels[i]
                qij = q_levels[i + j] if i + j < u else 0
                pred += (p - 1) * (p ** (m_exp - 1 - i - j)) * j * (qij - qi)
            assert ev == pred, f"M_p_finite mismatch for p={p}, m={m_exp}, i={i}: {ev} != {pred}"
        print(f"  [PASS] p={p}, |S|={p}^{m_exp}, u={u}: exact v_p(E_t(0)) matches M_p_finite on all {u} levels")

    # ------------------------------------------------------------------
    # SUITE 2: Random Nonlinear Bipartite BTNs (Multi-edges, Isolated, ell=1 & ell=3, Depth-2, Multi-level a=2!)
    # ------------------------------------------------------------------
    print("\n--- SUITE 2: Random Nonlinear Bipartite BTNs (p=2 & p=5, ell=1 & ell=3, Depth-2, a=2 b>=1 modes) ---")

    # 2A: m = 12 random nonlinear BTN, ell = 1, BOTH p = 2 and p = 5
    for name, m_edges, ell_val, P0_2, P0_5, zp in [
        ("Random-10 (ell=1, multi-edges + isolated)", 10, 1, 14, 7, 0.50),
        ("Random-12 (ell=3, truncated ring V^3)",     12, 3, 14, 7, 0.72),
        ("Random-14 (ell=1, depth-1)",                14, 1, 16, 8, 0.78),
    ]:
        btn2 = build_random_nonlinear_btn(2, f2_8, ell_val, P0_2, 4, 4, m_edges, True, seed=100 + m_edges + ell_val, zero_prob=zp)
        bf2 = brute_force_contract(btn2)
        assert any(any(c != 0 for c in coord) for coord in bf2), f"{name} unexpectedly zero!"
        st2 = {}
        d1_2 = contract_thm_d1(btn2, max_depth=1, p_mode="p2_a1", r_groups=2, verify_identities=True, stats=st2)
        assert d1_2 == bf2, f"{name} p=2 mismatch!"
        assert all(all(c == 0 for c in coord[1:]) for coord in d1_2)

        btn5 = build_random_nonlinear_btn(5, f5_4, ell_val, P0_5, 4, 4, m_edges, True, seed=100 + m_edges + ell_val, zero_prob=zp)
        bf5 = brute_force_contract(btn5)
        st5 = {}
        d1_5 = contract_thm_d1(btn5, max_depth=1, p_mode="p5_tight_a1", r_groups=2, verify_identities=True, stats=st5)
        assert d1_5 == bf5, f"{name} p=5 mismatch!"
        assert all(all(c == 0 for c in coord[1:]) for coord in d1_5)
        z_str = [d1_2[k][0] for k in range(ell_val)]
        z_str5 = [d1_5[k][0] for k in range(ell_val)]
        print(
            f"  [PASS] {name}: Z_2={z_str} (deg<={st2['deg_F']}, max_p_t={st2['max_pt']}, betas<={st2['max_betas']}), "
            f"Z_5={z_str5} (deg<={st5['deg_F']}, max_p_t={st5['max_pt']}, betas<={st5['max_betas']})",
            flush=True,
        )

    # 2B: Depth-2 recursion test (testing canonical lifting of CREATED packet tensors across P0 < p_{t0} < p_{t1}!)
    btn2_d2 = build_random_nonlinear_btn(2, f2_8, 1, 8, 2, 2, 4, True, seed=777, zero_prob=0.35)
    bf2_d2 = brute_force_contract(btn2_d2)
    assert bf2_d2[0][0] != 0
    st2_d2 = {}
    d1_2_d2 = contract_thm_d1(btn2_d2, max_depth=2, leaf_edge_threshold=2, p_mode="p2_a1", r_groups=2, verify_identities=True, stats=st2_d2)
    assert d1_2_d2 == bf2_d2 and st2_d2["max_depth_reached"] == 2
    print(f"  [PASS] Depth-2 Recursion (p=2, m=4, canonical packet-tensor lifting): Z={d1_2_d2[0][0]}, max_depth={st2_d2['max_depth_reached']}, calls={st2_d2['calls']}", flush=True)

    btn5_d2 = build_random_nonlinear_btn(5, f5_4, 1, 4, 2, 2, 4, True, seed=778, zero_prob=0.35)
    bf5_d2 = brute_force_contract(btn5_d2)
    assert bf5_d2[0][0] != 0
    st5_d2 = {}
    d1_5_d2 = contract_thm_d1(btn5_d2, max_depth=2, leaf_edge_threshold=2, p_mode="p5_tight_a1", r_groups=2, verify_identities=True, stats=st5_d2)
    assert d1_5_d2 == bf5_d2 and st5_d2["max_depth_reached"] == 2
    print(f"  [PASS] Depth-2 Recursion (p=5, m=4, canonical packet-tensor lifting): Z={d1_5_d2[0][0]}, max_depth={st5_d2['max_depth_reached']}, calls={st5_d2['calls']}", flush=True)

    # 2C: Multi-level a = 2, u = 2, L = 4 (p = 2) exercising BOTH i = 0, 1 AND b >= 1 geometric-series modes!
    btn2_a2 = build_random_nonlinear_btn(2, f2_8, 1, 8, 3, 3, 6, False, seed=888, zero_prob=0.45)
    bf2_a2 = brute_force_contract(btn2_a2)
    assert bf2_a2[0][0] != 0
    st2_a2 = {}
    d1_2_a2 = contract_thm_d1(btn2_a2, max_depth=1, p_mode="p2_a2", r_groups=2, verify_identities=True, stats=st2_a2)
    assert d1_2_a2 == bf2_a2
    print(f"  [PASS] Multi-level p=2 (a=2, L=4, |S|=8, u=2, b>=1 modes, Eq D.12 & D.16 checked): Z={d1_2_a2[0][0]}, deg<={st2_a2['deg_F']}, betas<={st2_a2['max_betas']}", flush=True)

    # 2D: Full Bipartite-Asymmetric p = 5, a = 2, L = 10, |S| = 25, u = 2 (ALL 4 nonzero residues mod 5 + b >= 1 modes!)
    btn5_a2 = build_random_nonlinear_btn(5, f5_4, 1, 4, 2, 2, 5, False, seed=999, zero_prob=0.45)
    bf5_a2 = brute_force_contract(btn5_a2)
    assert bf5_a2[0][0] != 0
    st5_a2 = {}
    d1_5_a2 = contract_thm_d1(
        btn5_a2, max_depth=1, p_mode="p5_asym_a2", asym_scheme=scheme_p5_r2, verify_identities=True, stats=st5_a2
    )
    assert d1_5_a2 == bf5_a2
    print(f"  [PASS] Full Bipartite-Asymmetric p=5 (|S|=25, L=10, u=2, ALL 4 residues + b>=1 modes, Eq D.12 & D.16 checked): Z={d1_5_a2[0][0]}, deg<={st5_a2['deg_F']}, betas<={st5_a2['max_betas']}", flush=True)

    # Also test k = 5/2 (q=2, r=4, m=2, t=5) exact all-slot bijection scheme on a live p = 5 contraction!
    btn5_k25 = build_random_nonlinear_btn(5, f5_4, 1, 4, 2, 2, 4, False, seed=1001, zero_prob=0.45)
    bf5_k25 = brute_force_contract(btn5_k25)
    assert bf5_k25[0][0] != 0
    st5_k25 = {}
    d1_5_k25 = contract_thm_d1(
        btn5_k25, max_depth=1, p_mode="p5_asym_a1_full", asym_scheme=scheme_p5_r4, verify_identities=True, stats=st5_k25
    )
    assert d1_5_k25 == bf5_k25
    print(f"  [PASS] Optimal k=5/2 Bipartite-Asymmetric p=5 (r=4, |S|=25, L=5, ALL 4 residues checked): Z={d1_5_k25[0][0]}, deg<={st5_k25['deg_F']}, betas<={st5_k25['max_betas']}", flush=True)

    # Also test Gamma's NEW RECORD exact-#BTN ring Z_(3) (p=3, eta=2, |S|=6, L=3, alpha=9, k*(3)=3/2)!
    btn3_eta2 = build_random_nonlinear_btn(3, f3_5, 1, 5, 2, 2, 5, True, seed=1002, zero_prob=0.45)
    bf3_eta2 = brute_force_contract(btn3_eta2)
    assert bf3_eta2[0][0] != 0
    st3_eta2 = {}
    d1_3_eta2 = contract_thm_d1(
        btn3_eta2, max_depth=1, p_mode="p3_eta2_a1", asym_scheme=scheme_p3_r4, verify_identities=True, stats=st3_eta2
    )
    assert d1_3_eta2 == bf3_eta2
    print(f"  [PASS] NEW RECORD Z_(3) eta=2 Bipartite-Asymmetric (p=3, |S|=6, L=3, alpha=9, k*=3/2, Eq D.12 & D.16 checked): Z={d1_3_eta2[0][0]}, deg<={st3_eta2['deg_F']}, betas<={st3_eta2['max_betas']}", flush=True)

    # ------------------------------------------------------------------
    # SUITE 3: Genuine Parsimonious Bit-Level Factoring BTNs (N = 15, 21, 35, 9, 17)
    # ------------------------------------------------------------------
    print("\n--- SUITE 3: Genuine 14-Edge Parsimonious Integer Factoring BTNs (N = 15, 21, 35, 9, 17) ---", flush=True)
    for N, expected_div_pairs in [(15, 2), (21, 2), (35, 2), (9, 1), (17, 0)]:
        btn2 = build_factoring_btn(N, 2, f2_8, P0=8)
        bf2 = brute_force_contract(btn2)[0][0]
        assert bf2 == expected_div_pairs
        st2 = {}
        z2 = contract_thm_d1(btn2, max_depth=1, p_mode="p2_a1", r_groups=2, verify_identities=True, stats=st2)[0][0]
        assert z2 == expected_div_pairs

        btn5 = build_factoring_btn(N, 5, f5_4, P0=4)
        bf5 = brute_force_contract(btn5)[0][0]
        assert bf5 == expected_div_pairs
        st5 = {}
        z5 = contract_thm_d1(btn5, max_depth=1, p_mode="p5_tight_a1", r_groups=2, verify_identities=True, stats=st5)[0][0]
        assert z5 == expected_div_pairs
        print(
            f"  [PASS] Factoring N={N:2d} (14 edges): brute={expected_div_pairs}, "
            f"ThmD1(p=2)={z2} (deg<={st2['deg_F']}), ThmD1(p=5)={z5} (deg<={st5['deg_F']})",
            flush=True,
        )

    # ------------------------------------------------------------------
    # SUITE 4: Genuine 13-Edge (2, 1)-QCSD Parity-Check + Weight BTNs
    # ------------------------------------------------------------------
    print("\n--- SUITE 4: Genuine 13-Edge (2, 1)-QCSD Parity-Check + Hamming-Weight BTNs ---", flush=True)
    for syn, wt in [((1, 0, 1), 2), ((1, 1, 0), 3), ((0, 0, 0), 3), ((1, 1, 1), 2)]:
        expected = exact_qcsd_count(syn, wt)
        btn2 = build_qcsd_btn(syn, wt, 2, f2_8, P0=8)
        bf2 = brute_force_contract(btn2)[0][0]
        assert bf2 == expected
        st2 = {}
        z2 = contract_thm_d1(btn2, max_depth=1, p_mode="p2_a1", r_groups=2, verify_identities=True, stats=st2)[0][0]
        assert z2 == expected

        btn5 = build_qcsd_btn(syn, wt, 5, f5_4, P0=4)
        bf5 = brute_force_contract(btn5)[0][0]
        assert bf5 == expected
        st5 = {}
        z5 = contract_thm_d1(btn5, max_depth=1, p_mode="p5_tight_a1", r_groups=2, verify_identities=True, stats=st5)[0][0]
        assert z5 == expected
        print(
            f"  [PASS] (2,1)-QCSD syn={syn}, wt={wt} (13 edges): exact={expected}, "
            f"ThmD1(p=2)={z2} (deg<={st2['deg_F']}), ThmD1(p=5)={z5} (deg<={st5['deg_F']})",
            flush=True,
        )

    elapsed = time.time() - t0
    print("\n" + "=" * 78)
    print(f"ALL TESTS PASSED WITH 0 DISCREPANCIES in {elapsed:.2f}s!")
    print("=" * 78)


if __name__ == "__main__":
    run_all_tests()
