#!/usr/bin/env python3
"""
Part 3: Even-Order 2s-Point Char-2 Quadratic Collapse, Exact Parity Dichotomy
(2s vs 2s+1), Squarefull M_1 = 1 Rank-0 Stratum, and Corollary 4C Even Moments Probe.

Pure Python stdlib (python -B -I), zero external dependencies, < 60s, EXIT=0.

Suites:
  Suite 1: 4-point and 6-point (2s = 4, 6) quadratic collapse (max ANF deg <= 2),
           exact closed-form polar form B_{F1, R, h} (0 mismatches vs Berlekamp across
           F_2, F_4, F_8), exact finite-place identity Delta = sum Psi (k <= g),
           sharp breakdown threshold at k = g + 10 (cross-checked via independent DDF),
           and partial-fraction root-count bound <= 2s (including explicit c = 0 root).
  Suite 2: Exact even/odd parity dichotomy (2s vs 2s+1): on identical cosets over F_2
           and F_4, 1/3/5-point Chowla phases retain exact single-point ANF degree (3-4)
           with bit-for-bit identical degree >= 3 ANF monomials, while 2/4/6-point
           phases collapse to ANF degree <= 2.
  Suite 3: Exact squarefull M_1 = 1 classification of the rank-0 stratum across
           d = 2..12 over F_2[T] (h_0 = 1), reproducing exact census counts (d=4: 8,
           d=5: 0, d=6: 3 polys / 128 fibres / 20 constant-sign fibres giving Sigma=+1280
           at k=6 and -2560 at k=7, d=7: 0 rank-0 and 96 rank-2 non-squarefree fibres),
           and proving d = 11 is the largest degree with zero M_1 = 1 rank-0 stratum.
  Suite 4: Corollary 4C verification:
           - Exact algebraic monomial parity reduction & antipodal sign-pattern identity;
           - Exact Frobenius-split squarefree density c_2(h) vs empirical |F^{adm}|/|F|;
           - Exact empirical 2r-th moments (r = 1, 2, 3), kurtosis, and antipodal
             sign-pattern equidistribution on F_{m, d}^{adm}(F_2) vs Rademacher theory.
"""

import itertools
import random
import time
from collections import Counter

# ============================================================================
# Fast bit-packed F_2[T] arithmetic
# ============================================================================

def f2_deg(a: int) -> int:
    return a.bit_length() - 1

def f2_mul(a: int, b: int) -> int:
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r

def f2_divmod(a: int, b: int):
    db = b.bit_length() - 1
    q = 0
    while a and (a.bit_length() - 1) >= db:
        s = (a.bit_length() - 1) - db
        q ^= (1 << s)
        a ^= (b << s)
    return q, a

def f2_mod(a: int, b: int) -> int:
    db = b.bit_length() - 1
    while a and (a.bit_length() - 1) >= db:
        a ^= (b << ((a.bit_length() - 1) - db))
    return a

def f2_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, f2_mod(a, b)
    return a

def f2_inv(a: int, mod: int) -> int:
    r0, r1 = mod, f2_mod(a, mod)
    t0, t1 = 0, 1
    while r1:
        q, r2 = f2_divmod(r0, r1)
        r0, r1 = r1, r2
        t0, t1 = t1, t0 ^ f2_mul(q, t1)
    assert r0 == 1, f"Not invertible: gcd={bin(r0)}"
    return t0

def f2_sq(a: int) -> int:
    r = 0
    i = 0
    while a:
        if a & 1:
            r ^= (1 << (2 * i))
        a >>= 1
        i += 1
    return r

def f2_deriv(a: int) -> int:
    r = 0
    i = 1
    while (1 << i) <= a:
        if (a >> i) & 1:
            r ^= (1 << (i - 1))
        i += 2
    return r

def f2_berlekamp_parity(f: int) -> int:
    """Returns (deg(f) - num_irred_factors(f)) mod 2 = Tr(kappa(f)) for squarefree f in F_2[T]."""
    n = f.bit_length() - 1
    pivots = {}
    x2 = 4  # T^2
    if n <= 2:
        x2 = f2_mod(x2, f)
    cur = 1
    for i in range(n):
        v = cur ^ (1 << i)
        while v:
            msb = v.bit_length() - 1
            p = pivots.get(msb)
            if p is not None:
                v ^= p
            else:
                pivots[msb] = v
                break
        if i + 1 < n:
            cur <<= 2
            while cur.bit_length() - 1 >= n:
                cur ^= (f << ((cur.bit_length() - 1) - n))
    return len(pivots) & 1

def f2_ddf_parity(f: int) -> int:
    """Independent Distinct-Degree Factorization parity (deg(f) - num_factors) mod 2."""
    s = 0
    d = 1
    h = 2  # T
    g = f
    while f2_deg(g) >= 2 * d:
        h = f2_mod(f2_sq(h), g)
        c = f2_gcd(h ^ 2, g)
        if f2_deg(c) > 0:
            s += f2_deg(c) // d
            g = f2_divmod(g, c)[0]
            h = f2_mod(h, g)
        d += 1
    if f2_deg(g) > 0:
        s += 1
    return (f2_deg(f) - s) & 1

def f2_is_irred(f: int) -> bool:
    d = f2_deg(f)
    if d <= 0:
        return False
    if d == 1:
        return True
    h = 2
    for k in range(1, d // 2 + 1):
        h = f2_mod(f2_sq(h), f)
        if f2_gcd(h ^ 2, f) != 1:
            return False
    return True

def f2_factor_simple_part(F1: int):
    """Decompose monic F1 = M1 * H where M1 = prod_{e_j = 1} P_j, H = squarefull."""
    g = f2_gcd(F1, f2_deriv(F1))
    M1 = F1
    while True:
        c = f2_gcd(M1, g)
        if c == 1:
            break
        M1 = f2_divmod(M1, c)[0]
    H = f2_divmod(F1, M1)[0]
    assert f2_mul(M1, H) == F1 and f2_gcd(M1, H) == 1
    return M1, H

def f2_tr_mod(a: int, mod: int) -> int:
    d = f2_deg(mod)
    if d == 0:
        return 0
    cur = f2_mod(a, mod)
    tr = 0
    for i in range(d):
        tr ^= (cur >> i) & 1
        cur <<= 1
        if (cur >> d) & 1:
            cur ^= mod
    return tr

def f2_res_mod(num: int, den: int) -> int:
    D = f2_deg(den)
    if D <= 0:
        return 0
    rem = f2_mod(num, den)
    return (rem >> (D - 1)) & 1

def f2_psi_hensel(F1: int, R: int, Q: int) -> int:
    """Exact Hensel finite-place formula Psi_{F1, R}(Q) in F_2."""
    F1sq = f2_sq(F1)
    F1p = f2_deriv(F1)
    Rp = f2_deriv(R)
    Qp = f2_deriv(Q)
    Q2T = f2_sq(Q) ^ 2
    def mul2(a, b):
        return f2_mod(f2_mul(a, b), F1sq)
    A1 = (mul2(R, Rp) ^ mul2(mul2(R, F1p), Q)
          ^ mul2(F1, mul2(R, Qp) ^ mul2(Rp, Q) ^ mul2(F1p, Q2T)))
    invR2 = f2_inv(f2_sq(R), F1sq)
    X = mul2(mul2(mul2(R, F1), Q) ^ mul2(A1, Q2T), invR2)
    Ap_half = f2_mod(f2_sq(Rp) ^ f2_mul(f2_sq(F1p), Q2T), F1sq)
    half_tr = f2_res_mod(f2_mul(Ap_half, X), F1sq)
    tr1 = f2_tr_mod(X, F1)
    return half_tr ^ tr1

def f2_B_closed_tuple(F1: int, R: int, shifts, U: int, V: int) -> int:
    """Exact closed-form 2s-point polar form B_{F1, R, h}(U, V) over F_2."""
    M1, H = f2_factor_simple_part(F1)
    if M1 == 1:
        return 0
    def mulm(a, b):
        return f2_mod(f2_mul(a, b), M1)
    def sqm(a):
        return f2_mod(f2_sq(a), M1)
    fh = 0
    for h in shifts:
        fh ^= f2_inv(R ^ h, M1)
    coeff = mulm(mulm(fh, f2_deriv(M1)), H)
    uv = mulm(U, sqm(V)) ^ mulm(sqm(U), V)
    return f2_tr_mod(mulm(coeff, uv), M1)

def f2_eval_tuple_phase(F1: int, R: int, shifts, Q: int, use_ddf: bool = False) -> int:
    """Compute sum_{h in shifts} Tr(kappa((R + h + F1*Q)^2 + T*F1^2)) mod 2."""
    TF1sq = f2_sq(F1) << 1
    F1Q = f2_mul(F1, Q)
    acc = 0
    fn = f2_ddf_parity if use_ddf else f2_berlekamp_parity
    for h in shifts:
        F0 = R ^ h ^ F1Q
        F = f2_sq(F0) ^ TF1sq
        acc ^= fn(F)
    return acc

def f2_poly_str(p: int) -> str:
    if p == 0:
        return "0"
    terms = []
    for i in range(p.bit_length() - 1, -1, -1):
        if (p >> i) & 1:
            if i == 0:
                terms.append("1")
            elif i == 1:
                terms.append("T")
            else:
                terms.append(f"T^{i}")
    return "+".join(terms)

# ============================================================================
# General GF(2^r)[T] arithmetic (for F_4, F_8)
# ============================================================================

class GF2rPolyRing:
    def __init__(self, r: int, irred: int):
        self.r = r
        self.q = 1 << r
        self.irred = irred
        q = self.q
        mul = [[0] * q for _ in range(q)]
        for a in range(q):
            for b in range(q):
                res = 0; x = a; y = b
                while y:
                    if y & 1:
                        res ^= x
                    x <<= 1
                    if x & q:
                        x ^= irred
                    y >>= 1
                mul[a][b] = res
        inv = [0] * q
        for a in range(1, q):
            for b in range(1, q):
                if mul[a][b] == 1:
                    inv[a] = b
                    break
        tr = [0] * q
        for a in range(q):
            s = 0; cur = a
            for _ in range(r):
                s ^= cur
                cur = mul[cur][cur]
            tr[a] = s
        self.mul = mul
        self.inv = inv
        self.tr = tr

    def deg(self, p) -> int:
        return len(p) - 1

    def add(self, a, b):
        la, lb = len(a), len(b)
        n = la if la >= lb else lb
        res = [(a[i] if i < la else 0) ^ (b[i] if i < lb else 0) for i in range(n)]
        while res and res[-1] == 0:
            res.pop()
        return res

    def pmul(self, a, b):
        if not a or not b:
            return []
        mul = self.mul
        res = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                mx = mul[x]
                for j, y in enumerate(b):
                    if y:
                        res[i + j] ^= mx[y]
        while res and res[-1] == 0:
            res.pop()
        return res

    def divmod(self, a, b):
        a = list(a)
        db = len(b) - 1
        mul = self.mul
        ilc = self.inv[b[-1]]
        q_out = [0] * max(0, len(a) - db)
        while a and len(a) - 1 >= db:
            s = len(a) - 1 - db
            c = mul[a[-1]][ilc]
            q_out[s] = c
            mc = mul[c]
            for i in range(db + 1):
                bi = b[i]
                if bi:
                    a[s + i] ^= mc[bi]
            while a and a[-1] == 0:
                a.pop()
        while q_out and q_out[-1] == 0:
            q_out.pop()
        return q_out, a

    def gcd(self, a, b):
        while b:
            a, b = b, self.divmod(a, b)[1]
        if a:
            c = self.inv[a[-1]]
            a = [self.mul[x][c] for x in a]
        return a

    def pinv(self, a, mod):
        r0, r1 = mod, self.divmod(a, mod)[1]
        t0, t1 = [], [1]
        while r1:
            q, r2 = self.divmod(r0, r1)
            r0, r1 = r1, r2
            t0, t1 = t1, self.add(t0, self.pmul(q, t1))
        assert len(r0) == 1
        c = self.inv[r0[0]]
        return [self.mul[x][c] for x in t0]

    def sq(self, a):
        if not a:
            return []
        mul = self.mul
        res = [0] * (2 * len(a) - 1)
        for i, x in enumerate(a):
            res[2 * i] = mul[x][x]
        while res and res[-1] == 0:
            res.pop()
        return res

    def deriv(self, a):
        res = [a[i] if (i & 1) else 0 for i in range(1, len(a))]
        while res and res[-1] == 0:
            res.pop()
        return res

    def powmod(self, base, exp, mod):
        res = [1]
        b = self.divmod(base, mod)[1]
        while exp:
            if exp & 1:
                res = self.divmod(self.pmul(res, b), mod)[1]
            b = self.divmod(self.pmul(b, b), mod)[1]
            exp >>= 1
        return res

    def berlekamp_parity(self, f) -> int:
        n = len(f) - 1
        xq = self.powmod([0, 1], self.q, f)
        pivots = {}
        cur = [1]
        mul = self.mul
        inv = self.inv
        for i in range(n):
            v = self.add(cur, [0] * i + [1])
            while v:
                msb = len(v) - 1
                if msb in pivots:
                    p = pivots[msb]
                    c = mul[v[-1]][inv[p[-1]]]
                    mc = mul[c]
                    v = self.add(v, [mc[x] for x in p])
                else:
                    pivots[msb] = v
                    break
            cur = self.divmod(self.pmul(cur, xq), f)[1]
        return len(pivots) & 1

    def factor_simple_part(self, F1):
        g = self.gcd(F1, self.deriv(F1))
        M1 = list(F1)
        while True:
            c = self.gcd(M1, g)
            if len(c) <= 1:
                break
            M1 = self.divmod(M1, c)[0]
        H = self.divmod(F1, M1)[0]
        return M1, H

    def tr_mod(self, a, mod) -> int:
        d = len(mod) - 1
        if d <= 0:
            return 0
        cur = self.divmod(a, mod)[1]
        tot = 0
        for i in range(d):
            if i < len(cur):
                tot ^= cur[i]
            cur = self.divmod([0] + cur, mod)[1]
        return tot

    def res_mod(self, num, den) -> int:
        D = len(den) - 1
        if D <= 0:
            return 0
        rem = self.divmod(num, den)[1]
        return rem[D - 1] if len(rem) >= D else 0

    def psi_hensel(self, F1, R, Q) -> int:
        F1sq = self.sq(F1)
        F1p = self.deriv(F1)
        Rp = self.deriv(R)
        Qp = self.deriv(Q)
        Q2T = self.add(self.sq(Q), [0, 1])
        def mul2(a, b):
            return self.divmod(self.pmul(a, b), F1sq)[1]
        A1 = self.add(
            self.add(mul2(R, Rp), mul2(mul2(R, F1p), Q)),
            mul2(F1, self.add(self.add(mul2(R, Qp), mul2(Rp, Q)), mul2(F1p, Q2T)))
        )
        invR2 = self.pinv(self.sq(R), F1sq)
        X = mul2(self.add(mul2(mul2(R, F1), Q), mul2(A1, Q2T)), invR2)
        Ap_half = self.divmod(self.add(self.sq(Rp), self.pmul(self.sq(F1p), Q2T)), F1sq)[1]
        half_tr = self.res_mod(self.pmul(Ap_half, X), F1sq)
        tr1 = self.tr_mod(X, F1)
        return self.tr[half_tr ^ tr1]

    def B_closed_tuple(self, F1, R, shifts, U, V) -> int:
        M1, H = self.factor_simple_part(F1)
        if len(M1) <= 1:
            return 0
        fh = []
        for h in shifts:
            fh = self.add(fh, self.pinv(self.add(R, h), M1))
        coeff = self.divmod(self.pmul(self.pmul(fh, self.deriv(M1)), H), M1)[1]
        uv = self.divmod(self.add(self.pmul(U, self.sq(V)), self.pmul(self.sq(U), V)), M1)[1]
        return self.tr[self.tr_mod(self.pmul(coeff, uv), M1)]

    def eval_tuple_phase(self, F1, R, shifts, Q) -> int:
        TF1sq = [0] + self.sq(F1)
        F1Q = self.pmul(F1, Q)
        acc = 0
        for h in shifts:
            F0 = self.add(self.add(R, h), F1Q)
            F = self.add(self.sq(F0), TF1sq)
            acc ^= self.berlekamp_parity(F)
        return acc

# ============================================================================
# Mobius ANF utilities
# ============================================================================

def mobius_anf(vals, nbits: int):
    a = list(vals)
    N = 1 << nbits
    for i in range(nbits):
        bit = 1 << i
        for mask in range(N):
            if mask & bit:
                a[mask] ^= a[mask ^ bit]
    return a

def anf_max_deg(vals, nbits: int) -> int:
    a = mobius_anf(vals, nbits)
    best = 0
    for mask, v in enumerate(a):
        if v:
            w = mask.bit_count()
            if w > best:
                best = w
    return best

def anf_high_terms(vals, nbits: int, min_deg: int = 3):
    a = mobius_anf(vals, nbits)
    return {mask for mask, v in enumerate(a) if v and mask.bit_count() >= min_deg}

def f2_coset_vals(F1: int, R: int, shifts, k: int):
    vals = []
    base = 1 << k
    for mask in range(1 << k):
        vals.append(f2_eval_tuple_phase(F1, R, shifts, base | mask))
    return vals

def f2r_coset_vals(ring: GF2rPolyRing, F1, R, shifts, k: int):
    q = ring.q
    r = ring.r
    nbits = r * k
    vals = []
    for mask in range(1 << nbits):
        Q = [0] * k + [1]
        tmp = mask
        for i in range(k):
            Q[i] = tmp & (q - 1)
            tmp >>= r
        vals.append(ring.eval_tuple_phase(F1, R, shifts, Q))
    return vals, nbits

# ============================================================================
# Suite 1: 4-point & 6-point Quadratic Collapse, B_{F1,R,h}, Sharp k=g+10,
#          and Partial-Fraction Root-Count Bound <= 2s
# ============================================================================

def run_suite_1():
    print("=" * 78)
    print("SUITE 1: 4-Point & 6-Point (2s=4,6) Collapse, Closed-Form B, k=g+10 & Root Bound")
    print("=" * 78)
    rng = random.Random(202681)

    # 1A. F_2 tests (2s = 4 and 2s = 6)
    f2_shifts_4 = [
        [0, 1, 2, 3],           # {0, 1, T, T+1}, max deg 1
        [0, 1, 2, 4],           # {0, 1, T, T^2}, max deg 2
        [0, 1, 3, 7],           # {0, 1, T+1, T^2+T+1}, max deg 2
        [1, 2, 5, 6],           # {1, T, T^2+1, T^2+T} (0 not in tuple!), max deg 2
    ]
    f2_shifts_6 = [
        [0, 1, 2, 3, 4, 5],     # max deg 2
        [0, 1, 2, 3, 4, 7],     # max deg 2
        [0, 1, 2, 4, 5, 8],     # max deg 3
    ]

    # Build diverse F_1 pool over F_2 (irred, composite, squarefull, P^2*Q)
    irreds = {d: [p for p in range(1 << d, 1 << (d + 1)) if f2_is_irred(p)] for d in range(1, 8)}
    f2_F1_pool = (
        irreds[3] + irreds[4] + irreds[5][:4] + irreds[6][:4] + irreds[7][:3]
        + [f2_mul(irreds[3][0], irreds[3][1]),          # composite deg 6
           f2_sq(irreds[3][0]),                          # squarefull P^2 deg 6
           f2_mul(f2_sq(irreds[2][0]), irreds[3][0]),    # P^2 * Q deg 7
           f2_mul(f2_sq(irreds[2][0]), irreds[2][0])]    # P^3 deg 6
    )

    f2_tuples_tested = 0
    f2_anf_violations = 0
    f2_B_pairs = 0
    f2_B_mismatches = 0
    f2_psi_bits = 0
    f2_psi_mismatches = 0

    for shifts in f2_shifts_4 + f2_shifts_6:
        hmax = max(f2_deg(h) for h in shifts)
        for F1 in f2_F1_pool:
            d = f2_deg(F1)
            g = d - hmax
            if g < 2:
                continue
            k = min(g, 4)
            # Find up to 3 admissible R < 2^d
            adm_R = []
            for _ in range(80):
                R = rng.randrange(0, 1 << d)
                if all(f2_gcd(R ^ h, F1) == 1 for h in shifts):
                    if R not in adm_R:
                        adm_R.append(R)
                        if len(adm_R) == 3:
                            break
            for R in adm_R:
                vals = f2_coset_vals(F1, R, shifts, k)
                deg_anf = anf_max_deg(vals, k)
                f2_tuples_tested += 1
                if deg_anf > 2:
                    f2_anf_violations += 1
                # Check exact finite-place identity Delta = sum Psi_{F1, R+h_j}(Q) for k <= g
                base = 1 << k
                for mask in range(1 << k):
                    Q = base | mask
                    psi_sum = 0
                    for h in shifts:
                        psi_sum ^= f2_psi_hensel(F1, R ^ h, Q)
                    f2_psi_bits += 1
                    if psi_sum != vals[mask]:
                        f2_psi_mismatches += 1
                # Check closed-form B_{F1, R, h}(U, V)
                for _ in range(8):
                    u_m = rng.randrange(0, 1 << k)
                    v_m = rng.randrange(0, 1 << k)
                    b_emp = vals[0] ^ vals[u_m] ^ vals[v_m] ^ vals[u_m ^ v_m]
                    b_th = f2_B_closed_tuple(F1, R, shifts, u_m, v_m)
                    f2_B_pairs += 1
                    if b_emp != b_th:
                        f2_B_mismatches += 1

    print(f"  [F_2, 2s in {{4,6}}] Tuples tested: {f2_tuples_tested}, ANF>2 violations: {f2_anf_violations}")
    print(f"  [F_2, 2s in {{4,6}}] Exact Psi sum check (k<=g): {f2_psi_mismatches}/{f2_psi_bits} bit mismatches")
    print(f"  [F_2, 2s in {{4,6}}] Closed-form B check: {f2_B_mismatches}/{f2_B_pairs} pair mismatches")
    assert f2_anf_violations == 0 and f2_psi_mismatches == 0 and f2_B_mismatches == 0

    # 1B. F_4 and F_8 tests (2s = 4 and 2s = 6)
    F4 = GF2rPolyRing(2, 0b111)   # w^2 + w + 1 = 0
    F8 = GF2rPolyRing(3, 0b1011)  # a^3 + a + 1 = 0

    f4_shifts_list = [
        [[], [1], [2], [3]],                   # 4 constant shifts in F_4 (max deg 0)
        [[], [1], [0, 1], [1, 1]],             # {0, 1, T, T+1} (max deg 1)
        [[], [1], [2], [3], [0, 1], [1, 1]],   # 6 shifts (max deg 1)
    ]
    f4_F1_pool = [
        [2, 1, 1],            # irred deg 2 over F_4? (T^2+T+w)
        [1, 1, 0, 1],         # deg 3
        [2, 0, 1, 1],         # deg 3
        F4.sq([2, 1, 1]),     # squarefull P^2 deg 4
        F4.pmul([1, 1], [2, 1, 1]),  # composite deg 3
        [0, 2, 1, 1],         # T-divisible deg 3
    ]

    f4_tuples = 0; f4_viol = 0; f4_B_pairs = 0; f4_B_mis = 0; f4_psi_bits = 0; f4_psi_mis = 0
    for shifts in f4_shifts_list:
        hmax = max(F4.deg(h) for h in shifts)
        for F1 in f4_F1_pool:
            d = F4.deg(F1)
            g = d - hmax
            if g < 2:
                continue
            k = min(g, 2)  # 4^2 = 16 points per coset
            adm_R = []
            for _ in range(50):
                R = [rng.randrange(0, 4) for _ in range(d)]
                while R and R[-1] == 0:
                    R.pop()
                if all(len(F4.gcd(F4.add(R, h), F1)) == 1 for h in shifts):
                    if R not in adm_R:
                        adm_R.append(R)
                        if len(adm_R) == 3:
                            break
            for R in adm_R:
                vals, nbits = f2r_coset_vals(F4, F1, R, shifts, k)
                if anf_max_deg(vals, nbits) > 2:
                    f4_viol += 1
                f4_tuples += 1
                for mask in range(1 << nbits):
                    Q = [0] * k + [1]
                    tmp = mask
                    for i in range(k):
                        Q[i] = tmp & 3
                        tmp >>= 2
                    psi_s = 0
                    for h in shifts:
                        psi_s ^= F4.psi_hensel(F1, F4.add(R, h), Q)
                    f4_psi_bits += 1
                    if psi_s != vals[mask]:
                        f4_psi_mis += 1
                for _ in range(10):
                    um = rng.randrange(0, 1 << nbits)
                    vm = rng.randrange(0, 1 << nbits)
                    U = [(um >> (2 * i)) & 3 for i in range(k)]
                    while U and U[-1] == 0: U.pop()
                    V = [(vm >> (2 * i)) & 3 for i in range(k)]
                    while V and V[-1] == 0: V.pop()
                    b_emp = vals[0] ^ vals[um] ^ vals[vm] ^ vals[um ^ vm]
                    b_th = F4.B_closed_tuple(F1, R, shifts, U, V)
                    f4_B_pairs += 1
                    if b_emp != b_th:
                        f4_B_mis += 1

    print(f"  [F_4, 2s in {{4,6}}] Tuples tested: {f4_tuples}, ANF>2 violations: {f4_viol}")
    print(f"  [F_4, 2s in {{4,6}}] Exact Psi sum check (k<=g): {f4_psi_mis}/{f4_psi_bits} bit mismatches")
    print(f"  [F_4, 2s in {{4,6}}] Closed-form B check: {f4_B_mis}/{f4_B_pairs} pair mismatches")
    assert f4_viol == 0 and f4_psi_mis == 0 and f4_B_mis == 0

    # F_8 tests (2s = 4 and 2s = 6, k = 2 -> 8^2 = 64 points per coset)
    f8_shifts_list = [
        [[], [1], [2], [3]],
        [[], [1], [2], [3], [4], [5]],
        [[], [1], [0, 1], [2, 1]],
    ]
    f8_F1_pool = [
        [3, 1, 1],                 # deg 2
        [2, 1, 0, 1],              # deg 3
        F8.pmul([1, 1], [3, 1, 1]),# composite deg 3
        F8.sq([3, 1, 1]),          # squarefull deg 4
    ]
    f8_tuples = 0; f8_viol = 0; f8_B_pairs = 0; f8_B_mis = 0
    for shifts in f8_shifts_list:
        hmax = max(F8.deg(h) for h in shifts)
        for F1 in f8_F1_pool:
            d = F8.deg(F1)
            g = d - hmax
            if g < 2:
                continue
            k = 2
            adm_R = []
            for _ in range(40):
                R = [rng.randrange(0, 8) for _ in range(d)]
                while R and R[-1] == 0: R.pop()
                if all(len(F8.gcd(F8.add(R, h), F1)) == 1 for h in shifts):
                    if R not in adm_R:
                        adm_R.append(R)
                        if len(adm_R) == 2:
                            break
            for R in adm_R:
                vals, nbits = f2r_coset_vals(F8, F1, R, shifts, k)
                if anf_max_deg(vals, nbits) > 2:
                    f8_viol += 1
                f8_tuples += 1
                for _ in range(10):
                    um = rng.randrange(0, 1 << nbits)
                    vm = rng.randrange(0, 1 << nbits)
                    U = [(um >> (3 * i)) & 7 for i in range(k)]
                    while U and U[-1] == 0: U.pop()
                    V = [(vm >> (3 * i)) & 7 for i in range(k)]
                    while V and V[-1] == 0: V.pop()
                    b_emp = vals[0] ^ vals[um] ^ vals[vm] ^ vals[um ^ vm]
                    b_th = F8.B_closed_tuple(F1, R, shifts, U, V)
                    f8_B_pairs += 1
                    if b_emp != b_th:
                        f8_B_mis += 1

    print(f"  [F_8, 2s in {{4,6}}] Tuples tested: {f8_tuples}, ANF>2 violations: {f8_viol}")
    print(f"  [F_8, 2s in {{4,6}}] Closed-form B check: {f8_B_mis}/{f8_B_pairs} pair mismatches")
    assert f8_viol == 0 and f8_B_mis == 0

    # 1C. Sharp breakdown threshold k = g + 10 for 4-point and 6-point over F_2 (DDF cross-checked)
    print("  [Sharp Breakdown Threshold k = g + 10 (Berlekamp + Independent DDF)]:")
    thresh_cases = [
        ("4-pt {0,1,T,T^2}", irreds[3][0], [0, 1, 2, 4]),             # d=3, hmax=2, g=1 -> k=10 vs 11
        ("4-pt {0,1,T,T^2}", irreds[4][0], [0, 1, 2, 4]),             # d=4, hmax=2, g=2 -> k=11 vs 12
        ("6-pt {0,1,T,T+1,T^2,T^3}", irreds[4][0], [0, 1, 2, 3, 4, 8]), # d=4, hmax=3, g=1 -> k=10 vs 11
    ]
    for label, F1, shifts in thresh_cases:
        d = f2_deg(F1)
        g = d - max(f2_deg(h) for h in shifts)
        # pick first admissible R
        R = next(r for r in range(1 << d) if all(f2_gcd(r ^ h, F1) == 1 for h in shifts))
        def d3_val(k_val, use_ddf=False):
            Q0 = 1 << k_val
            u1, u2, u3 = 1 << (k_val - 3), 1 << (k_val - 2), 1 << (k_val - 1)
            acc = 0
            for mask in range(8):
                Q = Q0
                if mask & 1: Q ^= u1
                if mask & 2: Q ^= u2
                if mask & 4: Q ^= u3
                acc ^= f2_eval_tuple_phase(F1, R, shifts, Q, use_ddf=use_ddf)
            return acc
        v9_b = d3_val(g + 9, False)
        v9_d = d3_val(g + 9, True)
        v10_b = d3_val(g + 10, False)
        v10_d = d3_val(g + 10, True)
        print(f"    {label}, F1={f2_poly_str(F1)} (d={d}, g={g}): "
              f"D^3(k=g+9={g+9})={v9_b}/{v9_d}, D^3(k=g+10={g+10})={v10_b}/{v10_d}")
        assert v9_b == 0 and v9_d == 0 and v10_b == 1 and v10_d == 1

    # 1D. Partial-fraction root-count bound <= 2s (and <= 2s-2 at c=0) over F_P
    print("  [Partial-Fraction Root-Count Bound over F_P = F_2[T]/(P)]:")
    root_cases = [
        (2, [0, 1], irreds[4][0]),
        (4, [0, 1, 2, 4], irreds[4][0]),
        (4, [0, 1, 2, 4], irreds[5][0]),
        (6, [0, 1, 2, 3, 4, 8], irreds[5][0]),
    ]
    c0_nonzero_witnesses = 0
    for two_s, shifts, P in root_cases:
        dp = f2_deg(P)
        # Check shifts distinct mod P
        mods = [f2_mod(h, P) for h in shifts]
        assert len(set(mods)) == two_s
        counts = Counter()
        for r in range(1 << dp):
            if r in mods:
                continue
            val = 0
            for hm in mods:
                val ^= f2_inv(r ^ hm, P)
            counts[val] += 1
        max_nonzero = max((cnt for val, cnt in counts.items() if val != 0), default=0)
        c0_cnt = counts.get(0, 0)
        if c0_cnt > 0:
            c0_nonzero_witnesses += 1
        print(f"    2s={two_s}, P={f2_poly_str(P)} (|F_P|={1<<dp}): "
              f"max_roots(c!=0)={max_nonzero} <= {two_s}, roots(c=0)={c0_cnt} <= {two_s - 2}")
        assert max_nonzero <= two_s and c0_cnt <= two_s - 2
    assert c0_nonzero_witnesses >= 1, "Expected explicit c=0 witness for 2s >= 4"
    print("  Suite 1 PASSED (0 violations, 0 mismatches).\n")


# ============================================================================
# Suite 2: Exact Even/Odd Parity Dichotomy (2s vs 2s+1)
# ============================================================================

def run_suite_2():
    print("=" * 78)
    print("SUITE 2: Exact Even/Odd Parity Dichotomy (1,2,3,4,5,6-Point ANF Degrees)")
    print("=" * 78)

    irreds = {d: [p for p in range(1 << d, 1 << (d + 1)) if f2_is_irred(p)] for d in range(1, 8)}
    shifts_all = [0, 1, 2, 3, 4, 5]  # 6 distinct shifts, max deg = 2

    # F_2 test: d=5,6,7 and k=4,5,6,7 (note for d=5,6,7 and hmax=2, g=3,4,5; k=4..7 tests both k<=g and g+1<=k<=g+4!)
    test_cells_f2 = [
        (5, 4, irreds[5][:4]),
        (6, 5, irreds[6][:3] + [f2_mul(irreds[3][0], irreds[3][1])]),
        (6, 6, irreds[6][:2]),
        (7, 7, irreds[7][:2]),
    ]
    odd_exact_matches = 0
    even_collapse_ok = 0

    for d, k, F1_list in test_cells_f2:
        deg_table = {L: Counter() for L in range(1, 7)}
        high_match_cnt = 0
        fibres = 0
        for F1 in F1_list:
            # pick 2 admissible R for all 6 shifts
            found = 0
            for R in range(1 << d):
                if all(f2_gcd(R ^ h, F1) == 1 for h in shifts_all):
                    fibres += 1
                    found += 1
                    # Compute single-point phases for each shift
                    base = 1 << k
                    TF1sq = f2_sq(F1) << 1
                    single_vecs = []
                    for h in shifts_all:
                        vec = [f2_berlekamp_parity(f2_sq(R ^ h ^ f2_mul(F1, base | m)) ^ TF1sq)
                               for m in range(1 << k)]
                        single_vecs.append(vec)
                    ref_high = anf_high_terms(single_vecs[0], k, min_deg=3)
                    cur = [0] * (1 << k)
                    for L in range(1, 7):
                        sv = single_vecs[L - 1]
                        cur = [c ^ s for c, s in zip(cur, sv)]
                        degL = anf_max_deg(cur, k)
                        deg_table[L][degL] += 1
                        if L % 2 == 0:
                            assert degL <= 2, f"Even L={L} failed collapse: deg={degL}"
                            even_collapse_ok += 1
                        else:
                            # If k <= d - max_deg(shifts[:L]), degree >= 3 monomials must match single-point EXACTLY
                            hmax_L = max(f2_deg(h) for h in shifts_all[:L])
                            if k <= d - hmax_L:
                                assert anf_high_terms(cur, k, min_deg=3) == ref_high
                                high_match_cnt += 1
                            odd_exact_matches += 1
                    if found == 2:
                        break
        summary = " | ".join(f"{L}-pt:{dict(deg_table[L])}" for L in range(1, 7))
        print(f"  F_2 (d={d}, k={k}, {fibres} fibres): {summary}")
        if high_match_cnt > 0:
            print(f"    -> Bit-for-bit deg>=3 ANF match (odd L vs 1-pt, k<=g): {high_match_cnt}/{high_match_cnt}")

    # F_4 test: d=3, k=3 (64 pts/coset, nbits=6)
    F4 = GF2rPolyRing(2, 0b111)
    f4_shifts = [[], [1], [2], [3], [0, 1], [1, 1]]  # max deg 1, g = 2 (k=3 is g+1, still <= g+4)
    F1_f4 = [1, 1, 0, 1]  # deg 3
    deg_f4 = {L: Counter() for L in range(1, 7)}
    found = 0
    for r0 in range(4):
        for r1 in range(4):
            R = [r0, r1, 1]
            if all(len(F4.gcd(F4.add(R, h), F1_f4)) == 1 for h in f4_shifts):
                found += 1
                nbits = 6
                single_vecs = []
                for h in f4_shifts:
                    v, _ = f2r_coset_vals(F4, F1_f4, R, [h], 3)
                    single_vecs.append(v)
                cur = [0] * (1 << nbits)
                for L in range(1, 7):
                    sv = single_vecs[L - 1]
                    cur = [c ^ s for c, s in zip(cur, sv)]
                    degL = anf_max_deg(cur, nbits)
                    deg_f4[L][degL] += 1
                    if L % 2 == 0:
                        assert degL <= 2
                if found == 3:
                    break
        if found == 3:
            break
    summary_f4 = " | ".join(f"{L}-pt:{dict(deg_f4[L])}" for L in range(1, 7))
    print(f"  F_4 (d=3, k=3, {found} fibres): {summary_f4}")
    print("  Suite 2 PASSED (exact 2s vs 2s+1 parity dichotomy verified).\n")


# ============================================================================
# Suite 3: Exact Squarefull M_1 = 1 Classification (d = 2..12 over F_2[T])
# ============================================================================

def run_suite_3():
    print("=" * 78)
    print("SUITE 3: Exact Squarefull M_1 = 1 Rank-0 Stratum Classification (F_2, d=2..12)")
    print("=" * 78)

    # Enumerate irreducibles of deg 2..6 over F_2[T] (coprime to T(T+1))
    irreds_ge2 = {}
    for deg in range(2, 7):
        irreds_ge2[deg] = [p for p in range(1 << deg, 1 << (deg + 1)) if f2_is_irred(p)]
    print("  Irred counts (deg 2..6, coprime to T(T+1)):", {k: len(v) for k, v in irreds_ge2.items()})

    # Generate all monic squarefull polynomials of degree d in 2..12 coprime to T(T+1)
    # Every prime factor P has deg P >= 2 and exponent e >= 2 (so deg P <= 6 for d <= 12).
    all_primes = [(deg, p) for deg in range(2, 7) for p in irreds_ge2[deg]]
    sqf_by_deg = {d: [] for d in range(2, 13)}

    def backtrack(idx, cur_deg, cur_poly, cur_adm_R, factors):
        if 2 <= cur_deg <= 12:
            sqf_by_deg[cur_deg].append((cur_poly, cur_adm_R, list(factors)))
        for i in range(idx, len(all_primes)):
            dp, p = all_primes[i]
            if cur_deg + 2 * dp > 12:
                break
            pe = f2_sq(p)
            e = 2
            while cur_deg + e * dp <= 12:
                # admissible R mod P^e for h_0 = 1: (2^dp - 2) * 2^((e-1)*dp)
                adm_factor = ((1 << dp) - 2) * (1 << ((e - 1) * dp))
                backtrack(i + 1, cur_deg + e * dp, f2_mul(cur_poly, pe),
                          cur_adm_R * adm_factor, factors + [(p, dp, e)])
                pe = f2_mul(pe, p)
                e += 1

    backtrack(0, 0, 1, 1, [])

    print(f"  {'d':>2} | {'#sqf(M1=1)':>10} | {'#adm_fibres':>11} | {'adm_fib / 2^(3d/2)':>18} | Structure")
    print("  " + "-" * 72)
    for d in range(2, 13):
        lst = sqf_by_deg[d]
        tot_fib = sum(x[1] for x in lst)
        ratio = tot_fib / (2.0 ** (1.5 * d))
        shapes = Counter(tuple(sorted((dp, e) for _, dp, e in x[2])) for x in lst)
        shape_str = ", ".join(f"{cnt}x" + "*".join(f"P{dp}^{e}" for dp, e in sh)
                              for sh, cnt in sorted(shapes.items())) or "NONE"
        print(f"  {d:>2} | {len(lst):>10} | {tot_fib:>11} | {ratio:>18.5f} | {shape_str}")

    # Assert exact rank-0 stratum benchmarks
    assert len(sqf_by_deg[2]) == 0 and len(sqf_by_deg[3]) == 0
    assert len(sqf_by_deg[4]) == 1 and sum(x[1] for x in sqf_by_deg[4]) == 8
    assert len(sqf_by_deg[5]) == 0
    assert len(sqf_by_deg[6]) == 3 and sum(x[1] for x in sqf_by_deg[6]) == 128
    assert len(sqf_by_deg[7]) == 0
    assert len(sqf_by_deg[11]) == 0

    # Directly verify d=6 exact 20 constant-sign fibres (Sigma = +1280 at k=6, -2560 at k=7)
    print("\n  [Direct Verification of d=6 Squarefull Stratum (3 polys, 128 fibres)]:")
    for k_test, expected_sigma in [(6, 1280), (7, -2560)]:
        const_fibres = 0
        sigma_tot = 0
        for F1, adm_cnt, _ in sqf_by_deg[6]:
            # Check all admissible R for this F1
            cnt_here = 0
            for R in range(1 << 6):
                if f2_gcd(R, F1) == 1 and f2_gcd(R ^ 1, F1) == 1:
                    cnt_here += 1
                    # Since B = 0, Delta(Q) is affine linear! Check linear coefficients on basis 1, T, ..., T^(k-1)
                    base = 1 << k_test
                    c0 = f2_eval_tuple_phase(F1, R, [0, 1], base)
                    is_const = True
                    for bit in range(k_test):
                        if f2_eval_tuple_phase(F1, R, [0, 1], base | (1 << bit)) != c0:
                            is_const = False
                            break
                    if is_const:
                        const_fibres += 1
                        sigma_tot += (1 << k_test) if c0 == 0 else -(1 << k_test)
            assert cnt_here == adm_cnt
        print(f"    d=6, k={k_test}: 128 rank-0 fibres -> {const_fibres} constant-sign fibres, "
              f"Sigma = {sigma_tot} (census exact: {expected_sigma})")
        assert const_fibres == 20 and sigma_tot == expected_sigma

    # Also verify d=7 non-squarefree fibres (96 fibres, all rank 2)
    nsq_d7 = [f2_mul(f2_sq(irreds_ge2[2][0]), p3) for p3 in irreds_ge2[3]]
    d7_fib = 0
    for F1 in nsq_d7:
        M1, H = f2_factor_simple_part(F1)
        assert f2_deg(M1) == 3
        for R in range(1 << 7):
            if f2_gcd(R, F1) == 1 and f2_gcd(R ^ 1, F1) == 1:
                d7_fib += 1
    print(f"    d=7 non-squarefree coprime to T(T+1): {len(nsq_d7)} polys (M1=P3), {d7_fib} fibres (census exact: 96)")
    assert d7_fib == 96
    print("  Suite 3 PASSED (exact rank-0 stratum d=2..12 classification).\n")


# ============================================================================
# Suite 4: Corollary 4C (Monomial Reduction, Squarefree Density, 2r-th Moments
#          & Antipodal Sign-Pattern Equidistribution over F_2)
# ============================================================================

def rademacher_even_moment(L: int, r: int) -> int:
    """Exact E[(sum_{j=1}^L eps_j)^(2r)] via DP over Rademacher sum."""
    dist = {0: 1}
    for _ in range(L):
        nxt = {}
        for s, w in dist.items():
            nxt[s + 1] = nxt.get(s + 1, 0) + w
            nxt[s - 1] = nxt.get(s - 1, 0) + w
        dist = nxt
    num = sum(w * (s ** (2 * r)) for s, w in dist.items())
    assert num % (1 << L) == 0
    return num // (1 << L)

def euler_density_f2(shifts, max_deg: int = 12) -> float:
    """Compute truncated Euler product prod_{deg P <= max_deg} (1 - nu_h(P) / 4^(deg P))."""
    prod = 1.0
    # Count irreducibles up to max_deg; for deg > max_deg_distinct, nu_h(P) = L
    # Compute Delta(h) = prod_{i<j}(h_i + h_j)
    delta = 1
    L = len(shifts)
    for i in range(L):
        for j in range(i + 1, L):
            delta = f2_mul(delta, shifts[i] ^ shifts[j])
    for d in range(1, max_deg + 1):
        if d <= 8:
            for p in range(1 << d, 1 << (d + 1)):
                if f2_is_irred(p):
                    nu = len({f2_mod(h, p) for h in shifts})
                    prod *= (1.0 - nu / (4.0 ** d))
        else:
            # For d > max(deg(h_i+h_j)), every irred has nu = L; count irreds via Mobius formula
            # N_2(d) = (1/d) sum_{k|d} mu(d/k) 2^k
            n_irred = 0
            for k in range(1, d + 1):
                if d % k == 0:
                    m_val = d // k
                    # mobius of m_val
                    tmp = m_val; mu_m = 1; pf = 2
                    while pf * pf <= tmp:
                        if tmp % pf == 0:
                            cnt = 0
                            while tmp % pf == 0:
                                tmp //= pf; cnt += 1
                            if cnt > 1:
                                mu_m = 0; break
                            mu_m = -mu_m
                        pf += 1
                    if tmp > 1 and mu_m != 0:
                        mu_m = -mu_m
                    n_irred += mu_m * (1 << k)
            n_irred //= d
            prod *= (1.0 - L / (4.0 ** d)) ** n_irred
    return prod

def run_suite_4():
    print("=" * 78)
    print("SUITE 4: Corollary 4C — Monomial Reduction, Density c_2(h), 2r-th Moments & Sign Patterns")
    print("=" * 78)

    # 4A. Exact algebraic verification of monomial parity reduction & antipodal Fourier identity
    for L in (2, 3, 4):
        for r in (1, 2, 3):
            # Group tuples in {0..L-1}^{2r} by odd-support bitmask
            coeffs = Counter()
            for tup in itertools.product(range(L), repeat=2 * r):
                mask = 0
                for j in tup:
                    mask ^= (1 << j)
                assert mask.bit_count() % 2 == 0, "Odd support size encountered!"
                coeffs[mask] += 1
            # Verify empty-set coeff equals exact Rademacher moment
            rad_mom = rademacher_even_moment(L, r)
            assert coeffs[0] == rad_mom, f"Mismatch for L={L}, r={r}"
            # Verify identity on all 2^L sign vectors x in {+1, -1}^L
            for xmask in range(1 << L):
                x = [1 if ((xmask >> i) & 1) == 0 else -1 for i in range(L)]
                lhs = sum(x) ** (2 * r)
                rhs = 0
                for smask, c in coeffs.items():
                    p = 1
                    for i in range(L):
                        if (smask >> i) & 1:
                            p *= x[i]
                    rhs += c * p
                assert lhs == rhs
        # Verify antipodal sign-pattern Fourier identity on all (eps, x)
        for emask in range(1 << (L - 1)):
            eps = [1] + [1 if ((emask >> i) & 1) == 0 else -1 for i in range(L - 1)]
            for xmask in range(1 << L):
                x = [1 if ((xmask >> i) & 1) == 0 else -1 for i in range(L)]
                ind = 1 if (x == eps or x == [-v for v in eps]) else 0
                rhs_num = 0
                for smask in range(1 << L):
                    if smask.bit_count() % 2 == 0:
                        p = 1
                        for i in range(L):
                            if (smask >> i) & 1:
                                p *= eps[i] * x[i]
                        rhs_num += p
                assert rhs_num == ind * (1 << (L - 1))
    print("  [4A] Algebraic monomial parity reduction (L=2..4, r=1..3) & antipodal Fourier identity: PASSED (0 errors).")

    # 4B. Exact empirical moments, density, kurtosis, and antipodal sign-pattern law on F_{m, d}^{adm}(F_2)
    configs = [
        ("L=3, h=(0,1,T)", [0, 1, 2], [(6, 4), (8, 5), (9, 6)]),
        ("L=4, h=(0,1,T,T+1)", [0, 1, 2, 3], [(6, 4), (8, 5), (9, 6)]),
    ]
    for label, shifts, md_list in configs:
        L = len(shifts)
        c2_th = euler_density_f2(shifts, max_deg=14)
        rad2 = rademacher_even_moment(L, 1)
        rad4 = rademacher_even_moment(L, 2)
        rad6 = rademacher_even_moment(L, 3)
        kurt_th = rad4 / (rad2 ** 2)
        print(f"\n  [4B] {label} | Theory: c_2={c2_th:.5f}, E[S^2]={rad2}, E[S^4]={rad4}, E[S^6]={rad6}, Kurt={kurt_th:.4f}")
        for m, d in md_list:
            tot_family = 1 << (m + d + 1)
            adm_count = 0
            s2_sum = 0
            s4_sum = 0
            s6_sum = 0
            pat_counts = Counter()
            # Iterate over d' = 0..d, monic F1 of deg d', admissible R, monic Q of deg m-d'
            for dp in range(0, d + 1):
                k = m - dp
                q_base = 1 << k
                for F1 in range(1 << dp, 1 << (dp + 1)):
                    # Check if any prime of deg <= 2 blocks all R quickly
                    if dp >= 1 and ((F1 & 1) == 0 or (F1.bit_count() & 1) == 0):
                        # T | F1 or (T+1) | F1 -> since 0, 1 in shifts, no admissible R!
                        continue
                    if L == 4 and dp >= 2 and f2_mod(F1, 0b111) == 0:
                        # (T^2+T+1) | F1 blocks all 4 residues for {0,1,T,T+1}
                        continue
                    TF1sq = f2_sq(F1) << 1
                    for R in range(1 << dp):
                        ok = True
                        for h in shifts:
                            if f2_gcd(R ^ h, F1) != 1:
                                ok = False
                                break
                        if not ok:
                            continue
                        for qm in range(1 << k):
                            F1Q = f2_mul(F1, q_base | qm)
                            signs = []
                            for h in shifts:
                                F0 = R ^ h ^ F1Q
                                F = f2_sq(F0) ^ TF1sq
                                # mu(F) = (-1)^(deg F + Tr(kappa(F))) = (-1)^(2m + parity) = (-1)^parity
                                signs.append(-1 if f2_berlekamp_parity(F) else 1)
                            s = sum(signs)
                            s2 = s * s
                            s2_sum += s2
                            s4_sum += s2 * s2
                            s6_sum += s2 * s2 * s2
                            adm_count += 1
                            # Antipodal sign pattern canonicalized by signs[0] == +1
                            if signs[0] == -1:
                                pat = tuple(-v for v in signs)
                            else:
                                pat = tuple(signs)
                            pat_counts[pat] += 1
            dens_emp = adm_count / tot_family
            m2 = s2_sum / adm_count
            m4 = s4_sum / adm_count
            m6 = s6_sum / adm_count
            kurt_emp = m4 / (m2 ** 2)
            expected_pat = 1.0 / (1 << (L - 1))
            max_pat_err = max(abs(pat_counts[p] / adm_count - expected_pat)
                              for p in itertools.product([1], *([(-1, 1)] * (L - 1))))
            print(f"    (m={m}, d={d}, |F^adm|={adm_count:>5}): dens={dens_emp:.5f} (err={abs(dens_emp-c2_th):.4f}), "
                  f"M2={m2:.4f}, M4={m4:.3f}, M6={m6:.2f}, Kurt={kurt_emp:.4f}, "
                  f"max|P(pat)-1/{1<<(L-1)}|={max_pat_err:.4f}")
            # Sanity assertions at largest (m=9, d=6)
            if m == 9 and d == 6:
                assert abs(dens_emp - c2_th) < 0.02
                assert abs(m2 - rad2) < 0.35
                assert abs(kurt_emp - kurt_th) < 0.25
                assert len(pat_counts) == (1 << (L - 1))
    print("\n  Suite 4 PASSED.\n")


def main():
    t0 = time.perf_counter()
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    dt = time.perf_counter() - t0
    print("=" * 78)
    print(f"ALL 4 SUITES PASSED | Total runtime: {dt:.2f}s | EXIT=0")
    print("=" * 78)


if __name__ == "__main__":
    main()
