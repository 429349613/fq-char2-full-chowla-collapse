#!/usr/bin/env python3
"""
Part 4B: Exhaustive Char-2 Full-Chowla L1 Spectrum Census (F_2 / F_4, square &
           non-square h0), Odd-Degree M_{2m+1}(F_2) Localization & Top-Slice Sweeps
           to n = 21, Exact DP Smooth-Factor Expectation & Rankin Tail to d = 200,
           and 4-Point / 3-Point Double-Frobenius L1 Walsh Spectrum.
Pure Python stdlib (python -B -I), zero external dependencies, < 90s, EXIT=0.

Suites:
  Suite 1: Exhaustive E[g_P], E[g_P^2] = 1 - 2/q_P, nz_frac and max|W|/q_P
                    over ALL monic irreducibles deg 2..6 of F_2[T] (21 primes) and
                    deg 1..3 of F_4[T] (30 primes) for square h0 = 1 and non-square
                    h0 in {T, T+1, T^2+T+1} (F_2) / h0 = T (F_4).
  Suite 2: Odd-degree M_{2m+1}(F_2) CRT localization (0 mismatches vs
                    Berlekamp mu(F)mu(F+1)) + exhaustive top-slice sweeps
                    S^odd(F_1; m) for n = 2m+1 = 5, 7, ..., 21 (N up to 2^21).
  Suite 3: Exact generating-function DP over prime degrees j <= d for
                    E[c^{omega_{<=y}(M_1)}], the exact Rankin tail
                    Pr[deg D_1 > floor(m/2) - 1], and the combined L1-Plancherel
                    bound over F_1 = M_1 H at k = 1 (m up to 200, R in {4,6,8,10}).
  Suite 4: Exact 4-point / 3-point Double-Frobenius chi_{P,Lpt} and its
                    2D Walsh spectrum (nz_frac, max|W|/q_P, E[g^2], E[g] vs 1).
"""

import math
import time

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

def f2_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, f2_divmod(a, b)[1]
    return a

def f2_inv(a: int, mod: int) -> int:
    r0, r1 = mod, f2_divmod(a, mod)[1]
    t0, t1 = 0, 1
    while r1:
        q, r2 = f2_divmod(r0, r1)
        r0, r1 = r1, r2
        t0, t1 = t1, t0 ^ f2_mul(q, t1)
    assert r0 == 1, f"Not invertible mod {bin(mod)}"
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

def f2_powmod(base: int, exp: int, mod: int) -> int:
    res = 1
    b = f2_divmod(base, mod)[1]
    while exp:
        if exp & 1:
            res = f2_divmod(f2_mul(res, b), mod)[1]
        b = f2_divmod(f2_sq(b), mod)[1]
        exp >>= 1
    return res

def f2_deriv(a: int) -> int:
    r = 0
    i = 1
    while (1 << i) <= a:
        if (a >> i) & 1:
            r ^= (1 << (i - 1))
        i += 2
    return r

def f2_split(F: int):
    A = 0
    B = 0
    i = 0
    while F:
        if F & 1:
            A |= (1 << i)
        if F & 2:
            B |= (1 << i)
        F >>= 2
        i += 1
    return A, B

def f2_tr_mod(a: int, mod: int) -> int:
    d = f2_deg(mod)
    if d == 0:
        return 0
    cur = f2_divmod(a, mod)[1]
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
    rem = f2_divmod(num, den)[1]
    return (rem >> (D - 1)) & 1

def f2_berlekamp_parity(f: int) -> int:
    n = f2_deg(f)
    pivots = {}
    for i in range(n):
        v = f2_divmod(1 << (2 * i), f)[1] ^ (1 << i)
        while v:
            msb = v.bit_length() - 1
            if msb in pivots:
                v ^= pivots[msb]
            else:
                pivots[msb] = v
                break
    return len(pivots) & 1

def f2_is_irred(p: int) -> bool:
    d = f2_deg(p)
    if d <= 0:
        return False
    h = 2
    for _ in range(1, d // 2 + 1):
        h = f2_divmod(f2_sq(h), p)[1]
        if f2_gcd(h ^ 2, p) != 1:
            return False
    return True

IRREDS_F2 = {dd: [p for p in range(1 << dd, 1 << (dd + 1)) if f2_is_irred(p)]
             for dd in range(1, 11)}

def f2_factor(f: int):
    facs = []
    g = f
    d = 1
    while f2_deg(g) >= 2 * d:
        for cand in IRREDS_F2[d]:
            if f2_divmod(g, cand)[1] == 0:
                e = 0
                while f2_divmod(g, cand)[1] == 0:
                    e += 1
                    g = f2_divmod(g, cand)[0]
                facs.append((cand, e))
        d += 1
    if f2_deg(g) > 0:
        facs.append((g, 1))
    return facs

def f2_psi_local_pe(P: int, e: int, F1: int, F0: int) -> int:
    """Exact local Double-Frobenius phase psi_{P^e, F1}(A, B) for e = 1, even e >= 2, odd e >= 3."""
    degP = f2_deg(P)
    sigma = f2_powmod(2, 1 << (degP - 2), P) if degP >= 2 else f2_divmod(2, P)[1]
    s2 = f2_divmod(f2_sq(sigma), P)[1]
    A, B = f2_split(F0)
    _, D = f2_split(F1)
    if e == 1:
        def mp(x, y): return f2_divmod(f2_mul(x, y), P)[1]
        def sqp(x): return f2_divmod(f2_sq(x), P)[1]
        Am = f2_divmod(A, P)[1]
        Bm = f2_divmod(B, P)[1]
        Dm = f2_divmod(D, P)[1]
        nb = Bm ^ mp(sigma, Dm)
        num = mp(nb, sqp(nb))
        den = mp(sqp(Dm), Am ^ mp(s2, Bm))
        return f2_tr_mod(mp(num, f2_inv(den, P)), P)
    else:
        Pe = 1
        for _ in range(e):
            Pe = f2_mul(Pe, P)
        G = f2_divmod(F1, Pe)[0]
        P2e = f2_sq(Pe)
        def m2(x, y): return f2_divmod(f2_mul(x, y), P2e)[1]
        Bm2 = f2_divmod(B, Pe)[1]
        Am2 = f2_divmod(A, Pe)[1]
        b2 = f2_divmod(f2_sq(Bm2), P2e)[1]
        b6 = m2(b2, m2(b2, b2))
        F0m = f2_divmod(f2_sq(Am2) ^ (b2 << 1), P2e)[1]
        G2 = f2_divmod(f2_sq(G), P2e)[1]
        val = m2(m2(2, b6), f2_inv(m2(F0m, G2), P2e))
        res = f2_res_mod(val, P2e)
        if e & 1:
            Am = f2_divmod(A, P)[1]
            Bm = f2_divmod(B, P)[1]
            s2B = f2_divmod(f2_mul(s2, Bm), P)[1]
            u = Am ^ s2B
            res ^= f2_tr_mod(f2_divmod(f2_mul(s2B, f2_inv(u, P)), P)[1], P)
        return res

def fwht_inplace(a):
    n = len(a)
    h = 1
    while h < n:
        for i in range(0, n, h * 2):
            for j in range(i, i + h):
                x = a[j]
                y = a[j + h]
                a[j] = x + y
                a[j + h] = x - y
        h <<= 1

# ============================================================================
# General GF(2^r)[T] arithmetic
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
                    if y & 1: res ^= x
                    x <<= 1
                    if x & q: x ^= irred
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
        sqrt = [0] * q
        for a in range(q):
            cur = a
            for _ in range(r - 1):
                cur = mul[cur][cur]
            sqrt[a] = cur
        self.mul = mul
        self.inv = inv
        self.tr = tr
        self.sqrt = sqrt

    def trim(self, p):
        p = list(p)
        while p and p[-1] == 0:
            p.pop()
        return p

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

    def split(self, F):
        A = [self.sqrt[F[i]] for i in range(0, len(F), 2)]
        B = [self.sqrt[F[i]] for i in range(1, len(F), 2)]
        return self.trim(A), self.trim(B)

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

    def is_irred(self, p) -> bool:
        d = len(p) - 1
        if d <= 0:
            return False
        h = [0, 1]
        for _ in range(1, d // 2 + 1):
            h = self.powmod(h, self.q, p)
            if len(self.gcd(self.add(h, [0, 1]), p)) > 1:
                return False
        return True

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

    def psi_local_pe(self, P, e: int, F1, F0) -> int:
        degP = len(P) - 1
        nbits = self.r * degP
        sigma = self.powmod([0, 1], 1 << (nbits - 2), P) if nbits >= 2 else self.divmod([0, 1], P)[1]
        s2 = self.divmod(self.sq(sigma), P)[1]
        A, B = self.split(F0)
        _, D = self.split(F1)
        if e == 1:
            def mp(x, y): return self.divmod(self.pmul(x, y), P)[1]
            def sqp(x): return self.divmod(self.sq(x), P)[1]
            Am = self.divmod(A, P)[1]
            Bm = self.divmod(B, P)[1]
            Dm = self.divmod(D, P)[1]
            nb = self.add(Bm, mp(sigma, Dm))
            num = mp(nb, sqp(nb))
            den = mp(sqp(Dm), self.add(Am, mp(s2, Bm)))
            return self.tr[self.tr_mod(mp(num, self.pinv(den, P)), P)]
        else:
            Pe = [1]
            for _ in range(e):
                Pe = self.pmul(Pe, P)
            G = self.divmod(F1, Pe)[0]
            P2e = self.sq(Pe)
            def m2(x, y): return self.divmod(self.pmul(x, y), P2e)[1]
            Bm2 = self.divmod(B, Pe)[1]
            Am2 = self.divmod(A, Pe)[1]
            b2 = self.divmod(self.sq(Bm2), P2e)[1]
            b6 = m2(b2, m2(b2, b2))
            F0m = self.divmod(self.add(self.sq(Am2), [0] + b2), P2e)[1]
            G2 = self.divmod(self.sq(G), P2e)[1]
            val = m2(m2([0, 1], b6), self.pinv(m2(F0m, G2), P2e))
            res = self.tr[self.res_mod(val, P2e)]
            if e & 1:
                Am = self.divmod(A, P)[1]
                Bm = self.divmod(B, P)[1]
                s2B = self.divmod(self.pmul(s2, Bm), P)[1]
                u = self.add(Am, s2B)
                res ^= self.tr[self.tr_mod(self.divmod(self.pmul(s2B, self.pinv(u, P)), P)[1], P)]
            return res

# ============================================================================
# Fast exact F_2 slice evaluator using Double-Frobenius localization
# (generalized box version of eval_slice_sum_f2: F_0 = a^2 + T b^2 with
#  a in [a_lo, a_hi), b in [b_lo, b_hi); h_0 = 1)
# ============================================================================

def eval_slice_sum_f2_box(F1: int, a_lo: int, a_hi: int, b_lo: int, b_hi: int) -> int:
    if (F1 & 1) == 0 or (bin(F1).count("1") % 2 == 0):
        return 0
    facs = f2_factor(F1)
    nA = a_hi - a_lo
    nB = b_hi - b_lo
    _, D_all = f2_split(F1)
    mat = [[1] * nA for _ in range(nB)]
    for P, e in facs:
        degP = f2_deg(P)
        Pe = 1
        for _ in range(e):
            Pe = f2_mul(Pe, P)
        sigma = f2_powmod(2, 1 << (degP - 2), P) if degP >= 2 else f2_divmod(2, P)[1]
        s2 = f2_divmod(f2_sq(sigma), P)[1]
        a_mod = [f2_divmod(A, Pe)[1] for A in range(a_lo, a_hi)]
        b_mod = [f2_divmod(B, Pe)[1] for B in range(b_lo, b_hi)]
        tr_mask = 0
        for i in range(degP):
            if f2_tr_mod(1 << i, P):
                tr_mask |= (1 << i)
        if e == 1:
            Dm = f2_divmod(D_all, P)[1]
            def mp(x, y): return f2_divmod(f2_mul(x, y), P)[1]
            def sqp(x): return f2_divmod(f2_sq(x), P)[1]
            invD2 = f2_inv(sqp(Dm), P)
            inv_u_cache = {}
            for bi, b in enumerate(b_mod):
                nb = b ^ mp(sigma, Dm)
                alpha = mp(mp(nb, sqp(nb)), invD2)
                sh = mp(s2, b)
                mrow = mat[bi]
                for ai, a in enumerate(a_mod):
                    if mrow[ai] == 0:
                        continue
                    u = a ^ sh
                    if u <= 1:
                        mrow[ai] = 0
                    elif alpha != 0:
                        invu = inv_u_cache.get(u)
                        if invu is None:
                            invu = f2_inv(mp(u, u ^ 1), P)
                            inv_u_cache[u] = invu
                        if (mp(alpha, invu) & tr_mask).bit_count() & 1:
                            mrow[ai] = -mrow[ai]
        else:
            G = f2_divmod(F1, Pe)[0]
            P2e = f2_sq(Pe)
            G2 = f2_divmod(f2_sq(G), P2e)[1]
            invG2 = f2_inv(G2, P2e)
            def m2(x, y): return f2_divmod(f2_mul(x, y), P2e)[1]
            for bi, b in enumerate(b_mod):
                b2 = f2_divmod(f2_sq(b), P2e)[1]
                b6 = m2(b2, m2(b2, b2))
                tb6_invG2 = m2(m2(2, b6), invG2)
                bm = f2_divmod(b, P)[1]
                sh = f2_divmod(f2_mul(s2, bm), P)[1]
                mrow = mat[bi]
                for ai, a in enumerate(a_mod):
                    if mrow[ai] == 0:
                        continue
                    am = f2_divmod(a, P)[1]
                    u = am ^ sh
                    if u <= 1:
                        mrow[ai] = 0
                        continue
                    F0 = f2_divmod(f2_sq(a) ^ (b2 << 1), P2e)[1]
                    invF0 = f2_inv(F0, P2e)
                    invF0h = f2_inv(F0 ^ 1, P2e)
                    r1 = f2_res_mod(m2(tb6_invG2, invF0 ^ invF0h), P2e)
                    if e & 1:
                        invu = f2_inv(f2_divmod(f2_mul(u, u ^ 1), P)[1], P)
                        v2 = f2_divmod(f2_mul(sh, invu), P)[1]
                        r1 ^= (v2 & tr_mask).bit_count() & 1
                    if r1:
                        mrow[ai] = -mrow[ai]
    return sum(sum(row) for row in mat)

def odd_box(m: int):
    """Box (a, b) enumerating ALL F_0 with deg F_0 <= m via F_0 = a^2 + T b^2 (2^{m+1} points)."""
    if m % 2 == 0:
        return 0, 1 << (m // 2 + 1), 0, 1 << (m // 2)
    return 0, 1 << ((m + 1) // 2), 0, 1 << ((m + 1) // 2)

def even_box(m: int):
    """Box (a, b) enumerating ALL MONIC F_0 of degree m via F_0 = a^2 + T b^2 (2^m points)."""
    if m % 2 == 0:
        return 1 << (m // 2), 1 << (m // 2 + 1), 0, 1 << (m // 2)
    return 0, 1 << ((m + 1) // 2), 1 << ((m - 1) // 2), 1 << ((m + 1) // 2)

# ============================================================================
# SUITE 1: Exhaustive E[g_P] / nz_frac / max|W| census
# ============================================================================

def f2_ring_tables(P: int):
    degP = f2_deg(P)
    qP = 1 << degP
    Tp = [1]
    for _ in range(1, degP):
        Tp.append(f2_divmod(Tp[-1] << 1, P)[1])
    mul = [[0] * qP for _ in range(qP)]
    for a in range(qP):
        ap = [f2_divmod(f2_mul(a, t), P)[1] for t in Tp]
        row = mul[a]
        for b in range(qP):
            v = 0
            bb = b
            i = 0
            while bb:
                if bb & 1:
                    v ^= ap[i]
                bb >>= 1
                i += 1
            row[b] = v
    inv = [0] * qP
    for a in range(1, qP):
        ra = mul[a]
        for b in range(1, qP):
            if ra[b] == 1:
                inv[a] = b
                break
    tr = [f2_tr_mod(a, P) for a in range(qP)]
    return qP, mul, inv, tr

def f2_chi_grid(P: int, h0: int, tabs):
    """chi_{P, F_1=P, h_0}(a, b) on F_P^2 (Double-Frobenius pure cube law, unified
    square / non-square formula phi = a1/u + a2/(u + eta), u = a + s2*b)."""
    qP, mul, inv, tr = tabs
    degP = f2_deg(P)
    sigma = f2_powmod(2, 1 << (degP - 2), P) if degP >= 2 else f2_divmod(2, P)[1]
    s2 = mul[sigma][sigma]
    Pp = f2_deriv(P)
    D = f2_powmod(Pp, 1 << (degP - 1), P)
    invD2 = f2_inv(Pp, P)
    h00, h01 = f2_split(h0)
    h01m = f2_divmod(h01, P)[1]
    eta = f2_divmod(h00, P)[1] ^ mul[s2][h01m]
    sigD = mul[sigma][D]
    grid = []
    for b in range(qP):
        nb1 = b ^ sigD
        nb2 = nb1 ^ h01m
        a1 = mul[mul[mul[nb1][nb1]][nb1]][invD2]
        a2 = mul[mul[mul[nb2][nb2]][nb2]][invD2]
        sh = mul[s2][b]
        row = [0] * qP
        for a in range(qP):
            u = a ^ sh
            if u == 0 or u == eta:
                continue
            phi = mul[a1][inv[u]] ^ mul[a2][inv[u ^ eta]]
            row[a] = 1 if tr[phi] == 0 else -1
        grid.append(row)
    return grid, eta

def f2r_ring_tables(R, P):
    degP = len(P) - 1
    q = R.q
    r = R.r
    qP = q ** degP
    idx = {}
    elems = []
    for n in range(qP):
        t = tuple((n >> (r * i)) & (q - 1) for i in range(degP))
        idx[t] = n
        elems.append(t)

    def to_idx(p):
        p = list(p)
        while len(p) < degP:
            p.append(0)
        return idx[tuple(p[:degP])]

    Tp = []
    cur = [1]
    for _ in range(degP):
        Tp.append(cur)
        cur = R.divmod([0] + cur, P)[1]
    mul = [[0] * qP for _ in range(qP)]
    for a in range(qP):
        xa = list(elems[a])
        sc = []
        for i in range(degP):
            xi = R.divmod(R.pmul(xa, Tp[i]), P)[1]
            xi = (xi + [0] * degP)[:degP]
            sc.append({c: to_idx([R.mul[c][v] for v in xi]) for c in range(1, q)})
        row = mul[a]
        for b in range(qP):
            y = elems[b]
            v = 0
            for i in range(degP):
                yi = y[i]
                if yi:
                    v ^= sc[i][yi]
            row[b] = v
    inv = [0] * qP
    for a in range(1, qP):
        ra = mul[a]
        for b in range(1, qP):
            if ra[b] == 1:
                inv[a] = b
                break
    tr = [R.tr[R.tr_mod(list(elems[a]), P)] for a in range(qP)]
    return qP, elems, to_idx, mul, inv, tr

def f2r_chi_grid(R, P, h0, tabs):
    qP, elems, to_idx, mul, inv, tr = tabs
    degP = len(P) - 1
    nbits = R.r * degP
    if nbits >= 2:
        sigma = to_idx(R.powmod([0, 1], 1 << (nbits - 2), P))
    else:
        sigma = to_idx(R.divmod([0, 1], P)[1])
    s2 = mul[sigma][sigma]
    Pp = R.deriv(P)
    D = to_idx(R.powmod(Pp, 1 << (nbits - 1), P))
    invD2 = to_idx(R.pinv(Pp, P))
    h00, h01 = R.split(h0)
    h01m = to_idx(R.divmod(h01, P)[1])
    s2_poly = list(elems[s2])
    eta = to_idx(R.divmod(R.add(h00, R.pmul(s2_poly, h01)), P)[1])
    sigD = mul[sigma][D]
    grid = []
    for b in range(qP):
        nb1 = b ^ sigD
        nb2 = nb1 ^ h01m
        a1 = mul[mul[mul[nb1][nb1]][nb1]][invD2]
        a2 = mul[mul[mul[nb2][nb2]][nb2]][invD2]
        sh = mul[s2][b]
        row = [0] * qP
        for a in range(qP):
            u = a ^ sh
            if u == 0 or u == eta:
                continue
            phi = mul[a1][inv[u]] ^ mul[a2][inv[u ^ eta]]
            row[a] = 1 if tr[phi] == 0 else -1
        grid.append(row)
    return grid, eta

def spectrum_stats(grid, qP: int):
    """2D FWHT of the (b, a) grid (index = b*qP + a) + exact L1 / L2 / support statistics.

    nz_frac  := fraction of (u, v) with W(u, v) != 0  (support of the 2D Walsh transform)
    chi_nz   := fraction of (a, b) with chi(a, b) != 0 (= E[g_P^2] by Parseval)
    """
    flat = []
    for row in grid:
        flat.extend(row)
    nz = sum(1 for v in flat if v != 0)
    w = list(flat)
    fwht_inplace(w)
    sum_abs = sum(abs(v) for v in w)
    sum_sq = sum(v * v for v in w)
    max_abs = max(abs(v) for v in w)
    supp = sum(1 for v in w if v != 0)
    n2 = qP * qP
    return {
        "nz": nz,
        "chi_nz": nz / n2,
        "nz_frac": supp / n2,
        "Eg": sum_abs / (n2 * qP),
        "Eg2": sum_sq / (n2 * qP * qP),
        "Eg2_parseval": nz / n2,
        "maxW": max_abs / qP,
    }

SQRT_HALF = 1.0 / math.sqrt(2.0)

def emit_row(hname, degP, stats_list, qP_list):
    """Print one (field, h0, deg P) census row; stats_list may be empty (all P | h0)."""
    if not stats_list:
        print(f"  {hname:>10s} {degP:>4d} {0:>3d} {'--':>9s} {'--':>9s} {'--':>9s} {'--':>8s} "
              f"{'--':>8s} {'--':>8s} {'--':>8s} {'--':>9s} {'--':>10s}   "
              f"(all primes of this degree divide h0)")
        return
    egs = [s["Eg"] for s in stats_list]
    eg2s = [s["Eg2"] for s in stats_list]
    nzfs = [s["nz_frac"] for s in stats_list]
    mxs = [s["maxW"] for s in stats_list]
    n_bad = sum(1 for e in egs if e > SQRT_HALF + 1e-12)
    n_nzbad = sum(1 for e in nzfs if e > 0.5 + 1e-12)
    print(f"  {hname:>10s} {degP:>4d} {len(stats_list):>3d} {min(egs):>9.5f} {max(egs):>9.5f} "
          f"{sum(egs)/len(egs):>9.5f} {max(eg2s):>8.5f} {min(nzfs):>8.5f} {max(nzfs):>8.5f} "
          f"{sum(nzfs)/len(nzfs):>8.5f} {max(mxs):>9.3f} {n_bad:>10d} {n_nzbad:>7d}")

def census_header():
    print(f"  {'h0':>10s} {'degP':>4s} {'#P':>3s} {'E[g] min':>9s} {'E[g] max':>9s} {'E[g] mean':>9s} "
          f"{'E[g^2]':>8s} {'nz min':>8s} {'nz max':>8s} {'nz mean':>8s} {'max|W|/q':>9s} "
          f"{'#>1/s2':>10s} {'#nz>.5':>7s}")

def run_suite1():
    print("=" * 78)
    print("SUITE 1: Exhaustive E[g_P] / E[g_P^2] / nz_frac / max|W| Census")
    print("=" * 78)
    t0 = time.time()
    all_rows = []

    # --- F_2: ALL monic irreducibles of degree 2..6 (1+2+3+6+9 = 21 primes) ---
    print("\n  [F_2] ALL monic irreducibles deg 2..6 (21 primes) x h0 in {1, T, T+1, T^2+T+1}")
    print("  " + "-" * 74)
    census_header()
    f2_h0s = [(1, "1"), (2, "T"), (3, "T+1"), (7, "T^2+T+1")]
    for h0, hname in f2_h0s:
        for degP in range(2, 7):
            prims = [p for p in IRREDS_F2[degP] if f2_divmod(h0, p)[1] != 0]
            stats_list = []
            for P in prims:
                tabs = f2_ring_tables(P)
                grid, eta = f2_chi_grid(P, h0, tabs)
                st = spectrum_stats(grid, tabs[0])
                assert abs(st["Eg2"] - st["Eg2_parseval"]) < 1e-12, "Parseval mismatch!"
                assert abs(st["chi_nz"] - (1.0 - 2.0 / tabs[0])) < 1e-12, "E[g^2] != 1 - 2/q_P!"
                stats_list.append(st)
                all_rows.append(("F_2", hname, degP, st))
            emit_row(hname, degP, stats_list, None)
    f2_tot = sum(1 for r in all_rows if r[0] == "F_2")
    f2_bad = sum(1 for r in all_rows if r[0] == "F_2" and r[3]["Eg"] > SQRT_HALF + 1e-12)
    f2_nzbad = sum(1 for r in all_rows if r[0] == "F_2" and r[3]["nz_frac"] > 0.5 + 1e-12)
    f2_mx = max(r[3]["maxW"] for r in all_rows if r[0] == "F_2")
    print(f"  [F_2 TOTAL] {f2_tot} (P, h0) spectra: E[g_P] > 1/sqrt(2) counterexamples = {f2_bad}, "
          f"nz_frac > 0.5 counterexamples = {f2_nzbad}, global max |W|/q_P = {f2_mx:.3f}")

    # --- Supplementary asymptotic extension: F_2 degree 7 (18 primes, q_P = 128) ---
    print("\n  [F_2 deg 7 EXTENSION] ALL 18 monic irreducibles of degree 7 (q_P = 128):")
    print("  " + "-" * 74)
    census_header()
    ext_rows = []
    for h0, hname in f2_h0s:
        stats_list = []
        for P in IRREDS_F2[7]:
            if f2_divmod(h0, P)[1] == 0:
                continue
            tabs = f2_ring_tables(P)
            grid, eta = f2_chi_grid(P, h0, tabs)
            st = spectrum_stats(grid, tabs[0])
            assert abs(st["chi_nz"] - (1.0 - 2.0 / tabs[0])) < 1e-12, "E[g^2] != 1 - 2/q_P!"
            assert abs(st["Eg2"] - st["chi_nz"]) < 1e-12
            stats_list.append(st)
            ext_rows.append(st)
        emit_row(hname, 7, stats_list, None)
    print(f"  [deg 7 TOTAL] {len(ext_rows)} spectra: E[g_P] in "
          f"[{min(s['Eg'] for s in ext_rows):.6f}, {max(s['Eg'] for s in ext_rows):.6f}], "
          f"max nz_frac = {max(s['nz_frac'] for s in ext_rows):.5f}, "
          f"max |W|/q_P = {max(s['maxW'] for s in ext_rows):.3f}, "
          f"#(E[g_P] > 1/sqrt(2)) = {sum(1 for s in ext_rows if s['Eg'] > SQRT_HALF + 1e-12)}")

    # --- F_4: ALL monic irreducibles of degree 1..3 (4+6+20 = 30 primes) ---
    R4 = GF2rPolyRing(2, 0b111)
    print("\n  [F_4] ALL monic irreducibles deg 1..3 (4+6+20 = 30 primes) x h0 in {1, T} (P nmid h0)")
    print("  " + "-" * 74)
    census_header()
    f4_irreds = {}
    for degP in (1, 2, 3):
        lst = []
        for n in range(R4.q ** degP):
            P = [(n >> (2 * i)) & 3 for i in range(degP)] + [1]
            if R4.is_irred(P):
                lst.append(P)
        f4_irreds[degP] = lst
    print(f"  [F_4 irred counts] deg1={len(f4_irreds[1])}, deg2={len(f4_irreds[2])}, deg3={len(f4_irreds[3])} "
          f"(total {sum(len(v) for v in f4_irreds.values())})")
    assert len(f4_irreds[1]) == 4 and len(f4_irreds[2]) == 6 and len(f4_irreds[3]) == 20
    for h0, hname in [([1], "1"), ([0, 1], "T")]:
        for degP in (1, 2, 3):
            prims = [P for P in f4_irreds[degP] if len(R4.divmod(h0, P)[1]) > 0]
            stats_list = []
            for P in prims:
                tabs = f2r_ring_tables(R4, P)
                grid, eta = f2r_chi_grid(R4, P, h0, tabs)
                st = spectrum_stats(grid, tabs[0])
                assert abs(st["Eg2"] - st["Eg2_parseval"]) < 1e-12
                assert abs(st["chi_nz"] - (1.0 - 2.0 / tabs[0])) < 1e-12
                stats_list.append(st)
                all_rows.append(("F_4", hname, degP, st))
            emit_row(hname, degP, stats_list, None)
    f4_tot = sum(1 for r in all_rows if r[0] == "F_4")
    f4_bad = sum(1 for r in all_rows if r[0] == "F_4" and r[3]["Eg"] > SQRT_HALF + 1e-12)
    f4_nzbad = sum(1 for r in all_rows if r[0] == "F_4" and r[3]["nz_frac"] > 0.5 + 1e-12)
    f4_mx = max(r[3]["maxW"] for r in all_rows if r[0] == "F_4")
    print(f"  [F_4 TOTAL] {f4_tot} (P, h0) spectra: E[g_P] > 1/sqrt(2) counterexamples = {f4_bad}, "
          f"nz_frac > 0.5 counterexamples = {f4_nzbad}, global max |W|/q_P = {f4_mx:.3f}")

    # --- Direct trace-pairing cross-check of the FWHT multiset claim ---
    print("\n  [FWHT vs direct trace-pairing cross-check (multiset of |W|)]:")
    nchk = 0
    for P in IRREDS_F2[3] + IRREDS_F2[4]:
        tabs = f2_ring_tables(P)
        qP, mul, inv, tr = tabs
        for h0 in (1, 2):
            grid, eta = f2_chi_grid(P, h0, tabs)
            flat = []
            for row in grid:
                flat.extend(row)
            w = list(flat)
            fwht_inplace(w)
            direct = []
            for u in range(qP):
                for v in range(qP):
                    s = 0
                    for b in range(qP):
                        vb = mul[v][b]
                        for a in range(qP):
                            c = flat[b * qP + a]
                            if c:
                                s += c if tr[mul[u][a] ^ vb] == 0 else -c
                    direct.append(abs(s))
            assert sorted(direct) == sorted(abs(x) for x in w), "FWHT/trace multiset mismatch!"
            nchk += 1
    print(f"    {nchk} spectra cross-checked: sorted |W| multisets IDENTICAL (trace pairing == FWHT).")

    # --- Cauchy-Schwarz consistency + empirical asymptotics ---
    for fld, hname, degP, st in all_rows:
        cs = math.sqrt(st["nz_frac"] * st["chi_nz"])
        assert st["Eg"] <= cs + 1e-12, f"CS violated at {fld},{hname},{degP}"
    print("\n  [Cauchy-Schwarz E[g_P] <= sqrt(nz_frac * E[g_P^2]) verified on ALL spectra]")
    for fld in ("F_2", "F_4"):
        for hname in ("1", "T"):
            rows = [r for r in all_rows if r[0] == fld and r[1] == hname]
            if not rows:
                continue
            mx = max(r[3]["Eg"] for r in rows)
            csb = max(math.sqrt(r[3]["nz_frac"] * r[3]["chi_nz"]) for r in rows)
            print(f"    {fld} h0={hname:>10s}: max E[g_P] = {mx:.6f}, max CS bound = {csb:.6f}, "
                  f"max nz_frac = {max(r[3]['nz_frac'] for r in rows):.5f}, "
                  f"max |W|/q_P = {max(r[3]['maxW'] for r in rows):.3f}")
    print("  [Asymptotic trend (h0 = 1, F_2)] E[g_P] = "
          + ", ".join(f"{r[3]['Eg']:.5f}@d{r[2]}" for r in all_rows
                      if r[0] == "F_2" and r[1] == "1" and r[2] in (4, 5, 6)))
    print(f"Suite 1 passed ({time.time() - t0:.2f}s).")

# ============================================================================
# SUITE 2: Odd-degree M_{2m+1}(F_2) localization & top-slice sweeps
# ============================================================================

def f2_poly_str(p: int) -> str:
    if p == 0:
        return "0"
    terms = []
    for i in range(p.bit_length() - 1, -1, -1):
        if (p >> i) & 1:
            terms.append("1" if i == 0 else ("T" if i == 1 else f"T^{i}"))
    return "+".join(terms)

def run_suite2():
    print("\n" + "=" * 78)
    print("SUITE 2: Odd-Degree M_{2m+1}(F_2) Localization & Top-Slice Sweeps")
    print("=" * 78)
    t0 = time.time()
    import random
    rng = random.Random(8202)

    # --- 2A. Odd-degree CRT localization vs Berlekamp mu(F)mu(F+1) (m = 2..6, n = 5..13) ---
    print("\n  [2A] Odd-degree F = F_0^2 + T F_1^2 (deg F_1 = m monic, deg F_0 <= m), h_0 = 1:")
    print(f"  {'m':>2s} {'n=2m+1':>6s} {'#tests':>7s} {'mismatch':>9s} {'#F_1 shapes':>12s}  shapes")
    tot_all = 0
    mis_all = 0
    for m in range(2, 7):
        n = 2 * m + 1
        # Build a diverse F_1 pool: irreducibles of degree m, composites, P^2, P^3, P^2*Q
        pool = [p for p in IRREDS_F2[m]]
        for d1 in range(1, m):
            d2 = m - d1
            if d1 <= d2:
                for p1 in IRREDS_F2[d1][:2]:
                    for p2 in IRREDS_F2[d2][:2]:
                        cand = f2_mul(p1, p2)
                        if f2_deg(cand) == m and f2_gcd(cand, f2_deriv(cand)) == 1:
                            pool.append(cand)
        # squarefull shapes P^2 * Q with 2*degP + degQ = m
        for dP in range(1, m):
            dQ = m - 2 * dP
            if dQ >= 1:
                for pP in IRREDS_F2[dP][:1]:
                    for pQ in IRREDS_F2[dQ][:2]:
                        cand = f2_mul(f2_sq(pP), pQ)
                        if f2_deg(cand) == m and f2_gcd(pP, pQ) == 1:
                            pool.append(cand)
            if 3 * dP == m:
                for pP in IRREDS_F2[dP][:1]:
                    pool.append(f2_mul(f2_sq(pP), pP))
        pool = [F1 for F1 in dict.fromkeys(pool)
                if (F1 & 1) and (bin(F1).count("1") % 2 == 1) and f2_deg(F1) == m]
        ntests = 0
        nmis = 0
        for F1 in pool:
            facs = f2_factor(F1)
            for _ in range(40):
                F0 = rng.randrange(0, 1 << (m + 1))
                if f2_gcd(F0, F1) != 1 or f2_gcd(F0 ^ 1, F1) != 1:
                    continue
                F = f2_sq(F0) ^ (f2_sq(F1) << 1)
                Fh = f2_sq(F0 ^ 1) ^ (f2_sq(F1) << 1)
                assert f2_deg(F) == n, f"deg F = {f2_deg(F)} != {n}"
                tv = f2_berlekamp_parity(F) ^ f2_berlekamp_parity(Fh)
                lv = 0
                for P, e in facs:
                    lv ^= f2_psi_local_pe(P, e, F1, F0) ^ f2_psi_local_pe(P, e, F1, F0 ^ 1)
                ntests += 1
                if tv != lv:
                    nmis += 1
        tot_all += ntests
        mis_all += nmis
        print(f"  {m:>2d} {n:>6d} {ntests:>7d} {nmis:>9d} {len(pool):>12d}  "
              f"{', '.join(f2_poly_str(p) for p in pool[:4])}...")
    print(f"  [2A TOTAL] {tot_all} odd-degree tests, {mis_all} mismatches vs Berlekamp mu(F)mu(F+1)")
    assert mis_all == 0

    # --- 2B. Engine cross-check against EVEN-degree k = 1 sweeps ---
    print("\n  [2B] Engine cross-check: EVEN-degree k = 1 sweeps (exact cross-check)")
    even_k1_expected = {3: 4, 4: 0, 5: -12, 6: 0, 7: 148, 8: 24, 9: -40, 10: -176}
    for m in range(3, 11):
        d = m - 1
        a_lo, a_hi, b_lo, b_hi = even_box(m)
        tot = 0
        for F1 in range(1 << d, 1 << (d + 1)):
            if (F1 & 1) == 0 or (bin(F1).count("1") % 2 == 0):
                continue
            tot += eval_slice_sum_f2_box(F1, a_lo, a_hi, b_lo, b_hi)
        ok = "OK" if tot == even_k1_expected[m] else "MISMATCH"
        print(f"    m={m:>2d}, d={d:>2d}: tot = {tot:+6d} (ref: {even_k1_expected[m]:+6d}) {ok}")
        assert tot == even_k1_expected[m], f"Even-degree cross-check failed at m={m}"

    # --- 2C. Exhaustive ODD-degree top-slice sweeps n = 2m+1 = 5..21 ---
    print("\n  [2C] Exhaustive ODD-degree top-slice sweeps S^odd(F_1; m), n = 2m+1 = 5..21:")
    print(f"  {'m':>2s} {'n':>3s} {'N=2^n':>9s} {'tot':>9s} {'tot/N':>11s} {'tot/sqrtN':>10s} "
          f"{'sum|S|/N':>9s} {'rms/2^(m/2)':>11s} {'zero_cop':>10s}")
    odd_rows = []
    for m in range(2, 11):
        n = 2 * m + 1
        a_lo, a_hi, b_lo, b_hi = odd_box(m)
        nA = a_hi - a_lo
        nB = b_hi - b_lo
        assert nA * nB == (1 << (m + 1)), f"box size {nA}*{nB} != 2^{m+1}"
        tot = 0
        sum_abs = 0
        sum_sq = 0
        n_cop = 0
        n_zero = 0
        for F1 in range(1 << m, 1 << (m + 1)):
            if (F1 & 1) == 0 or (bin(F1).count("1") % 2 == 0):
                continue
            n_cop += 1
            sv = eval_slice_sum_f2_box(F1, a_lo, a_hi, b_lo, b_hi)
            tot += sv
            sum_abs += abs(sv)
            sum_sq += sv * sv
            if sv == 0:
                n_zero += 1
        N = 1 << n
        rms = math.sqrt(sum_sq / n_cop) if n_cop else 0.0
        print(f"  {m:>2d} {n:>3d} {N:>9d} {tot:>+9d} {tot/N:>+11.6f} {tot/math.sqrt(N):>+10.3f} "
              f"{sum_abs/N:>9.4f} {rms/(2**(m/2)):>11.3f} {n_zero:>5d}/{n_cop:<4d}")
        odd_rows.append((m, n, N, tot, sum_abs, n_cop, n_zero))
    print(f"Suite 2 passed ({time.time() - t0:.2f}s).")
    return odd_rows


# ============================================================================
# SUITE 3: Exact generating-function DP over prime degrees 1 <= j <= d
#
#   f_w[m]  = sum over y-smooth squarefree monic M of degree m of w^{omega(M)}
#           = [z^m] prod_{deg P <= y} (1 + w z^{deg P})^{N_q(deg P)}
#   g_w[m]  = [z^m] prod_{deg P > y} (1 + w z^{deg P})^{N_q(deg P)}   (w = 1, 4)
#   sqf[h]  = #{monic squarefull H of degree h}
# All recurrences are exact Newton / log-derivative recurrences
#   m * F_m = sum_{i=1}^{m} (i * L_i) F_{m-i},   L = log F,
# evaluated over Z (weights 1, 4, and c = 0.56 = 14/25 scaled by 25^dmax) and
# over Z[sqrt 2] (c = 1/sqrt 2 scaled by 2^K), so every printed count is EXACT
# (the final float is a single correctly-rounded division of exact integers).
# ============================================================================

def mobius(n: int) -> int:
    if n == 1:
        return 1
    mu = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            mu = -mu
        p += 1
    if n > 1:
        mu = -mu
    return mu

def n_irred_table(q: int, dmax: int):
    """Exact N_q(j) = #{monic irreducibles of degree j over F_q[T]} (Mobius inversion)."""
    N = [0] * (dmax + 1)
    for j in range(1, dmax + 1):
        s = 0
        for k in range(1, j + 1):
            if j % k == 0:
                s += mobius(j // k) * (q ** k)
        assert s % j == 0
        N[j] = s // j
    return N

def n_sqfree(q: int, d: int) -> int:
    """Exact #{monic squarefree polys of degree d over F_q[T]} (= 1, q, q^d - q^{d-1})."""
    if d == 0:
        return 1
    if d == 1:
        return q
    return q ** d - q ** (d - 1)

_DIV = {}

def _divs(n: int):
    ds = _DIV.get(n)
    if ds is None:
        ds = [j for j in range(1, n + 1) if n % j == 0]
        _DIV[n] = ds
    return ds

def max_omega(N, y: int, d: int) -> int:
    """Exact maximum of omega_{<=y}(M) over squarefree M of degree <= d (greedy = optimal)."""
    k = 0
    budget = d
    for j in range(1, y + 1):
        if j > budget:
            break
        take = min(N[j], budget // j)
        k += take
        budget -= take * j
    return k

def dp_weighted_int(N, y: int, dmax: int, wts, scale: int = 1):
    """g[m] = scale * sum over y-smooth squarefree monic M of degree m of w^{omega(M)}.

    wts[k] = scale * w^k (integers), so the Newton recurrence is exact in Z:
    scale * m * g[m] = sum_{i=1}^{m} sum_{j | i, j <= y} j N(j) (-1)^{i/j+1} wts[i/j] g[m-i].
    """
    g = [scale]
    for m in range(1, dmax + 1):
        acc = 0
        for i in range(1, m + 1):
            gi = g[m - i]
            if gi == 0:
                continue
            for j in _divs(i):
                if j > y:
                    continue
                k = i // j
                c = j * N[j]
                if not (k & 1):
                    c = -c
                acc += c * wts[k] * gi
        assert acc % (scale * m) == 0, "non-exact division in Z DP"
        g.append(acc // (scale * m))
    return g

def dp_weighted_q2(N, y: int, dmax: int, wa, wb, scale: int = 1):
    """Same DP over Z[sqrt 2]: value (a, b) means scale^{-1}(a + b*sqrt(2)) (exact, no floats)."""
    g = [(scale, 0)]
    for m in range(1, dmax + 1):
        A = 0
        B = 0
        for i in range(1, m + 1):
            ga, gb = g[m - i]
            if ga == 0 and gb == 0:
                continue
            for j in _divs(i):
                if j > y:
                    continue
                k = i // j
                c = j * N[j]
                if not (k & 1):
                    c = -c
                ca = c * wa[k]
                cb = c * wb[k]
                A += ca * ga + 2 * cb * gb
                B += ca * gb + cb * ga
        assert A % (scale * m) == 0 and B % (scale * m) == 0, "non-exact division in Z[sqrt2] DP"
        g.append((A // (scale * m), B // (scale * m)))
    return g

def dp_rough(N, y: int, dmax: int, weight: int):
    """g[m] = sum over y-rough squarefree monic M of degree m of weight^{omega(M)}."""
    g = [1]
    for m in range(1, dmax + 1):
        acc = 0
        for i in range(1, m + 1):
            gi = g[m - i]
            if gi == 0:
                continue
            for j in _divs(i):
                if j <= y:
                    continue
                k = i // j
                c = j * N[j] * (weight ** k)
                if not (k & 1):
                    c = -c
                acc += c * gi
        assert acc % m == 0, "non-exact division in rough DP"
        g.append(acc // m)
    return g

def dp_squarefull(N, dmax: int):
    """sqf[h] = #{monic squarefull polys of degree h}; local factor (1 + x^3)/(1 - x^2)."""
    h = [1]
    for m in range(1, dmax + 1):
        acc = 0
        for i in range(1, m + 1):
            hm = h[m - i]
            if hm == 0:
                continue
            for j in _divs(i):
                if i % (2 * j) == 0:
                    acc += 2 * j * N[j] * hm
                if i % (3 * j) == 0:
                    k = i // (3 * j)
                    c = 3 * j * N[j]
                    if not (k & 1):
                        c = -c
                    acc += c * hm
        assert acc % m == 0, "non-exact division in squarefull DP"
        h.append(acc // m)
    return h

def dp_hist(N, y: int, dmax: int):
    """Exact histogram f[m][k] = #{y-smooth squarefree M of degree m : omega(M) = k}."""
    W = max_omega(N, y, dmax)
    f = [[1]]
    for m in range(1, dmax + 1):
        acc = [0] * (W + 1)
        for i in range(1, m + 1):
            fm = f[m - i]
            top = len(fm) - 1
            for j in _divs(i):
                if j > y:
                    continue
                k = i // j
                if k > W:
                    continue
                c = j * N[j]
                if not (k & 1):
                    c = -c
                hi = top if top < W - k else W - k
                for b in range(0, hi + 1):
                    v = fm[b]
                    if v:
                        acc[b + k] += c * v
        keep = min(W, max_omega(N, y, m)) + 1
        assert all(x == 0 for x in acc[keep:]), "omega support bound violated"
        assert all(x % m == 0 for x in acc[:keep]), "non-exact division in histogram DP"
        f.append([x // m for x in acc[:keep]])
    return f

def brute_counts_f2(d: int, y: int):
    """Brute-force #{monic y-SMOOTH squarefree F of degree d over F_2[T] : omega(F) = k}."""
    cnt = {}
    for F in range(1 << d, 1 << (d + 1)):
        if f2_gcd(F, f2_deriv(F)) != 1:
            continue
        facs = f2_factor(F)
        if any(f2_deg(P) > y for P, _e in facs):
            continue
        k = len(facs)
        cnt[k] = cnt.get(k, 0) + 1
    return cnt

def brute_counts_f4(R, d: int, y: int, irreds):
    """Brute-force #{monic y-SMOOTH squarefree F of degree d over F_4[T] : omega(F) = k}."""
    cnt = {}
    for n in range(R.q ** d):
        F = [(n >> (2 * i)) & 3 for i in range(d)] + [1]
        if len(R.gcd(F, R.deriv(F))) > 1:
            continue
        k = 0
        big = False
        for P, degP in irreds:
            if len(R.divmod(F, P)[1]) == 0:
                if degP > y:
                    big = True
                    break
                k += 1
        if big:
            continue
        cnt[k] = cnt.get(k, 0) + 1
    return cnt

C_SQRT_HALF = 1.0 / math.sqrt(2.0)
C_EMP = 0.56

def run_suite3():
    print("\n" + "=" * 78)
    print("SUITE 3: Exact DP for E[c^{omega_{<=y}}], Rankin Tail & L1 Bound")
    print("=" * 78)
    t0 = time.time()

    # --- 3A. DP self-tests vs brute-force enumeration ---
    print("\n  [3A] DP self-tests (exact Newton recurrences vs brute-force enumeration):")
    N2 = n_irred_table(2, 12)
    N4 = n_irred_table(4, 8)
    nchk = 0
    for d in range(1, 11):
        for y in range(1, d + 1):
            f = dp_hist(N2, y, d)
            got = {k: v for k, v in enumerate(f[d]) if v}
            exp = brute_counts_f2(d, y)
            assert got == exp, f"F_2 histogram mismatch at d={d}, y={y}: {got} vs {exp}"
            nchk += 1
    print(f"    F_2: {nchk} (d, y) pairs (d = 1..10, y = 1..d): exact omega_{{'<=y'}} histograms "
          f"IDENTICAL to brute force")
    R4 = GF2rPolyRing(2, 0b111)
    ir4 = []
    for dg in range(1, 6):
        for n in range(R4.q ** dg):
            P = [(n >> (2 * i)) & 3 for i in range(dg)] + [1]
            if R4.is_irred(P):
                ir4.append((P, dg))
    nchk4 = 0
    for d in range(1, 5):
        for y in range(1, d + 1):
            f = dp_hist(N4, y, d)
            got = {k: v for k, v in enumerate(f[d]) if v}
            exp = brute_counts_f4(R4, d, y, ir4)
            assert got == exp, f"F_4 histogram mismatch at d={d}, y={y}: {got} vs {exp}"
            nchk4 += 1
    print(f"    F_4: {nchk4} (d, y) pairs (d = 1..4, y = 1..d): exact omega_{{'<=y'}} histograms IDENTICAL to brute force")
    # weighted Z / Z[sqrt2] DPs vs the exact histogram (d = 1..10, all y)
    nchk_w = 0
    for d in range(1, 11):
        for y in range(1, d + 1):
            f = dp_hist(N2, y, d)
            hist = f[d]
            K = max_omega(N2, y, d)
            w1 = [1] * (d + 1)
            assert dp_weighted_int(N2, y, d, w1)[d] == sum(hist)
            w4 = [4 ** k for k in range(d + 1)]
            assert dp_weighted_int(N2, y, d, w4)[d] == sum(hist[k] * (4 ** k) for k in range(len(hist)))
            wr = [14 ** k * 25 ** (d - k) for k in range(d + 1)]
            assert dp_weighted_int(N2, y, d, wr, 25 ** d)[d] == sum(hist[k] * 14 ** k * 25 ** (d - k)
                                                                    for k in range(len(hist)))
            K2 = d // 2 + 1
            wa = [(2 ** (K2 - k // 2) if k % 2 == 0 else 0) for k in range(d + 1)]
            wb = [(2 ** (K2 - (k + 1) // 2) if k % 2 == 1 else 0) for k in range(d + 1)]
            ga, gb = dp_weighted_q2(N2, y, d, wa, wb, 2 ** K2)[d]
            assert ga == sum(hist[k] * wa[k] for k in range(len(hist)))
            assert gb == sum(hist[k] * wb[k] for k in range(len(hist)))
            nchk_w += 1
    print(f"    Weighted Z / Z[sqrt2] DPs (w = 1, 4, 14/25, 1/sqrt2) vs histogram: {nchk_w} configs EXACT")
    # squarefull + full-squarefree + smooth/rough split identities
    sqf2 = dp_squarefull(N2, 12)
    assert sqf2[0] == 1 and sqf2[1] == 0 and sqf2[2] == N2[1] and sqf2[3] == N2[1]
    for d in range(1, 11):
        f = dp_hist(N2, d, d)
        assert sum(f[d]) == n_sqfree(2, d), f"sqfree total mismatch at d={d}"
        assert f[d][1] == N2[d]
        assert dp_rough(N2, 0, d, 1)[d] == n_sqfree(2, d)
    print("    Squarefull DP (h = 0..3) + full-squarefree identity sum_k f[d][k] = #sqfree(d): OK")
    for d in range(1, 11):
        for y in range(0, d + 1):
            S = dp_weighted_int(N2, y, d, [1] * (d + 1)) if y > 0 else [1] + [0] * d
            g = dp_rough(N2, y, d, 1)
            tot = sum(S[l] * g[d - l] for l in range(d + 1))
            assert tot == n_sqfree(2, d), f"split identity failed d={d}, y={y}"
    print("    Exact y-smooth / y-rough split identity sum_l S(l) R(d-l) = #sqfree(d) (d=1..10, all y): OK")
    # full omega_{<=y} histogram over ALL squarefree M of degree d vs the convolution
    nchk_full = 0
    for d in range(1, 11):
        for y in range(1, d + 1):
            f = dp_hist(N2, y, d)
            g = dp_rough(N2, y, d, 1)
            got = {}
            for l in range(d + 1):
                for k in range(len(f[l])):
                    if f[l][k]:
                        got[k] = got.get(k, 0) + f[l][k] * g[d - l]
            got = {k: v for k, v in got.items() if v}
            exp = {}
            for F in range(1 << d, 1 << (d + 1)):
                if f2_gcd(F, f2_deriv(F)) != 1:
                    continue
                k = sum(1 for P, _e in f2_factor(F) if f2_deg(P) <= y)
                exp[k] = exp.get(k, 0) + 1
            assert got == exp, f"full histogram mismatch d={d}, y={y}: {got} vs {exp}"
            nchk_full += 1
    print(f"    Full omega_{{<=y}} histogram over ALL squarefree M (convolution vs brute force): "
          f"{nchk_full} configs EXACT")

    # --- 3B. Main exact DP tables ---
    m_list = [20, 40, 60, 80, 100, 140, 200]
    R_list = [4, 6, 8, 10]
    R_extra = [2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20]
    m_extra = [100, 200]
    results = {}
    for q, fname in ((2, "F_2"), (4, "F_4")):
        dmax_all = max(m_list) - 1
        Nq = n_irred_table(q, dmax_all)
        sqf = dp_squarefull(Nq, dmax_all)
        by_y = {}
        for m in m_list:
            for R in R_list:
                by_y.setdefault(m // R, []).append((m, R))
        for m in m_extra:
            for R in R_extra:
                by_y.setdefault(m // R, []).append((m, R))
        # R = round(eps_0 * ln m) audit configs
        r_ln = {}
        for eps in (1.0, 2.0):
            for m in m_list:
                R = max(2, int(round(eps * math.log(m))))
                r_ln[(m, eps)] = R
                by_y.setdefault(m // R, []).append((m, R))
        for y in sorted(by_y):
            dmax = max(m - 1 for m, _ in by_y[y])
            w1 = [1] * (dmax + 1)
            f1 = dp_weighted_int(Nq, y, dmax, w1)
            g1 = dp_rough(Nq, y, dmax, 1)
            g4 = dp_rough(Nq, y, dmax, 4)
            wr = [14 ** k * 25 ** (dmax - k) for k in range(dmax + 1)]
            scale_r = 25 ** dmax
            fr = dp_weighted_int(Nq, y, dmax, wr, scale_r)
            K2 = dmax // 2 + 1
            wa = [(2 ** (K2 - k // 2) if k % 2 == 0 else 0) for k in range(dmax + 1)]
            wb = [(2 ** (K2 - (k + 1) // 2) if k % 2 == 1 else 0) for k in range(dmax + 1)]
            scale_q = 2 ** K2
            fq = dp_weighted_q2(Nq, y, dmax, wa, wb, scale_q)
            for (m, R) in by_y[y]:
                d = m - 1
                Nsq = n_sqfree(q, d)
                cut = m // 2 - 1
                # D_1 = y-smooth part of M_1 (deg P <= y); tail event deg D_1 > floor(m/2) - 1
                tail_num = sum(f1[l] * g1[d - l] for l in range(cut + 1, d + 1))
                # E[c^{omega_{<=y}(M_1)}] over ALL squarefree M_1 of degree d (smooth * rough)
                e_emp = sum(fr[l] * g1[d - l] for l in range(d + 1)) / (scale_r * Nsq)
                ea = sum(fq[l][0] * g1[d - l] for l in range(d + 1))
                eb = sum(fq[l][1] * g1[d - l] for l in range(d + 1))
                e_s2 = (ea + eb * math.sqrt(2.0)) / (scale_q * Nsq)
                e4 = sum(g4[l] * f1[d - l] for l in range(d + 1)) / Nsq
                # combined L1-Plancherel bound over F_1 = M_1 H at k = 1:
                #   |S(F_1)| <= q^{deg M_1} * 4^{omega(D_2)} * prod_{P | D_1} E[g_P]
                num_r = 0
                num_qa = 0
                num_qb = 0
                for h in range(d + 1):
                    if sqf[h] == 0:
                        continue
                    ell = d - h
                    qe = q ** ell
                    wr_ell = sum(fr[l] * g4[ell - l] for l in range(ell + 1))
                    wq_ell = sum(fq[l][0] * g4[ell - l] for l in range(ell + 1))
                    wq_ell_b = sum(fq[l][1] * g4[ell - l] for l in range(ell + 1))
                    num_r += sqf[h] * qe * wr_ell
                    num_qa += sqf[h] * qe * wq_ell
                    num_qb += sqf[h] * qe * wq_ell_b
                den = q ** (m + d)
                B_emp = num_r / (scale_r * den)
                B_s2 = (num_qa + num_qb * math.sqrt(2.0)) / (scale_q * den)
                results[(fname, m, R)] = {
                    "y": y, "d": d, "K": max_omega(Nq, y, d), "Nsq": Nsq,
                    "e_s2": e_s2, "e_emp": e_emp, "tail": tail_num / Nsq,
                    "B_s2": B_s2, "B_emp": B_emp, "E4": e4, "E4crude": 4.0 ** (d // y),
                }

    for fname in ("F_2", "F_4"):
        q = 2 if fname == "F_2" else 4
        print(f"\n  [3B] {fname}: Exact E[c^{{omega_{{<=y}}(M_1)}}] over squarefree M_1 of degree d = m - 1")
        print(f"  {'m':>4s} {'R':>3s} {'y':>4s} {'d':>4s} {'max w':>6s} {'E[c^w] c=1/s2':>14s} {'y^-(1-c)':>10s} "
              f"{'ratio':>8s} {'E[c^w] c=.56':>13s} {'y^-(1-c)':>10s} {'ratio':>8s}")
        for m in m_list:
            for R in R_list:
                r = results[(fname, m, R)]
                y = r["y"]
                p1 = y ** (-(1.0 - C_SQRT_HALF))
                p2 = y ** (-(1.0 - C_EMP))
                print(f"  {m:>4d} {R:>3d} {y:>4d} {r['d']:>4d} {r['K']:>6d} {r['e_s2']:>14.6f} {p1:>10.6f} "
                      f"{r['e_s2']/p1:>8.4f} {r['e_emp']:>13.6f} {p2:>10.6f} {r['e_emp']/p2:>8.4f}")
        print(f"  [3C] {fname}: Exact Rankin tail Pr[deg D_1 > floor(m/2) - 1] and L1-Plancherel bound B(m,R,c)")
        print(f"  {'m':>4s} {'R':>3s} {'y':>4s} {'tail Pr':>12s} {'E[4^w_>y]':>11s} {'4^(d/y)':>9s} "
              f"{'B(c=1/s2)':>11s} {'B(c=.56)':>10s} {'smooth-only':>11s}")
        for m in m_list:
            for R in R_list:
                r = results[(fname, m, R)]
                sm = (1.0 - 1.0 / q) * r["e_s2"] / q
                print(f"  {m:>4d} {R:>3d} {r['y']:>4d} {r['tail']:>12.3e} {r['E4']:>11.4f} "
                      f"{r['E4crude']:>9.1f} {r['B_s2']:>11.4f} {r['B_emp']:>10.4f} {sm:>11.4f}")
        print(f"  [3D] {fname}: Supplementary full R-sweep audit rows (R = 2..20; y = floor(m/R))")
        print(f"  {'m':>4s} {'R':>3s} {'y':>4s} {'tail Pr':>12s} {'E[4^w_>y]':>11s} {'E[c^w]':>9s} "
              f"{'B(c=1/s2)':>11s} {'B(c=.56)':>10s}")
        for m in m_extra:
            for R in R_extra:
                r = results[(fname, m, R)]
                print(f"  {m:>4d} {R:>3d} {r['y']:>4d} {r['tail']:>12.3e} {r['E4']:>11.4f} "
                      f"{r['e_s2']:>9.5f} {r['B_s2']:>11.4f} {r['B_emp']:>10.4f}")
    for fname in ("F_2", "F_4"):
        print(f"  [3I] {fname}: R = round(eps_0 * ln m) audit (the R = eps_0 ln m proposal)")
        print(f"  {'eps_0':>6s} {'m':>4s} {'R':>3s} {'y':>4s} {'tail Pr':>12s} {'E[4^w_>y]':>11s} "
              f"{'B(c=1/s2)':>11s} {'B(c=.56)':>10s}")
        for eps in (1.0, 2.0):
            for m in m_list:
                R = max(2, int(round(eps * math.log(m))))
                r = results[(fname, m, R)]
                print(f"  {eps:>6.1f} {m:>4d} {R:>3d} {r['y']:>4d} {r['tail']:>12.3e} {r['E4']:>11.4f} "
                      f"{r['B_s2']:>11.4f} {r['B_emp']:>10.4f}")
    for fname in ("F_2", "F_4"):
        for m in m_list:
            tails = [results[(fname, m, R)]["tail"] for R in R_list]
            assert all(tails[i] >= tails[i + 1] for i in range(len(tails) - 1)), \
                f"tail not decreasing in R at {fname} m={m}: {tails}"
            B = [results[(fname, m, R)]["B_s2"] for R in R_list]
            assert all(B[i] <= B[i + 1] for i in range(len(B) - 1)), \
                f"combined bound not increasing in R at {fname} m={m}: {B}"
    print("\n  [3E] Monotonicity: tail Pr decreasing in R and B(m,R,c) increasing in R for every m "
          "(both fields): OK")
    bmin = min(results[(f, m, R)]["B_s2"] for f in ("F_2", "F_4") for m in m_list for R in R_list)
    bmin_x = min(results[(f, m, R)]["B_s2"] for f in ("F_2", "F_4") for m in m_extra for R in R_extra)
    bmin_e = min(results[(f, m, R)]["B_emp"] for f in ("F_2", "F_4") for m in m_list for R in R_list)
    print(f"  [3F] Minimum combined L1-Plancherel bound over mandated R in {{4,6,8,10}}: "
          f"B_min(c=1/s2) = {bmin:.4f}, B_min(c=0.56) = {bmin_e:.4f}; "
          f"over the full R-sweep R in {R_extra}: B_min(c=1/s2) = {bmin_x:.4f}")
    # 3G. One exact histogram at scale (F_2, m = 200, R = 4)
    y = 200 // 4
    Nbig = n_irred_table(2, 199)
    f = dp_hist(Nbig, y, 199)
    g1big = dp_rough(Nbig, y, 199, 1)
    print(f"\n  [3G] Exact y-smooth omega histogram at scale (F_2, m = 200, R = 4, y = {y}, d = 199):")
    tot = sum(f[199])
    conv = sum(sum(f[l]) * g1big[199 - l] for l in range(200))
    assert conv == n_sqfree(2, 199), "smooth * rough convolution != #sqfree(199)"
    print("    k      : " + ", ".join(f"{k}" for k in range(len(f[199])) if f[199][k]))
    print("    S_k/N  : " + ", ".join(f"{f[199][k] / tot:.3e}" for k in range(len(f[199])) if f[199][k]))
    print(f"    sum_k S_k = {tot} (exact #y-smooth squarefree of degree 199); "
          f"sum_l S(l) R(199-l) = {conv} = #sqfree(199) (exact)")
    # 3H. Empirical power-law fits of B(m, R, c) and exponential fit of the tail
    for fname in ("F_2", "F_4"):
        pts = [(math.log(R), math.log(m), math.log(results[(fname, m, R)]["B_s2"]))
               for m in (100, 140, 200) for R in R_list]
        A = [[0.0] * 3 for _ in range(3)]
        bvec = [0.0] * 3
        for lr, lm, lb in pts:
            row = [1.0, lr, lm]
            for i in range(3):
                bvec[i] += row[i] * lb
                for j in range(3):
                    A[i][j] += row[i] * row[j]
        # Gaussian elimination on the 3x3 normal equations
        for i in range(3):
            p = max(range(i, 3), key=lambda r: abs(A[r][i]))
            A[i], A[p] = A[p], A[i]
            bvec[i], bvec[p] = bvec[p], bvec[i]
            for r in range(3):
                if r != i:
                    fct = A[r][i] / A[i][i]
                    for c2 in range(3):
                        A[r][c2] -= fct * A[i][c2]
                    bvec[r] -= fct * bvec[i]
        sol = [bvec[i] / A[i][i] for i in range(3)]
        print(f"  [3H] {fname} least-squares fit over the {len(pts)} large-m (m >= 100) mandated configs: "
              f"B(m,R,1/s2) ~ {math.exp(sol[0]):.4f} * R^{sol[1]:.4f} * m^{sol[2]:.4f}")
        loc = math.log(results[(fname, 100, 4)]["B_s2"] / results[(fname, 200, 4)]["B_s2"]) / math.log(2.0)
        print(f"        local m-exponent of B at R = 4 between m = 100 and m = 200: {loc:.4f} "
              f"(theory 1 - 1/sqrt(2) = {1 - C_SQRT_HALF:.4f})")
        e4 = [(R, results[(fname, 200, R)]["E4"]) for R in R_extra if results[(fname, 200, R)]["E4"] > 0]
        xs = [math.log(R) for R, _ in e4]
        ys = [math.log(v) for _, v in e4]
        mx = sum(xs) / len(xs)
        my = sum(ys) / len(ys)
        sl = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
        print(f"        E[4^omega_>y] at m = 200 ~ {math.exp(my - sl * mx):.4f} * R^{sl:.4f} "
              f"(vs crude 4^R = exp(1.3863 R))")
        tl = [(R, results[(fname, 200, R)]["tail"]) for R in R_list]
        tl = [(R, t) for R, t in tl if t > 0]
        if len(tl) >= 2:
            xs = [R for R, _ in tl]
            ys = [math.log(t) for _, t in tl]
            mx = sum(xs) / len(xs)
            my = sum(ys) / len(ys)
            sl = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
            ic = my - sl * mx
            print(f"        tail fit at m = 200: Pr[deg D_1 > m/2 - 1] ~ {math.exp(ic):.4f} * exp({sl:.4f} * R)")
    print(f"Suite 3 passed ({time.time() - t0:.2f}s).")
    return results

# ============================================================================
# SUITE 4: 4-Point & 3-Point Double-Frobenius L1 Walsh Spectrum
# ============================================================================

def f2_walsh_trace_perm(P: int, tabs):
    """perm[u] = n with Tr_P(u a) = <n, a> (standard F_2 dot product) for every a in F_P."""
    qP, mul, inv, tr = tabs
    degP = f2_deg(P)
    perm = []
    for u in range(qP):
        n = 0
        for i in range(degP):
            if tr[mul[u][(1 << i)]]:
                n |= (1 << i)
        perm.append(n)
    assert len(set(perm)) == qP
    return perm

def f2_chi_grid_Lpt(P: int, shifts, tabs):
    """chi_{P, Lpt}(a, b) = (-1)^{sum_j psi_P(a + h00_j, b + h01_j)} (0 on inadmissible points).

    psi_P(A, B) = Tr_P( (B + sigma D)^3 / (D^2 (A + s2 B)) ),  D = sqrt(P'),  s2 = sqrt(T),
    F_0 = a^2 + T b^2 = (a + s2 b)^2,  h_j = h00_j^2 + T h01_j^2,  eta_j = h00_j + s2 h01_j.
    """
    qP, mul, inv, tr = tabs
    degP = f2_deg(P)
    sigma = f2_powmod(2, 1 << (degP - 2), P) if degP >= 2 else f2_divmod(2, P)[1]
    s2 = mul[sigma][sigma]
    Pp = f2_deriv(P)
    D = f2_powmod(Pp, 1 << (degP - 1), P)
    invD2 = f2_inv(Pp, P)
    sigD = mul[sigma][D]
    splits = []
    for h in shifts:
        h00, h01 = f2_split(h)
        h00m = f2_divmod(h00, P)[1]
        h01m = f2_divmod(h01, P)[1]
        eta = h00m ^ mul[s2][h01m]
        splits.append((h00m, h01m, eta))
    etas = [e for _, _, e in splits]
    assert len(set(etas)) == len(etas), f"shifts collide mod P={bin(P)}"
    grid = []
    for b in range(qP):
        nums = []
        for _h00m, h01m, _eta in splits:
            nb = b ^ h01m ^ sigD
            nums.append(mul[mul[nb][nb]][nb])
        sh = mul[s2][b]
        row = [0] * qP
        for a in range(qP):
            u = a ^ sh
            phi = 0
            ok = True
            for (_h00m, _h01m, eta), num in zip(splits, nums):
                uu = u ^ eta
                if uu == 0:
                    ok = False
                    break
                phi ^= mul[mul[num][invD2]][inv[uu]]
            if ok:
                row[a] = 1 if tr[phi] == 0 else -1
        grid.append(row)
    return grid, etas, [(h00m, h01m) for h00m, h01m, _ in splits]

def walsh_trace_2d(grid, qP: int, perm):
    """2D Walsh transform with respect to the TRACE pairing: W(u, v) = sum chi (-1)^{Tr(ua + vb)}."""
    flat = []
    for row in grid:
        flat.extend(row)
    w = list(flat)
    fwht_inplace(w)
    out = [0] * (qP * qP)
    for u in range(qP):
        pu = perm[u]
        for v in range(qP):
            out[u * qP + v] = w[perm[v] * qP + pu]
    return out

SUITE4_TUPLES = [
    ("2pt (0,1)", [0, 1]),
    ("3pt (0,1,T^2)", [0, 1, 4]),
    ("4pt (0,1,T,T+1)", [0, 1, 2, 3]),
    ("4pt (0,1,T^2,T^2+1)", [0, 1, 4, 5]),
    ("4pt (0,1,T^2,T^4)", [0, 1, 4, 16]),
]

def is_f2_subspace(shifts) -> bool:
    """Is the shift tuple (as a subset of F_2[T]) a linear subspace of the F_2-vector space F_2[T]?"""
    s = set(shifts)
    if 0 not in s:
        return False
    return all((x ^ y) in s for x in s for y in s)

def run_suite4():
    print("\n" + "=" * 78)
    print("SUITE 4: 4-Point & 3-Point Double-Frobenius L1 Walsh Spectrum")
    print("=" * 78)
    t0 = time.time()
    rows = []
    n_per = 0
    n_ann = 0
    for degP in (3, 4, 5, 6):
        for P in IRREDS_F2[degP]:
            tabs = f2_ring_tables(P)
            qP, mul, inv, tr = tabs
            perm = f2_walsh_trace_perm(P, tabs)
            for name, shifts in SUITE4_TUPLES:
                grid, etas, sh_m = f2_chi_grid_Lpt(P, shifts, tabs)
                st = spectrum_stats(grid, qP)
                L = len(shifts)
                assert abs(st["chi_nz"] - (1.0 - L / qP)) < 1e-12, "E[g^2] != 1 - L/q_P!"
                assert abs(st["Eg2"] - st["chi_nz"]) < 1e-12
                sub = is_f2_subspace(shifts)
                # (i) exact H-periodicity of chi in the (a, b) variable for subspace tuples
                if sub:
                    for h00m, h01m in sh_m:
                        for b in range(qP):
                            row = grid[b]
                            row2 = grid[b ^ h01m]
                            for a in range(qP):
                                assert row[a] == row2[a ^ h00m], "H-periodicity violated!"
                    n_per += 1
                # (ii) exact support check: supp(W) <= annihilator of H in (F_P)^2
                wt = walsh_trace_2d(grid, qP, perm)
                n_supp = 0
                n_viol = 0
                for u in range(qP):
                    for v in range(qP):
                        if wt[u * qP + v] != 0:
                            n_supp += 1
                            for h00m, h01m in sh_m:
                                if tr[mul[u][h00m] ^ mul[v][h01m]] != 0:
                                    n_viol += 1
                                    break
                if sub:
                    assert n_viol == 0, "support escapes the annihilator of H!"
                    n_ann += 1
                # (iii) Half-Space Annihilation diagnostic: is W(u, v) == 0 whenever Tr(eta_j u) = 1?
                nz_on = [0] * L
                tot_on = [0] * L
                for u in range(qP):
                    for v in range(qP):
                        val = wt[u * qP + v]
                        for j, eta in enumerate(etas):
                            if tr[mul[eta][u]] == 1:
                                tot_on[j] += 1
                                if val != 0:
                                    nz_on[j] += 1
                hs = [nz_on[j] / tot_on[j] if tot_on[j] else None for j in range(L)]
                hs_valid = [x for x in hs if x is not None]
                rows.append({
                    "name": name, "degP": degP, "P": P, "qP": qP, "L": L, "st": st,
                    "hs_max": max(hs_valid) if hs_valid else 0.0,
                    "hs_n": len(hs_valid), "sub": sub, "n_supp": n_supp,
                    "ann_frac": n_supp / (qP * qP),
                })
    print(f"\n  [4.0] Exact structural checks: H-periodicity verified on {n_per} subspace spectra; "
          f"supp(W) <= H^perp verified on {n_ann} subspace spectra (0 violations)")
    print("\n  [4A] Per-(tuple, deg P) aggregate (exact 2D Walsh over F_P x F_P, trace pairing):")
    print(f"  {'tuple':>22s} {'degP':>4s} {'#P':>3s} {'E[g] min':>9s} {'E[g] max':>9s} {'E[g] mean':>9s} "
          f"{'E[g^2]':>8s} {'nz_frac':>8s} {'max|W|/q':>9s} {'#E[g]>=1':>9s} {'HSmax':>7s}")
    for name, shifts in SUITE4_TUPLES:
        for degP in (3, 4, 5, 6):
            sel = [r for r in rows if r["name"] == name and r["degP"] == degP]
            egs = [r["st"]["Eg"] for r in sel]
            nzfs = [r["st"]["nz_frac"] for r in sel]
            mxs = [r["st"]["maxW"] for r in sel]
            print(f"  {name:>22s} {degP:>4d} {len(sel):>3d} {min(egs):>9.5f} {max(egs):>9.5f} "
                  f"{sum(egs)/len(egs):>9.5f} {max(r['st']['Eg2'] for r in sel):>8.5f} "
                  f"{max(nzfs):>8.5f} {max(mxs):>9.3f} {sum(1 for e in egs if e >= 1.0):>9d} "
                  f"{max(r['hs_max'] for r in sel):>7.3f}")
    print("\n  [4B] Per-prime detail (E[g_P] vs 1; HSmax = max over non-vacuous j of the fraction of")
    print("       (u, v) with Tr(eta_j u) = 1 on which W(u, v) != 0; 0.000 = exact half-space annihilation):")
    print(f"  {'tuple':>22s} {'P':>10s} {'q_P':>4s} {'E[g]':>9s} {'E[g^2]':>8s} {'nz_frac':>8s} "
          f"{'max|W|/q':>9s} {'HSmax':>7s} {'#eta':>5s}")
    for name, shifts in SUITE4_TUPLES:
        for r in [r for r in rows if r["name"] == name]:
            st = r["st"]
            print(f"  {name:>22s} {f2_poly_str(r['P']):>10s} {r['qP']:>4d} {st['Eg']:>9.5f} "
                  f"{st['Eg2']:>8.5f} {st['nz_frac']:>8.5f} {st['maxW']:>9.3f} {r['hs_max']:>7.3f} "
                  f"{r['hs_n']:>5d}")
    # 4C. Diagnosis
    print("\n  [4C] Diagnosis of E[g_{P,4pt}] vs 1:")
    for name, shifts in SUITE4_TUPLES:
        sel = [r for r in rows if r["name"] == name]
        egs = [r["st"]["Eg"] for r in sel]
        n_ge1 = sum(1 for e in egs if e >= 1.0)
        hs_all = max(r["hs_max"] for r in sel)
        print(f"    {name:>22s}: max E[g_P] = {max(egs):.6f}, min E[g_P] = {min(egs):.6f}, "
              f"#(E[g] >= 1) = {n_ge1}/{len(sel)}, max half-space support fraction = {hs_all:.4f}")
    all4 = [r for r in rows if r["name"].startswith("4pt")]
    print(f"    ALL 4-point spectra: max E[g_P] = {max(r['st']['Eg'] for r in all4):.6f}, "
          f"#(E[g_P] >= 1) = {sum(1 for r in all4 if r['st']['Eg'] >= 1.0)}/{len(all4)}, "
          f"max nz_frac = {max(r['st']['nz_frac'] for r in all4):.5f}, "
          f"global max |W|/q_P = {max(r['st']['maxW'] for r in all4):.3f}")
    sub4 = [r for r in rows if r["name"] in ("4pt (0,1,T,T+1)", "4pt (0,1,T^2,T^2+1)")]
    print(f"    F_2-SUBSPACE 4-point tuples {{0, h1, h2, h1+h2}}: max E[g_P] = "
          f"{max(r['st']['Eg'] for r in sub4):.6f}, max nz_frac = "
          f"{max(r['st']['nz_frac'] for r in sub4):.5f}, max half-space support fraction = "
          f"{max(r['hs_max'] for r in sub4):.4f}, max |W|/q_P = {max(r['st']['maxW'] for r in sub4):.3f}")
    nonsub4 = [r for r in rows if r["name"] == "4pt (0,1,T^2,T^4)"]
    print(f"    NON-subspace 4-point tuple (0, 1, T^2, T^4): max E[g_P] = "
          f"{max(r['st']['Eg'] for r in nonsub4):.6f}, max nz_frac = "
          f"{max(r['st']['nz_frac'] for r in nonsub4):.5f}, max half-space support fraction = "
          f"{max(r['hs_max'] for r in nonsub4):.4f}, max |W|/q_P = {max(r['st']['maxW'] for r in nonsub4):.3f}")
    print(f"Suite 4 passed ({time.time() - t0:.2f}s).")
    return rows


def main():
    t_start = time.time()
    run_suite1()
    run_suite2()
    run_suite3()
    run_suite4()
    print("\n" + "=" * 78)
    print(f"ALL 4 SUITES PASSED | Total runtime: {time.time() - t_start:.2f}s | EXIT=0")
    print("=" * 78)


if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1:
        for a in sys.argv[1:]:
            {"s1": run_suite1, "s2": run_suite2, "s3": run_suite3, "s4": run_suite4}[a]()
    else:
        main()
