#!/usr/bin/env python3
"""
Part 2: Double-Frobenius Localization, Exact 2D Walsh-Hadamard Cubic-Root Theorem,
         Route A (4-Way Split) & Route B (Type-II / F_1-Averaging) Audit Probe
Pure Python stdlib (python -B -I), zero external dependencies, < 60s, EXIT=0.

Suites:
  Suite 1: Exact Double-Frobenius localization verification (0 mismatches vs Berlekamp mu)
           across q in {2, 4, 8}, h0 = 1 and h0 != 1, k = 1..5, squarefree (cube law)
           and non-squarefree F_1 (P^2, P^3, P^2 Q universal & odd/even local laws).
  Suite 2: Exact 2D Walsh-Hadamard Cubic-Root Theorem (0 mismatches over F_2 and F_4),
           1D/2D Walsh spectra, degenerate-fiber classification (h0 = 1 vs h0 = T, and P^e spikes),
           and complete low-degree k = 1 vanishing audit (m = 4, d = 3 and m = 6, d = 5).
  Suite 3: Exact Kernel-Cutting rank & bound (|S(F_1)| <= 2 * 2^omega * q^{m-K}),
           and Exact Double-Frobenius Artin-Schreier Reciprocity (0 mismatches for 2k < m - deg h0).
  Suite 4: Route A (4-way split full-coprime C-slice ANF audit over F_2 & F_4),
           Route B (Type-II bilinear matrix M(D1, D2) = S(D1*D2; m) at k = 1),
           and exact top-slice k = 1 Chowla sweeps over F_2 (m = 3..11) and F_4 (m = 2..5).
"""

import math
import random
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

IRREDS_F2 = {dd: [p for p in range(1 << dd, 1 << (dd + 1)) if f2_is_irred(p)] for dd in range(1, 11)}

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

def f2_psi_direct_general(F1: int, F0: int) -> int:
    F1sq = f2_sq(F1)
    F1p = f2_deriv(F1)
    F0p = f2_deriv(F0)
    def m2(x, y): return f2_divmod(f2_mul(x, y), F1sq)[1]
    def m1(x, y): return f2_divmod(f2_mul(x, y), F1)[1]
    invF0_2 = f2_inv(F0, F1sq)
    num1 = m2(m2(2, F0p), f2_sq(F0p) ^ (f2_sq(F1p) << 1))
    r1 = f2_res_mod(m2(num1, invF0_2), F1sq)
    invF0sq_1 = f2_inv(f2_sq(F0), F1)
    num2 = m1(8, m1(F1p, f2_sq(F1p)))
    r2 = f2_res_mod(m1(num2, invF0sq_1), F1)
    return r1 ^ r2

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

def f2_psi_dual_simple(Q: int, F0: int, F1: int) -> int:
    """Dual simple-prime phase Tr_Q( sigma * (B + sigma*D)^3 / (B^2 * (C + sigma^2*D)) )."""
    degQ = f2_deg(Q)
    sigma = f2_powmod(2, 1 << (degQ - 2), Q) if degQ >= 2 else f2_divmod(2, Q)[1]
    s2 = f2_divmod(f2_sq(sigma), Q)[1]
    _, B = f2_split(F0)
    C, D = f2_split(F1)
    def mq(x, y): return f2_divmod(f2_mul(x, y), Q)[1]
    def sqq(x): return f2_divmod(f2_sq(x), Q)[1]
    Bm = f2_divmod(B, Q)[1]
    Cm = f2_divmod(C, Q)[1]
    Dm = f2_divmod(D, Q)[1]
    nb = Bm ^ mq(sigma, Dm)
    num = mq(sigma, mq(nb, sqq(nb)))
    den = mq(sqq(Bm), Cm ^ mq(s2, Dm))
    return f2_tr_mod(mq(num, f2_inv(den, Q)), Q)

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

def anf_max_deg(vals, nbits: int) -> int:
    a = list(vals)
    N = 1 << nbits
    for i in range(nbits):
        bit = 1 << i
        for mask in range(N):
            if mask & bit:
                a[mask] ^= a[mask ^ bit]
    maxd = -1
    for mask, v in enumerate(a):
        if v:
            d = mask.bit_count()
            if d > maxd:
                maxd = d
    return maxd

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

    def res_mod(self, num, den) -> int:
        D = len(den) - 1
        if D <= 0:
            return 0
        rem = self.divmod(num, den)[1]
        return rem[D - 1] if len(rem) >= D else 0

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

    def psi_direct_general(self, F1, F0) -> int:
        F1sq = self.sq(F1)
        F1p = self.deriv(F1)
        F0p = self.deriv(F0)
        def m2(x, y): return self.divmod(self.pmul(x, y), F1sq)[1]
        def m1(x, y): return self.divmod(self.pmul(x, y), F1)[1]
        invF0_2 = self.pinv(F0, F1sq)
        num1 = m2(m2([0, 1], F0p), self.add(self.sq(F0p), [0] + self.sq(F1p)))
        r1 = self.res_mod(m2(num1, invF0_2), F1sq)
        invF0sq_1 = self.pinv(self.sq(F0), F1)
        num2 = m1([0, 0, 0, 1], m1(F1p, self.sq(F1p)))
        r2 = self.res_mod(m1(num2, invF0sq_1), F1)
        return self.tr[r1 ^ r2]

# ============================================================================
# Fast exact F_2 slice evaluator using Double-Frobenius localization
# ============================================================================

def eval_slice_sum_f2(F1: int, m_deg: int) -> int:
    if (F1 & 1) == 0 or (bin(F1).count("1") % 2 == 0):
        return 0
    facs = f2_factor(F1)
    if m_deg % 2 == 0:
        a_lo, a_hi = 1 << (m_deg // 2), 1 << (m_deg // 2 + 1)
        b_lo, b_hi = 0, 1 << (m_deg // 2)
    else:
        a_lo, a_hi = 0, 1 << ((m_deg + 1) // 2)
        b_lo, b_hi = 1 << ((m_deg - 1) // 2), 1 << ((m_deg + 1) // 2)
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

# ============================================================================
# SUITE 1: Exact Double-Frobenius Localization Verification (q = 2, 4, 8)
# ============================================================================

def run_suite1():
    print("=" * 78)
    print("SUITE 1: Exact Double-Frobenius Localization Audit (q = 2, 4, 8; k = 1..5)")
    print("=" * 78)
    t0 = time.time()
    rng = random.Random(8001)

    # 1A. F_2: simple primes, composite squarefree, P^2, P^3, P^2*Q, T-divisible, h0 in {1, T, T+1, T^2+T+1}
    f2_cases = [
        [(0b1011, 1)],
        [(0b10011, 1)],
        [(0b100101, 1)],
        [(0b111, 1), (0b1011, 1)],
        [(0b1011, 1), (0b10011, 1)],
        [(0b111, 1), (0b1011, 1), (0b10011, 1)],
        [(0b10, 1), (0b10011, 1)],
        [(0b111, 2)],
        [(0b111, 3)],
        [(0b111, 2), (0b1011, 1)],
        [(0b1011, 2)],
        [(0b10, 2), (0b1011, 1)],
        [(0b10, 3), (0b1011, 1)],
    ]
    tot_f2 = 0
    mis_f2_loc = 0
    mis_f2_gen = 0
    for facs in f2_cases:
        F1 = 1
        for P, e in facs:
            for _ in range(e):
                F1 = f2_mul(F1, P)
        d = f2_deg(F1)
        for h0 in [1, 0b10, 0b11, 0b111]:
            g = d - f2_deg(h0)
            for k in range(1, min(6, g + 1)):
                m_deg = d + k
                for _ in range(15):
                    F0 = (1 << m_deg) | rng.randrange(1 << m_deg)
                    if f2_gcd(F0, F1) != 1 or f2_gcd(F0 ^ h0, F1) != 1:
                        continue
                    F = f2_sq(F0) ^ (f2_sq(F1) << 1)
                    Fh = f2_sq(F0 ^ h0) ^ (f2_sq(F1) << 1)
                    tv = f2_berlekamp_parity(F) ^ f2_berlekamp_parity(Fh)
                    gv = f2_psi_direct_general(F1, F0) ^ f2_psi_direct_general(F1, F0 ^ h0)
                    lv = 0
                    for P, e in facs:
                        lv ^= f2_psi_local_pe(P, e, F1, F0) ^ f2_psi_local_pe(P, e, F1, F0 ^ h0)
                    tot_f2 += 1
                    if tv != gv:
                        mis_f2_gen += 1
                    if tv != lv:
                        mis_f2_loc += 1
    print(f"  [F_2] {tot_f2} tests across k=1..5 (sqfree, P^2, P^3, P^2*Q, T^e*Q; h0=1,T,T+1,T^2+T+1):")
    print(f"        Direct residue mismatches = {mis_f2_gen}, CRT local product mismatches = {mis_f2_loc}")
    assert mis_f2_gen == 0 and mis_f2_loc == 0

    # 1B. F_4 and F_8: simple, composite, P^2, P^3, P^2*Q, h0 = 1 and h0 != 1
    for name, r, irred, cases, h0_list in [
        ("F_4", 2, 0b111,
         [[([2, 1, 1], 1)], [([1, 1, 0, 1], 1)], [([1, 1], 1), ([2, 1, 1], 1)],
          [([0, 1], 1), ([1, 1, 0, 1], 1)], [([2, 1, 1], 2)], [([2, 1, 1], 3)],
          [([1, 1], 2), ([2, 1, 1], 1)]],
         [[1], [2], [0, 1], [1, 1]]),
        ("F_8", 3, 0b1011,
         [[([1, 1, 1], 1)], [([2, 5, 1], 1)], [([1, 1], 1), ([2, 5, 1], 1)],
          [([0, 1], 1), ([1, 1, 1], 1)], [([1, 1, 1], 2)], [([1, 1, 1], 3)],
          [([1, 1], 2), ([1, 1, 1], 1)]],
         [[1], [5], [0, 1], [3, 1]]),
    ]:
        R = GF2rPolyRing(r, irred)
        tot_q = 0; mis_gen = 0; mis_loc = 0
        for facs in cases:
            F1 = [1]
            for P, e in facs:
                for _ in range(e):
                    F1 = R.pmul(F1, P)
            d = R.deg(F1)
            for h0 in h0_list:
                g = d - R.deg(h0)
                for k in range(1, min(4, g + 1)):
                    m_deg = d + k
                    for _ in range(10):
                        F0 = [rng.randrange(R.q) for _ in range(m_deg)] + [1]
                        F0h = R.add(F0, h0)
                        if len(R.gcd(F0, F1)) > 1 or len(R.gcd(F0h, F1)) > 1:
                            continue
                        F = R.add(R.sq(F0), [0] + R.sq(F1))
                        Fh = R.add(R.sq(F0h), [0] + R.sq(F1))
                        tv = R.berlekamp_parity(F) ^ R.berlekamp_parity(Fh)
                        gv = R.psi_direct_general(F1, F0) ^ R.psi_direct_general(F1, F0h)
                        lv = 0
                        for P, e in facs:
                            lv ^= R.psi_local_pe(P, e, F1, F0) ^ R.psi_local_pe(P, e, F1, F0h)
                        tot_q += 1
                        if tv != gv: mis_gen += 1
                        if tv != lv: mis_loc += 1
        print(f"  [{name}] {tot_q} tests (sqfree, P^2, P^3, P^2*Q; h0=1 and h0!=1): "
              f"direct mismatches = {mis_gen}, CRT local mismatches = {mis_loc}")
        assert mis_gen == 0 and mis_loc == 0
    print(f"Suite 1 passed ({time.time() - t0:.2f}s).")

# ============================================================================
# SUITE 2: Exact 2D Walsh-Hadamard Cubic-Root Theorem, Degenerate Fibers,
#          and Complete Low-Degree k = 1 Vanishing Diagnosis
# ============================================================================

def run_suite2():
    print("\n" + "=" * 78)
    print("SUITE 2: Exact 2D Walsh-Hadamard Theorem, 1D/2D Spectra & Low-Degree k=1 Vanishing")
    print("=" * 78)
    t0 = time.time()

    # 2A. Exact 2D Walsh Cubic-Root Formula over F_2 (0 mismatches!)
    tot_uv = 0; mis_uv = 0
    for P in [0b111, 0b1011, 0b10011, 0b100101, 0b1000011]:
        degP = f2_deg(P); qP = 1 << degP
        def mp(x, y): return f2_divmod(f2_mul(x, y), P)[1]
        def sqp(x): return f2_divmod(f2_sq(x), P)[1]
        def sqrtp(x): return f2_powmod(x, 1 << (degP - 1), P)
        def root4p(x): return f2_powmod(x, 1 << (degP - 2), P) if degP >= 2 else x

        sigma = root4p(2); s2 = sqp(sigma)
        Pp = f2_deriv(P); D = sqrtp(Pp); invD2 = f2_inv(Pp, P)
        inv_sqrtD = f2_inv(sqrtp(D), P)
        as_pre = {sqp(g) ^ g: g for g in range(qP)}
        t2s = [sqp(t) for t in range(qP)]
        t3s = [mp(t, t2s[t]) for t in range(qP)]

        for eta in [1, 2]:
            chi = [[0] * qP for _ in range(qP)]
            max_1d_nd = 0; max_1d_deg = 0
            for b in range(qP):
                nb = b ^ mp(sigma, D)
                alpha = mp(mp(eta, mp(nb, sqp(nb))), invD2)
                sh = mp(s2, b)
                row = [0] * qP
                for a in range(qP):
                    uu = a ^ sh
                    if uu == 0 or uu == eta: continue
                    invu = f2_inv(mp(uu, uu ^ eta), P)
                    row[a] = 1 if f2_tr_mod(mp(alpha, invu), P) == 0 else -1
                chi[b] = row
                if eta == 1:
                    w = list(row); fwht_inplace(w)
                    m1 = max(abs(x) for x in w)
                    if nb == 0: max_1d_deg = max(max_1d_deg, m1)
                    else: max_1d_nd = max(max_1d_nd, m1)
            c3 = mp(mp(eta, root4p(eta)), inv_sqrtD)
            pairs = [(u, v) for u in range(qP) for v in range(qP)] if degP <= 4 else [
                ((i * 17 + 3) % qP, (i * 31 + 5) % qP) for i in range(128)
            ]
            max_2d = 0
            for u, v in pairs:
                true_hat = 0
                for b in range(qP):
                    vb = mp(v, b)
                    for a in range(qP):
                        c = chi[b][a]
                        if c:
                            bit = f2_tr_mod(mp(u, a) ^ vb, P)
                            true_hat += c if bit == 0 else -c
                eu = mp(eta, u)
                if f2_tr_mod(eu, P) == 1:
                    pred_hat = 0
                else:
                    gam = as_pre[eu]
                    w = mp(u, s2) ^ v
                    c2 = mp(eta, sqrtp(w))
                    cnt = 0
                    for t in range(qP):
                        zt = mp(c3, t3s[t]) ^ mp(c2, t2s[t])
                        if zt == gam or zt == (gam ^ 1): cnt += 1
                    sign = 1 if f2_tr_mod(mp(w, mp(sigma, D)), P) == 0 else -1
                    pred_hat = sign * qP * (cnt - 2)
                tot_uv += 1
                if true_hat != pred_hat: mis_uv += 1
                if abs(true_hat) > max_2d: max_2d = abs(true_hat)
                assert abs(true_hat) <= 4 * qP
            if eta == 1:
                # Compute full 2D WHT via fast FWHT to report true global max_2D
                flat_w = [list(r) for r in chi]
                for r in flat_w: fwht_inplace(r)
                global_max_2d = 0
                for ui in range(qP):
                    col = [flat_w[b][ui] for b in range(qP)]; fwht_inplace(col)
                    global_max_2d = max(global_max_2d, max(abs(x) for x in col))
                assert max_1d_nd <= 4 * math.sqrt(qP) + 1e-9 and global_max_2d <= 4 * qP
                print(f"  [h0=1] P={bin(P):>9s} (q_P={qP:2d}): max_1D(nondeg)={max_1d_nd:2d} "
                      f"({max_1d_nd/math.sqrt(qP):.2f}*sqrt(qP)), deg_fiber={max_1d_deg:2d}, "
                      f"max_2D(global)={global_max_2d:3d} ({global_max_2d/qP:.2f}*qP)")
    print(f"  Exact 2D Walsh Cubic-Root Theorem: {tot_uv} (u,v) checks, {mis_uv} mismatches!")
    assert mis_uv == 0

    # 2B. Check h0 = T (h01 = 1): ZERO degenerate fibers!
    for P in [0b1011, 0b10011, 0b100101]:
        degP = f2_deg(P); qP = 1 << degP
        def mp(x, y): return f2_divmod(f2_mul(x, y), P)[1]
        def sqp(x): return f2_divmod(f2_sq(x), P)[1]
        sigma = f2_powmod(2, 1 << (degP - 2), P); s2 = sqp(sigma)
        Pp = f2_deriv(P); D = f2_powmod(Pp, 1 << (degP - 1), P); invD2 = f2_inv(Pp, P)
        grid = [[0] * qP for _ in range(qP)]
        max_1d_all = 0
        for b in range(qP):
            nb1 = b ^ mp(sigma, D); nb2 = (b ^ 1) ^ mp(sigma, D)
            a1 = mp(mp(nb1, sqp(nb1)), invD2); a2 = mp(mp(nb2, sqp(nb2)), invD2)
            sh1 = mp(s2, b); sh2 = mp(s2, b ^ 1)
            row = [0] * qP
            for a in range(qP):
                u1 = a ^ sh1; u2 = a ^ sh2
                if u1 == 0 or u2 == 0: continue
                v = mp(a1, f2_inv(u1, P)) ^ mp(a2, f2_inv(u2, P))
                row[a] = 1 if f2_tr_mod(v, P) == 0 else -1
            grid[b] = list(row)
            w = list(row); fwht_inplace(w)
            max_1d_all = max(max_1d_all, max(abs(x) for x in w))
        flat = [list(r) for r in grid]
        for r in flat: fwht_inplace(r)
        max_2d = 0
        for ui in range(qP):
            col = [flat[b][ui] for b in range(qP)]; fwht_inplace(col)
            max_2d = max(max_2d, max(abs(x) for x in col))
        assert max_1d_all <= 4 * math.sqrt(qP) + 1e-9 and max_2d <= 4 * qP
        print(f"  [h0=T] P={bin(P):>9s} (q_P={qP:2d}): max_1D(ALL b, 0 deg fibers)={max_1d_all:2d} "
              f"({max_1d_all/math.sqrt(qP):.2f}*sqrt(qP)), max_2D={max_2d:3d} ({max_2d/qP:.2f}*qP)")

    # 2C. Higher prime power P^e spikes (e = 2, 3): exact (q_P - 2) * q_P^(2e - 2)!
    for P, e in [(0b111, 2), (0b111, 3), (0b1011, 2)]:
        Pe = 1
        for _ in range(e): Pe = f2_mul(Pe, P)
        qPe = 1 << f2_deg(Pe); qP = 1 << f2_deg(P)
        grid = [[0] * qPe for _ in range(qPe)]
        for b in range(qPe):
            for a in range(qPe):
                F0 = f2_sq(a) ^ (f2_sq(b) << 1)
                if f2_gcd(F0, P) != 1 or f2_gcd(F0 ^ 1, P) != 1: continue
                bit = f2_psi_local_pe(P, e, Pe, F0) ^ f2_psi_local_pe(P, e, Pe, F0 ^ 1)
                grid[b][a] = 1 if bit == 0 else -1
        for r in grid: fwht_inplace(r)
        max2d = 0
        for ui in range(qPe):
            col = [grid[b][ui] for b in range(qPe)]; fwht_inplace(col)
            max2d = max(max2d, max(abs(x) for x in col))
        expected_spike = (qP - 2) * (qP ** (2 * e - 2))
        print(f"  [P^e spike] P={bin(P)}^{e} (q_Pe={qPe}): max_2D={max2d}, exact degenerate spike (q_P-2)*q_P^(2e-2) = {expected_spike}")
        assert max2d == expected_spike

    # 2D. Complete Low-Degree Diagnosis at m=4, d=3 and m=6, d=5 + T->T+1 pairing!
    def f2_shift_T1(f: int, d: int) -> int:
        res = 0
        for i in range(d + 1):
            if (f >> i) & 1:
                p = 1
                for _ in range(i): p = f2_mul(p, 0b11)
                res ^= p
        return res

    for m_deg in (4, 6):
        d = m_deg - 1
        lin_zeros = 0; comp_zeros = 0; irred_vals = {}; pair_mismatches = 0
        all_vals = {}
        for F1 in range(1 << d, 1 << (d + 1)):
            sv = eval_slice_sum_f2(F1, m_deg)
            all_vals[F1] = sv
            if (F1 & 1) == 0 or (bin(F1).count("1") % 2 == 0):
                assert sv == 0
                lin_zeros += 1
            elif not f2_is_irred(F1):
                if sv == 0: comp_zeros += 1
            else:
                irred_vals[F1] = sv
        for F1, sv in all_vals.items():
            if all_vals[f2_shift_T1(F1, d)] != sv:
                pair_mismatches += 1
        tot = sum(all_vals.values())
        print(f"  [k=1 Diag m={m_deg}, d={d}] total={tot}, T|(T+1) zeros={lin_zeros}/{1<<d}, "
              f"coprime-composite zeros={comp_zeros}, irred_vals={ {bin(k): v for k, v in irred_vals.items()} }, "
              f"T->T+1 pairing mismatches={pair_mismatches}")
        assert tot == 0 and pair_mismatches == 0
    print(f"Suite 2 passed ({time.time() - t0:.2f}s).")

# ============================================================================
# SUITE 3: Exact Kernel-Cutting Bound & Artin-Schreier Reciprocity
# ============================================================================

def run_suite3():
    print("\n" + "=" * 78)
    print("SUITE 3: Kernel-Cutting Bound & Exact Double-Frobenius Reciprocity")
    print("=" * 78)
    t0 = time.time()

    # 3A. Kernel-Cutting rank & |S(F1)| <= 2 * 2^omega(F1) * 2^(m-K)
    for m_deg, d in [(8, 5), (9, 6), (10, 7), (10, 6), (11, 7)]:
        K = m_deg - d
        mA = m_deg // 2 if m_deg % 2 == 0 else (m_deg + 1) // 2
        L = d - mA
        n_sqf = 0; n_full = 0; max_rat = 0.0
        for F1 in range(1 << d, 1 << (d + 1)):
            if (F1 & 1) == 0 or (bin(F1).count("1") % 2 == 0): continue
            facs = f2_factor(F1)
            if any(e > 1 for _, e in facs) or len(facs) < 2: continue
            omega = len(facs)
            n_sqf += 1
            F1p = f2_deriv(F1)
            rows = []
            for P, _ in facs:
                invF1p = f2_inv(f2_divmod(F1p, P)[1], P)
                row = 0
                for i in range(L):
                    val = f2_divmod(f2_mul(1 << i, invF1p), P)[1]
                    if f2_tr_mod(val, P): row |= (1 << i)
                rows.append(row)
            piv = {}
            for r in rows:
                while r:
                    msb = r.bit_length() - 1
                    if msb in piv: r ^= piv[msb]
                    else: piv[msb] = r; break
            rk = len(piv)
            if rk == omega - 1: n_full += 1
            sv = abs(eval_slice_sum_f2(F1, m_deg))
            # Exact bound with actual rank rk: 4^omega / 2^rk * 2^(m-K)
            exact_bnd = ((1 << (2 * omega)) // (1 << rk)) * (1 << (m_deg - K))
            assert sv <= exact_bnd
            rat = sv / (2 * (1 << omega) * (1 << (m_deg - K)))
            if rat > max_rat: max_rat = rat
        print(f"  [Kernel-Cutting m={m_deg:2d}, d={d}, K={K}] comp-sqfree={n_sqf:2d}, "
              f"full rank (omega-1)={n_full:2d}/{n_sqf:2d}, max |S|/(2*2^w*2^(m-K))={max_rat:.4f}")

    # 3B. Exact Double-Frobenius Artin-Schreier Reciprocity (2k < m - deg h0)
    rng = random.Random(8003)
    tot_rec = 0; mis_rec = 0
    for m_deg, d in [(6, 5), (7, 6), (8, 7), (8, 6), (9, 8), (9, 7)]:
        got = 0
        for _ in range(2500):
            if got >= 30:
                break
            F1 = (1 << d) | rng.randrange(1 << d)
            if f2_gcd(F1, f2_deriv(F1)) != 1: continue
            F0 = (1 << m_deg) | rng.randrange(1 << m_deg)
            F0h = F0 ^ 1
            if f2_gcd(F0, f2_deriv(F0)) != 1 or f2_gcd(F0h, f2_deriv(F0h)) != 1: continue
            if f2_gcd(F0, F1) != 1 or f2_gcd(F0h, F1) != 1: continue
            lhs = 0
            for P, _ in f2_factor(F1):
                lhs ^= f2_psi_local_pe(P, 1, F1, F0) ^ f2_psi_local_pe(P, 1, F1, F0h)
            rhs = 0
            for Q, _ in f2_factor(F0):
                rhs ^= f2_psi_dual_simple(Q, F0, F1)
            for Q2, _ in f2_factor(F0h):
                rhs ^= f2_psi_dual_simple(Q2, F0h, F1)
            tot_rec += 1
            got += 1
            if lhs != rhs:
                mis_rec += 1
    print(f"  [Exact Artin-Schreier Reciprocity (2k < m)] {tot_rec} squarefree (F0, F1) pairs, {mis_rec} mismatches!")
    assert tot_rec >= 100 and mis_rec == 0
    print(f"Suite 3 passed ({time.time() - t0:.2f}s).")

# ============================================================================
# SUITE 4: Route A (4-Way Split ANF), Route B (Bilinear Matrix), & Full
#          Top-Slice k = 1 Sweeps over F_2 (m = 3..11) and F_4 (m = 2..5)
# ============================================================================

def run_suite4():
    print("\n" + "=" * 78)
    print("SUITE 4: Route A (4-Way Split), Route B (Type-II Matrix) & Top-Slice Sweeps")
    print("=" * 78)
    t0 = time.time()

    # 4A. Route A: full-coprime C-slices over F_2 (F0 irred, F0+1 = T*(T+1)*P_{m-2}, C(0)=1, C(1)=D(1)+1)
    for m_deg in (9, 11):
        d = m_deg - 1
        half = d // 2  # C monic deg half; fixing c_0 = 1 and parity of C(1) leaves half-2 free bits!
        nbits = half - 2
        degs = []
        for F0 in range(1 << m_deg, 1 << (m_deg + 1)):
            if not f2_is_irred(F0): continue
            q_rem, r_rem = f2_divmod(F0 ^ 1, 0b110) # T*(T+1) = T^2 + T = 0b110
            if r_rem != 0 or not f2_is_irred(q_rem): continue
            for D in [1, 2, 3, 5]:
                D1 = bin(D).count("1") & 1
                c_vals = []
                for bits in range(1 << nbits):
                    # Construct C monic deg half with c_0 = 1, bits in positions 2..half-1, and c_1 chosen so C(1) = D1^1
                    C_base = (1 << half) | (bits << 2) | 1
                    c1 = (bin(C_base).count("1") & 1) ^ (D1 ^ 1)
                    C = C_base | (c1 << 1)
                    F1 = f2_sq(C) ^ (f2_sq(D) << 1)
                    assert f2_gcd(F0, F1) == 1 and f2_gcd(F0 ^ 1, F1) == 1
                    p1 = f2_berlekamp_parity(f2_sq(F0) ^ (f2_sq(F1) << 1))
                    p2 = f2_berlekamp_parity(f2_sq(F0 ^ 1) ^ (f2_sq(F1) << 1))
                    c_vals.append(p1 ^ p2)
                degs.append(anf_max_deg(c_vals, nbits))
            if len(degs) >= 16: break
        dist = {k: degs.count(k) for k in sorted(set(degs))}
        print(f"  [Route A F_2] m={m_deg:2d}, d={d:2d} ({nbits} free bits in C, {1<<nbits} pts): "
              f"{len(degs)} full-coprime slices, ANF deg dist={dist}")
        if nbits >= 3:
            assert max(degs) >= 3, "Expected high ANF degree (>2) in C!"

    # Also Route A over F_4 (m=5, d=4: F0 and F0+1 BOTH irreducible, C monic deg 2 -> 16 pts = 4 F_2-bits!)
    R4 = GF2rPolyRing(2, 0b111)
    rng = random.Random(8004)
    f4_degs = []
    for _ in range(400):
        F0 = [rng.randrange(4) for _ in range(5)] + [1]
        F0h = R4.add(F0, [1])
        if R4.is_irred(F0) and R4.is_irred(F0h):
            D = [rng.randrange(1, 4), rng.randrange(4)]
            c_vals = []
            for bits in range(16):
                C = [bits & 3, (bits >> 2) & 3, 1]
                F1 = R4.add(R4.sq(C), [0] + R4.sq(D))
                p1 = R4.berlekamp_parity(R4.add(R4.sq(F0), [0] + R4.sq(F1)))
                p2 = R4.berlekamp_parity(R4.add(R4.sq(F0h), [0] + R4.sq(F1)))
                c_vals.append(p1 ^ p2)
            f4_degs.append(anf_max_deg(c_vals, 4))
            if len(f4_degs) >= 8: break
    print(f"  [Route A F_4] m=5, d=4 (4 F_2-bits in C, 16 pts): {len(f4_degs)} full-coprime slices, "
          f"ANF deg dist={ {k: f4_degs.count(k) for k in sorted(set(f4_degs))} }")
    assert len(f4_degs) >= 4 and max(f4_degs) >= 3

    # 4B. Route B: Bilinear Matrix M(D1, D2) = S(D1 * D2; m) at k = 1
    print("  --- Route B: Type-II Bilinear Matrix M(D1, D2) = S(D1 * D2; m) at k = 1 ---")
    for m_deg, d1, d2 in [(8, 3, 4), (9, 4, 4), (10, 4, 5), (11, 5, 5)]:
        D1s = [x for x in range(1 << d1, 1 << (d1 + 1)) if (x & 1) and (bin(x).count("1") % 2 == 1)]
        D2s = [x for x in range(1 << d2, 1 << (d2 + 1)) if (x & 1) and (bin(x).count("1") % 2 == 1)]
        tot = 0; frob_sq = 0; row_sums = []
        for D1 in D1s:
            rs = 0
            for D2 in D2s:
                sv = eval_slice_sum_f2(f2_mul(D1, D2), m_deg)
                tot += sv; rs += sv; frob_sq += sv * sv
            row_sums.append(rs)
        N_pairs = len(D1s) * len(D2s) * (1 << m_deg)
        frob = math.sqrt(frob_sq)
        print(f"  [Bilinear m={m_deg:2d} ({d1}+{d2}, {len(D1s)}x{len(D2s)})] tot={tot:+7d} "
              f"(tot/N={tot/N_pairs:+.5f}, tot/sqrt(N)={tot/math.sqrt(N_pairs):+.3f}), "
              f"||M||_F/sqrt(N)={frob/math.sqrt(N_pairs):.3f}")

    # 4C. Exact Top-Slice k = 1 Sweep over F_2 (m = 3..11, up to N = 2^21!)
    print("  --- Exact Top-Slice k = 1 Chowla Sweep over F_2[T] (h0 = 1, m = 3..11) ---")
    for m_deg in range(3, 12):
        d = m_deg - 1
        tot = 0; sum_abs = 0; sum_sq = 0; n_cop = 0; n_zero = 0
        for F1 in range(1 << d, 1 << (d + 1)):
            if (F1 & 1) == 0 or (bin(F1).count("1") % 2 == 0): continue
            n_cop += 1
            sv = eval_slice_sum_f2(F1, m_deg)
            tot += sv; sum_abs += abs(sv); sum_sq += sv * sv
            if sv == 0: n_zero += 1
        N_tot = 1 << (m_deg + d)
        rms = math.sqrt(sum_sq / n_cop)
        print(f"  [F_2 m={m_deg:2d}, d={d:2d} (N=2^{m_deg+d:2d})] tot={tot:+8d} "
              f"(tot/N={tot/N_tot:+.6f}, tot/sqrt(N)={tot/math.sqrt(N_tot):+.3f}), "
              f"sum|S|/N={sum_abs/N_tot:.4f}, rms/2^(m/2)={rms/(2**(m_deg/2)):.3f}, zero_cop={n_zero}/{n_cop}")

    # 4D. Exact Top-Slice k = 1 Sweep over F_4 (m = 2..4 direct Berlekamp + m = 5 via Double-Frobenius!)
    print("  --- Exact Top-Slice k = 1 Chowla Sweep over F_4[T] (h0 = 1, m = 2..4) ---")
    for m_deg in (2, 3, 4):
        d = m_deg - 1
        tot = 0; sum_abs = 0; nF1 = 1 << (2 * d); nF0 = 1 << (2 * m_deg)
        for f1_bits in range(nF1):
            F1 = [(f1_bits >> (2 * i)) & 3 for i in range(d)] + [1]
            F1sq_T = [0] + R4.sq(F1)
            s = 0
            for f0_bits in range(nF0):
                F0 = [(f0_bits >> (2 * i)) & 3 for i in range(m_deg)] + [1]
                F0h = R4.add(F0, [1])
                if len(R4.gcd(F0, F1)) > 1 or len(R4.gcd(F0h, F1)) > 1: continue
                p1 = R4.berlekamp_parity(R4.add(R4.sq(F0), F1sq_T))
                p2 = R4.berlekamp_parity(R4.add(R4.sq(F0h), F1sq_T))
                s += 1 if p1 == p2 else -1
            tot += s; sum_abs += abs(s)
        N = nF1 * nF0
        print(f"  [F_4 m={m_deg}, d={d} (N=4^{m_deg+d}={N:5d})] tot={tot:+6d} "
              f"(tot/N={tot/N:+.5f}, tot/sqrt(N)={tot/math.sqrt(N):+.3f}), sum|S|/N={sum_abs/N:.4f}")
    print(f"Suite 4 passed ({time.time() - t0:.2f}s).")

if __name__ == "__main__":
    t_start = time.time()
    run_suite1()
    run_suite2()
    run_suite3()
    run_suite4()
    print(f"\nALL DOUBLE-FROBENIUS SUITES PASSED WITH 0 ERRORS ({time.time() - t_start:.2f}s total).")
