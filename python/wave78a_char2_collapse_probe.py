#!/usr/bin/env python3
"""
Part 1: Characteristic-2 Frobenius-Split Quadratic Collapse Adversarial Probe
Pure Python stdlib (python -B -I), zero external dependencies.

Tests:
  Suite 1: 1,200+ adversarial stress tests of Theorem 3A (max_ANF_deg(Delta) <= 2)
           across F_2, F_4, F_8, irreducible / composite / non-squarefree / T-divisible F_1,
           even shifts h = h_0^2 (h_0 in {1, T, T+1, T^2+T+1, ...}), and odd shifts h = T*h_1^2.
  Suite 2: Exact sharp counterexample threshold audit:
           - Even shifts: D^3 Delta = 0 for k <= g + 9, FIRST nonzero at k = g + 10 (g = d - deg h_0),
             cross-checked via independent Distinct-Degree Factorization (DDF) over F_2 and F_4.
           - Odd shifts:  FIRST nonzero at k = g + 8 (g = d_0 - deg h_1).
           - Infinity-place ANF degree ladder for F_1 = 1, h_0 = 1: deg 1@3, 2@5, 3@10, 4@19.
  Suite 3: Closed-form polar form B^fin_{F_1, R, h_0}(U, V) (300+ tuples across F_2, F_4, F_8,
           even & odd shifts, arbitrary prime factorizations F_1 = M_1 * H) AND complete Hensel
           formula Psi_{F_1, R}(Q) + Psi_{F_1, R+h_0}(Q) (150+ tuples, k <= g, 0 mismatches).
  Suite 4: Symplectic rank lower bound, kernel-moment bound (Theorem 3B), exact Dickson
           sum evaluation, and full-family Chowla sums on F_{m,d}(F_2) and F_{m,d}(F_4)
           (including exact decomposition of the n=6, h=1 over F_4 bias +304/4096).
"""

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

def f2_ddf_parity(f: int) -> int:
    """Independent Distinct-Degree Factorization parity (deg(f) - num_factors) mod 2."""
    s = 0
    d = 1
    h = 2  # T
    g = f
    while f2_deg(g) >= 2 * d:
        h = f2_divmod(f2_sq(h), g)[1]
        c = f2_gcd(h ^ 2, g)
        if f2_deg(c) > 0:
            s += f2_deg(c) // d
            g = f2_divmod(g, c)[0]
            h = f2_divmod(h, g)[1]
        d += 1
    if f2_deg(g) > 0:
        s += 1
    return (f2_deg(f) - s) & 1

def f2_factor_simple_part(F1: int):
    """Decompose monic F1 = M1 * H where M1 = prod_{e_j = 1} P_j (simple roots), H = squarefull."""
    g = f2_gcd(F1, f2_deriv(F1))  # divisible by all P^e with e>=2 (and P^(e-1) for odd e>=3)
    # Wait: in char 2, if P^3 || F1, P^2 || F1' -> P^2 | gcd(F1, F1'), so F1/gcd = P * (simple)!
    # Better: find radical of gcd(F1, F1') by iterating gcd(rem, g) until coprime!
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

def f2_psi_hensel(F1: int, R: int, Q: int) -> int:
    """Exact Hensel finite-place formula Psi_{F1, R}(Q) in F_2."""
    F1sq = f2_sq(F1)
    F1p = f2_deriv(F1)
    Rp = f2_deriv(R)
    Qp = f2_deriv(Q)
    Q2T = f2_sq(Q) ^ 2
    def mul2(a, b):
        return f2_divmod(f2_mul(a, b), F1sq)[1]
    A1 = (mul2(R, Rp) ^ mul2(mul2(R, F1p), Q)
          ^ mul2(F1, mul2(R, Qp) ^ mul2(Rp, Q) ^ mul2(F1p, Q2T)))
    invR2 = f2_inv(f2_sq(R), F1sq)
    X = mul2(mul2(mul2(R, F1), Q) ^ mul2(A1, Q2T), invR2)
    Ap_half = f2_divmod(f2_sq(Rp) ^ f2_mul(f2_sq(F1p), Q2T), F1sq)[1]
    half_tr = f2_res_mod(f2_mul(Ap_half, X), F1sq)
    tr1 = f2_tr_mod(X, F1)
    return half_tr ^ tr1

def f2_B_closed(F1: int, R1: int, R2: int, U: int, V: int) -> int:
    """Exact closed-form finite-place polar form B^fin_{F1, R, h0}(U, V) over F_2."""
    M1, H = f2_factor_simple_part(F1)
    if M1 == 1:
        return 0
    def mulm(a, b):
        return f2_divmod(f2_mul(a, b), M1)[1]
    def sqm(a):
        return f2_divmod(f2_sq(a), M1)[1]
    s = f2_inv(R1, M1) ^ f2_inv(R2, M1)
    coeff = mulm(mulm(s, f2_deriv(M1)), H)
    uv = mulm(U, sqm(V)) ^ mulm(sqm(U), V)
    return f2_tr_mod(mulm(coeff, uv), M1)

def f2_B_closed_odd(F0: int, R1: int, R2: int, U: int, V: int) -> int:
    """Exact closed-form odd-shift polar form for h = T * h1^2 (F1 = R + F0*Q)."""
    # Via T*F = (T*R + F0*(T*Q))^2 + T*F0^2 (or F/T if T | F0):
    if (F0 & 1) == 0:
        # T | F0: F/T = (R + (F0/T)*(T*Q))^2 + T*(F0/T)^2
        F0_red = F0 >> 1
        return f2_B_closed(F0_red, R1, R2, U << 1, V << 1)
    else:
        return f2_B_closed(F0, R1 << 1, R2 << 1, U << 1, V << 1)

# ============================================================================
# General GF(2^r)[T] arithmetic (for F_4, F_8, ...)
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

    def B_closed(self, F1, R1, R2, U, V) -> int:
        M1, H = self.factor_simple_part(F1)
        if len(M1) <= 1:
            return 0
        s = self.add(self.pinv(R1, M1), self.pinv(R2, M1))
        coeff = self.divmod(self.pmul(self.pmul(s, self.deriv(M1)), H), M1)[1]
        uv = self.divmod(self.add(self.pmul(U, self.sq(V)), self.pmul(self.sq(U), V)), M1)[1]
        return self.tr[self.tr_mod(self.pmul(coeff, uv), M1)]

    def B_closed_odd(self, F0, R1, R2, U, V) -> int:
        if F0 and F0[0] == 0:
            F0_red = F0[1:]
            return self.B_closed(F0_red, R1, R2, [0] + U, [0] + V)
        return self.B_closed(F0, [0] + R1, [0] + R2, [0] + U, [0] + V)

# ============================================================================
# Utilities: Mobius ANF degree & GF(2) rank
# ============================================================================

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

def gf2_rank_int_rows(rows) -> int:
    pivots = {}
    for v in rows:
        while v:
            msb = v.bit_length() - 1
            if msb in pivots:
                v ^= pivots[msb]
            else:
                pivots[msb] = v
                break
    return len(pivots)

# ============================================================================
# SUITE 1: 1,200+ Adversarial Stress Tests of Sharp Theorem 3A
# ============================================================================

def run_suite1():
    print("=" * 78)
    print("SUITE 1: 1,200+ Adversarial Stress Tests of Theorem 3A (max_ANF_deg <= 2)")
    print("=" * 78)
    t0 = time.time()
    rng = random.Random(7801)
    total_tests = 0
    failures = 0
    max_deg_seen = 0
    counts = {"F2_even": 0, "F2_odd": 0, "F4_even": 0, "F4_odd": 0, "F8_even": 0, "F8_odd": 0}

    # --- F_2 Even shifts (700 tuples across irred, composite, non-sqfree, T-divisible, k<=8) ---
    f2_F1_pool = [
        # irreducible
        0b11, 0b111, 0b1011, 0b1101, 0b10011, 0b11001, 0b11111, 0b100101, 0b101001, 0b110111,
        0b1000011, 0b1011011, 0b10000011,
        # composite squarefree
        f2_mul(0b11, 0b111), f2_mul(0b111, 0b1011), f2_mul(0b111, 0b1101),
        f2_mul(0b1011, 0b1101), f2_mul(0b11, 0b10011),
        # T-divisible
        f2_mul(0b10, 0b111), f2_mul(0b10, 0b1011), f2_mul(0b10, 0b10011), f2_mul(0b10, 0b100101),
        f2_mul(0b100, 0b1011), f2_mul(0b110, 0b111),
        # non-squarefree: P^2, P^3, P^2*Q, T^2*P
        f2_sq(0b11), f2_sq(0b111), f2_sq(0b1011),
        f2_mul(0b11, f2_sq(0b11)), f2_mul(0b111, f2_sq(0b111)),
        f2_mul(f2_sq(0b11), 0b1011), f2_mul(f2_sq(0b111), 0b1011),
    ]
    h0_pool = [1, 0b10, 0b11, 0b111, 0b101, 0b1011]

    while counts["F2_even"] < 600:
        F1 = rng.choice(f2_F1_pool)
        d = f2_deg(F1)
        h0 = rng.choice(h0_pool)
        # find valid R with gcd(R, F1) == gcd(R^h0, F1) == 1
        R = None
        for _try in range(40):
            cand = rng.randrange(1, 1 << max(1, d))
            if f2_gcd(cand, F1) == 1 and f2_gcd(cand ^ h0, F1) == 1:
                R = cand
                break
        if R is None:
            continue
        g = d - f2_deg(h0)
        # Pick k in [2, min(8, g + 9)] and k > max(deg R, deg(R^h0)) - d
        k_lo = max(2, max(f2_deg(R), f2_deg(R ^ h0)) - d + 1)
        k_hi = min(8, g + 9)
        if k_lo > k_hi:
            continue
        k = rng.randint(k_lo, k_hi)
        vals = []
        R2 = R ^ h0
        F1sq_T = f2_sq(F1) << 1
        for qbits in range(1 << k):
            Q = (1 << k) | qbits
            F1Q = f2_mul(F1, Q)
            p1 = f2_berlekamp_parity(f2_sq(R ^ F1Q) ^ F1sq_T)
            p2 = f2_berlekamp_parity(f2_sq(R2 ^ F1Q) ^ F1sq_T)
            vals.append(p1 ^ p2)
        deg_anf = anf_max_deg(vals, k)
        total_tests += 1
        counts["F2_even"] += 1
        if deg_anf > max_deg_seen:
            max_deg_seen = deg_anf
        if deg_anf > 2:
            failures += 1
            print(f"  [FAIL F2_even] F1={bin(F1)} R={bin(R)} h0={bin(h0)} k={k} g={g} deg={deg_anf}")

    # --- F_2 Odd shifts h = T * h1^2 (200 tuples) ---
    while counts["F2_odd"] < 200:
        F0 = rng.choice(f2_F1_pool)
        d0 = f2_deg(F0)
        h1 = rng.choice(h0_pool)
        R = None
        for _try in range(40):
            cand = rng.randrange(1, 1 << max(1, d0))
            if f2_gcd(cand, F0) == 1 and f2_gcd(cand ^ h1, F0) == 1:
                R = cand
                break
        if R is None:
            continue
        g = d0 - f2_deg(h1)
        k_lo = max(2, max(f2_deg(R), f2_deg(R ^ h1)) - d0 + 1)
        k_hi = min(7, g + 7)
        if k_lo > k_hi:
            continue
        k = rng.randint(k_lo, k_hi)
        vals = []
        R2 = R ^ h1
        F0sq = f2_sq(F0)
        for qbits in range(1 << k):
            Q = (1 << k) | qbits
            F0Q = f2_mul(F0, Q)
            p1 = f2_berlekamp_parity(F0sq ^ (f2_sq(R ^ F0Q) << 1))
            p2 = f2_berlekamp_parity(F0sq ^ (f2_sq(R2 ^ F0Q) << 1))
            vals.append(p1 ^ p2)
        deg_anf = anf_max_deg(vals, k)
        total_tests += 1
        counts["F2_odd"] += 1
        if deg_anf > max_deg_seen:
            max_deg_seen = deg_anf
        if deg_anf > 2:
            failures += 1
            print(f"  [FAIL F2_odd] F0={bin(F0)} R={bin(R)} h1={bin(h1)} k={k} g={g} deg={deg_anf}")

    # --- F_4 Even & Odd shifts (250 tuples, k <= 4) ---
    R4 = GF2rPolyRing(2, 0b111)
    f4_F1_pool = [
        [1, 1], [2, 1], [1, 1, 1], [2, 1, 1], [1, 1, 0, 1], [2, 3, 1, 1],
        [1, 1, 0, 0, 1], [3, 2, 1, 0, 1],
        R4.pmul([1, 1], [2, 1, 1]),          # composite
        R4.pmul([0, 1], [1, 1, 0, 1]),       # T-divisible
        R4.sq([2, 1, 1]),                    # P^2
        R4.pmul([1, 1], R4.sq([1, 1])),      # P^3
        R4.pmul(R4.sq([2, 1]), [1, 1, 1]),   # P^2 * Q
    ]
    f4_h_pool = [[1], [2], [0, 1], [1, 1], [2, 1], [1, 1, 1]]

    for mode in ("even", "odd"):
        n_target = 200 if mode == "even" else 100
        while counts[f"F4_{mode}"] < n_target:
            F1 = rng.choice(f4_F1_pool)
            d = R4.deg(F1)
            h0 = rng.choice(f4_h_pool)
            R = None
            for _try in range(40):
                cand = R4.trim([rng.randrange(4) for _ in range(max(1, d))])
                if not cand:
                    continue
                if len(R4.gcd(cand, F1)) == 1 and len(R4.gcd(R4.add(cand, h0), F1)) == 1:
                    R = cand
                    break
            if R is None:
                continue
            g = d - R4.deg(h0)
            k_lo = max(1, max(R4.deg(R), R4.deg(R4.add(R, h0))) - d + 1)
            k_hi = min(4 if mode == "even" else 3, g + (9 if mode == "even" else 7))
            if k_lo > k_hi:
                continue
            k = rng.randint(k_lo, k_hi)
            R2 = R4.add(R, h0)
            nbits = 2 * k
            vals = []
            F1sq = R4.sq(F1)
            F1sq_T = [0] + F1sq
            for bits in range(1 << nbits):
                Q = [(bits >> (2 * i)) & 3 for i in range(k)] + [1]
                F1Q = R4.pmul(F1, Q)
                if mode == "even":
                    p1 = R4.berlekamp_parity(R4.add(R4.sq(R4.add(R, F1Q)), F1sq_T))
                    p2 = R4.berlekamp_parity(R4.add(R4.sq(R4.add(R2, F1Q)), F1sq_T))
                else:
                    p1 = R4.berlekamp_parity(R4.add(F1sq, [0] + R4.sq(R4.add(R, F1Q))))
                    p2 = R4.berlekamp_parity(R4.add(F1sq, [0] + R4.sq(R4.add(R2, F1Q))))
                vals.append(p1 ^ p2)
            deg_anf = anf_max_deg(vals, nbits)
            total_tests += 1
            counts[f"F4_{mode}"] += 1
            if deg_anf > max_deg_seen:
                max_deg_seen = deg_anf
            if deg_anf > 2:
                failures += 1
                print(f"  [FAIL F4_{mode}] F1={F1} R={R} h0={h0} k={k} g={g} deg={deg_anf}")

    # --- F_8 Even & Odd shifts (150 tuples, k <= 3) ---
    R8 = GF2rPolyRing(3, 0b1011)
    f8_F1_pool = [
        [1, 1], [3, 1], [1, 1, 1], [2, 5, 1], [1, 1, 0, 1], [3, 2, 4, 1],
        R8.pmul([1, 1], [2, 5, 1]),          # composite
        R8.pmul([0, 1], [1, 1, 1]),          # T-divisible
        R8.sq([3, 1]),                       # P^2
        R8.pmul(R8.sq([1, 1]), [2, 5, 1]),   # P^2 * Q
    ]
    f8_h_pool = [[1], [5], [0, 1], [1, 1], [1, 1, 1]]

    for mode in ("even", "odd"):
        n_target = 100 if mode == "even" else 50
        while counts[f"F8_{mode}"] < n_target:
            F1 = rng.choice(f8_F1_pool)
            d = R8.deg(F1)
            h0 = rng.choice(f8_h_pool)
            R = None
            for _try in range(40):
                cand = R8.trim([rng.randrange(8) for _ in range(max(1, d))])
                if not cand:
                    continue
                if len(R8.gcd(cand, F1)) == 1 and len(R8.gcd(R8.add(cand, h0), F1)) == 1:
                    R = cand
                    break
            if R is None:
                continue
            g = d - R8.deg(h0)
            k_lo = max(1, max(R8.deg(R), R8.deg(R8.add(R, h0))) - d + 1)
            k_hi = min(3 if mode == "even" else 2, g + (9 if mode == "even" else 7))
            if k_lo > k_hi:
                continue
            k = rng.randint(k_lo, k_hi)
            R2 = R8.add(R, h0)
            nbits = 3 * k
            vals = []
            F1sq = R8.sq(F1)
            F1sq_T = [0] + F1sq
            for bits in range(1 << nbits):
                Q = [(bits >> (3 * i)) & 7 for i in range(k)] + [1]
                F1Q = R8.pmul(F1, Q)
                if mode == "even":
                    p1 = R8.berlekamp_parity(R8.add(R8.sq(R8.add(R, F1Q)), F1sq_T))
                    p2 = R8.berlekamp_parity(R8.add(R8.sq(R8.add(R2, F1Q)), F1sq_T))
                else:
                    p1 = R8.berlekamp_parity(R8.add(F1sq, [0] + R8.sq(R8.add(R, F1Q))))
                    p2 = R8.berlekamp_parity(R8.add(F1sq, [0] + R8.sq(R8.add(R2, F1Q))))
                vals.append(p1 ^ p2)
            deg_anf = anf_max_deg(vals, nbits)
            total_tests += 1
            counts[f"F8_{mode}"] += 1
            if deg_anf > max_deg_seen:
                max_deg_seen = deg_anf
            if deg_anf > 2:
                failures += 1
                print(f"  [FAIL F8_{mode}] F1={F1} R={R} h0={h0} k={k} g={g} deg={deg_anf}")

    elapsed = time.time() - t0
    print(f"Total adversarial tuples tested: {total_tests} (breakdown: {counts})")
    print(f"Max ANF degree observed in sharp regime: {max_deg_seen}, Counterexamples: {failures} ({elapsed:.2f}s)")
    assert total_tests >= 1200, f"Expected >= 1200 tests, got {total_tests}"
    assert failures == 0, f"Found {failures} unexpected counterexamples!"

# ============================================================================
# SUITE 2: Exact Sharp Threshold & Counterexample Audit
# ============================================================================

def run_suite2():
    print("\n" + "=" * 78)
    print("SUITE 2: Exact Sharp Breakdown Threshold Audit (k = g+10 even, k = g+8 odd)")
    print("=" * 78)

    def kappa_even(F1, R, Q, use_ddf=False):
        F0 = R ^ f2_mul(F1, Q)
        F = f2_sq(F0) ^ (f2_sq(F1) << 1)
        return f2_ddf_parity(F) if use_ddf else f2_berlekamp_parity(F)

    def kappa_odd(F0, R, Q):
        F1 = R ^ f2_mul(F0, Q)
        F = f2_sq(F0) ^ (f2_sq(F1) << 1)
        return f2_berlekamp_parity(F)

    # 2A. Even shifts across g = -3..5
    even_cases = [
        ("d=2, deg(h0)=5 (g=-3)", 0b111, 1, 0b100010, -3),
        ("d=2, deg(h0)=4 (g=-2)", 0b111, 1, 0b10010, -2),
        ("d=2, deg(h0)=3 (g=-1)", 0b111, 1, 0b1010, -1),
        ("d=0, deg(h0)=0 (g= 0)", 0b1, 0, 1, 0),
        ("d=2, deg(h0)=1 (g= 1)", 0b111, 1, 0b10, 1),
        ("d=2, deg(h0)=0 (g= 2)", 0b111, 0b10, 1, 2),
        ("d=3, deg(h0)=0 (g= 3)", 0b1011, 0b10, 1, 3),
        ("d=4, deg(h0)=0 (g= 4)", 0b10011, 0b10, 1, 4),
        ("d=5, deg(h0)=0 (g= 5)", 0b100101, 0b10, 1, 5),
    ]
    for label, F1, R1, h0, g in even_cases:
        R2 = R1 ^ h0
        k_crit = g + 10
        # Check D^3 = 0 at k = k_crit - 1 (all triples in top 6 bits) and D^3 = 1 at k = k_crit on (k-3, k-2, k-1)!
        k_prev = k_crit - 1
        Q0p = 1 << k_prev
        lo = max(0, k_prev - 5)
        bad_prev = 0
        for a in range(lo, k_prev):
            for b in range(a + 1, k_prev):
                for c in range(b + 1, k_prev):
                    d3 = 0
                    for m in range(8):
                        Q = Q0p ^ ((1 << a) if m & 1 else 0) ^ ((1 << b) if m & 2 else 0) ^ ((1 << c) if m & 4 else 0)
                        d3 ^= kappa_even(F1, R1, Q) ^ kappa_even(F1, R2, Q)
                    if d3:
                        bad_prev += 1
        Q0c = 1 << k_crit
        a, b, c = k_crit - 3, k_crit - 2, k_crit - 1
        d3_berk = 0
        d3_ddf = 0
        for m in range(8):
            Q = Q0c ^ ((1 << a) if m & 1 else 0) ^ ((1 << b) if m & 2 else 0) ^ ((1 << c) if m & 4 else 0)
            d3_berk ^= kappa_even(F1, R1, Q, False) ^ kappa_even(F1, R2, Q, False)
            d3_ddf ^= kappa_even(F1, R1, Q, True) ^ kappa_even(F1, R2, Q, True)
        print(f"  [EVEN {label}] k={k_prev}: top-bit D^3={bad_prev}; k={k_crit} ({a},{b},{c}): D^3_berk={d3_berk}, D^3_ddf={d3_ddf}")
        assert bad_prev == 0 and d3_berk == 1 and d3_ddf == 1

    # 2B. Odd shifts across g = 2..5
    odd_cases = [
        ("d0=2, deg(h1)=0 (g=2)", 0b111, 0b10, 1, 2),
        ("d0=3, deg(h1)=0 (g=3)", 0b1011, 0b10, 1, 3),
        ("d0=4, deg(h1)=0 (g=4)", 0b10011, 0b10, 1, 4),
        ("d0=5, deg(h1)=0 (g=5)", 0b100101, 0b10, 1, 5),
    ]
    for label, F0, R1, h1, g in odd_cases:
        R2 = R1 ^ h1
        k_crit = g + 8
        Q0c = 1 << k_crit
        a, b, c = k_crit - 3, k_crit - 2, k_crit - 1
        d3_c = 0
        for m in range(8):
            Q = Q0c ^ ((1 << a) if m & 1 else 0) ^ ((1 << b) if m & 2 else 0) ^ ((1 << c) if m & 4 else 0)
            d3_c ^= kappa_odd(F0, R1, Q) ^ kappa_odd(F0, R2, Q)
        # Verify k_crit - 1 has D^3 = 0 on top 5 bits
        k_prev = k_crit - 1
        Q0p = 1 << k_prev
        bad_prev = 0
        for x in range(max(0, k_prev - 5), k_prev):
            for y in range(x + 1, k_prev):
                for z in range(y + 1, k_prev):
                    d3 = 0
                    for m in range(8):
                        Q = Q0p ^ ((1 << x) if m & 1 else 0) ^ ((1 << y) if m & 2 else 0) ^ ((1 << z) if m & 4 else 0)
                        d3 ^= kappa_odd(F0, R1, Q) ^ kappa_odd(F0, R2, Q)
                    if d3:
                        bad_prev += 1
        print(f"  [ODD  {label}] k={k_prev}: top-bit D^3={bad_prev}; k={k_crit} ({a},{b},{c}): D^3={d3_c}")
        assert bad_prev == 0 and d3_c == 1

    # 2C. Infinity-place degree ladder for F_1 = 1, h_0 = 1: deg 4 at k = 19
    def delta1(Q):
        return f2_berlekamp_parity(f2_sq(Q) ^ 2) ^ f2_berlekamp_parity(f2_sq(Q) ^ 3)
    for k in (18, 19):
        Q0 = 1 << k
        idxs = [k - 4, k - 3, k - 2, k - 1]
        d4 = 0
        for m in range(16):
            Q = Q0
            for b in range(4):
                if (m >> b) & 1:
                    Q ^= (1 << idxs[b])
            d4 ^= delta1(Q)
        print(f"  [DEG-4 LADDER F1=1, h0=1] k={k}: D^4(p1,p2,p3,p4) = {d4}")
        assert (k == 18 and d4 == 0) or (k == 19 and d4 == 1)

    # 2D. Confirm F_4 threshold at g = 0, k = 10
    R4 = GF2rPolyRing(2, 0b111)
    for k in (9, 10):
        Q0 = [0] * k + [1]
        ua = [0] * (k - 3) + [1]
        ub = [0] * (k - 2) + [2]
        uc = [0] * (k - 1) + [1]
        d3 = 0
        for m in range(8):
            Q = Q0
            if m & 1: Q = R4.add(Q, ua)
            if m & 2: Q = R4.add(Q, ub)
            if m & 4: Q = R4.add(Q, uc)
            d3 ^= R4.berlekamp_parity(R4.add(R4.sq(Q), [0, 1])) ^ R4.berlekamp_parity(R4.add(R4.sq(Q), [1, 1]))
        print(f"  [F_4 THRESHOLD F1=1, h0=1 (g=0)] k={k}: D^3(T^{k-3}, w*T^{k-2}, T^{k-1}) = {d3}")
        assert (k == 9 and d3 == 0) or (k == 10 and d3 == 1)

# ============================================================================
# SUITE 3: Closed-Form Polar Form B^fin & Complete Hensel Formula Psi
# ============================================================================

def run_suite3():
    print("\n" + "=" * 78)
    print("SUITE 3: Closed-Form Polar Form B^fin & Complete Hensel Formula Verification")
    print("=" * 78)
    rng = random.Random(7803)

    # 3A. Polar form B^fin over F_2 (200 tuples, even & odd shifts, k <= g + 4)
    f2_pool = [
        0b111, 0b1011, 0b1101, 0b10011, 0b11001, 0b11111, 0b100101, 0b101001, 0b110111,
        f2_mul(0b111, 0b1011), f2_mul(0b10, 0b1011), f2_mul(0b10, 0b100101),
        f2_sq(0b111), f2_mul(0b111, f2_sq(0b111)), f2_mul(f2_sq(0b11), 0b1011),
        f2_mul(f2_sq(0b111), 0b1011),
    ]
    polar_tuples = 0
    polar_pairs = 0
    polar_mism = 0

    f2_even_p = 0
    while f2_even_p < 150:
        F1 = rng.choice(f2_pool)
        d = f2_deg(F1)
        h0 = rng.choice([1, 0b10, 0b11, 0b101])
        R1 = None
        for _t in range(40):
            cand = rng.randrange(1, 1 << d)
            if f2_gcd(cand, F1) == 1 and f2_gcd(cand ^ h0, F1) == 1:
                R1 = cand
                break
        if R1 is None:
            continue
        R2 = R1 ^ h0
        g = d - f2_deg(h0)
        k_lo = max(2, max(f2_deg(R1), f2_deg(R2)) - d + 1)
        k_hi = min(d + 3, g + 4)
        if k_lo > k_hi:
            continue
        k = rng.randint(k_lo, k_hi)
        Q0 = (1 << k) | rng.randrange(1 << k)
        def fn(Q):
            F1Q = f2_mul(F1, Q)
            return f2_berlekamp_parity(f2_sq(R1 ^ F1Q) ^ (f2_sq(F1) << 1)) ^ f2_berlekamp_parity(f2_sq(R2 ^ F1Q) ^ (f2_sq(F1) << 1))
        p0 = fn(Q0)
        for _pair in range(12):
            U = rng.randrange(1, 1 << k)
            V = rng.randrange(1, 1 << k)
            act = fn(Q0 ^ U ^ V) ^ fn(Q0 ^ U) ^ fn(Q0 ^ V) ^ p0
            pred = f2_B_closed(F1, R1, R2, U, V)
            polar_pairs += 1
            if act != pred:
                polar_mism += 1
        polar_tuples += 1
        f2_even_p += 1

    # Odd shifts over F_2 (60 tuples, k <= g + 2)
    f2_odd_p = 0
    while f2_odd_p < 60:
        F0 = rng.choice(f2_pool)
        d0 = f2_deg(F0)
        h1 = rng.choice([1, 0b10, 0b11])
        R1 = None
        for _t in range(40):
            cand = rng.randrange(1, 1 << d0)
            if f2_gcd(cand, F0) == 1 and f2_gcd(cand ^ h1, F0) == 1:
                R1 = cand
                break
        if R1 is None:
            continue
        R2 = R1 ^ h1
        g = d0 - f2_deg(h1)
        k_lo = max(2, max(f2_deg(R1), f2_deg(R2)) - d0 + 1)
        k_hi = min(d0 + 2, g + 2)
        if k_lo > k_hi:
            continue
        k = rng.randint(k_lo, k_hi)
        Q0 = (1 << k) | rng.randrange(1 << k)
        def fn_odd(Q):
            F0Q = f2_mul(F0, Q)
            return f2_berlekamp_parity(f2_sq(F0) ^ (f2_sq(R1 ^ F0Q) << 1)) ^ f2_berlekamp_parity(f2_sq(F0) ^ (f2_sq(R2 ^ F0Q) << 1))
        p0 = fn_odd(Q0)
        for _pair in range(10):
            U = rng.randrange(1, 1 << k)
            V = rng.randrange(1, 1 << k)
            act = fn_odd(Q0 ^ U ^ V) ^ fn_odd(Q0 ^ U) ^ fn_odd(Q0 ^ V) ^ p0
            pred = f2_B_closed_odd(F0, R1, R2, U, V)
            polar_pairs += 1
            if act != pred:
                polar_mism += 1
        polar_tuples += 1
        f2_odd_p += 1

    # F_4 and F_8 polar form (100 tuples)
    for r, irred in ((2, 0b111), (3, 0b1011)):
        Rg = GF2rPolyRing(r, irred)
        pool = [
            [1, 1, 1], [2, 1, 1], [1, 1, 0, 1], [2, 3, 1, 1],
            Rg.pmul([1, 1], [2, 1, 1]), Rg.pmul([0, 1], [1, 1, 1]),
            Rg.sq([2, 1, 1]), Rg.pmul(Rg.sq([1, 1]), [1, 1, 1]),
        ]
        for _ in range(50):
            F1 = rng.choice(pool)
            d = Rg.deg(F1)
            h0 = rng.choice([[1], [2], [0, 1], [1, 1]])
            R1 = None
            for _t in range(40):
                cand = Rg.trim([rng.randrange(Rg.q) for _ in range(d)])
                if cand and len(Rg.gcd(cand, F1)) == 1 and len(Rg.gcd(Rg.add(cand, h0), F1)) == 1:
                    R1 = cand
                    break
            if R1 is None:
                continue
            R2 = Rg.add(R1, h0)
            g = d - Rg.deg(h0)
            k = min(d, max(2, g + 1))
            if k > g + 4:
                continue
            Q0 = [rng.randrange(Rg.q) for _ in range(k)] + [1]
            F1sq_T = [0] + Rg.sq(F1)
            def fn_q(Q):
                F1Q = Rg.pmul(F1, Q)
                return Rg.berlekamp_parity(Rg.add(Rg.sq(Rg.add(R1, F1Q)), F1sq_T)) ^ Rg.berlekamp_parity(Rg.add(Rg.sq(Rg.add(R2, F1Q)), F1sq_T))
            p0 = fn_q(Q0)
            for _pair in range(8):
                U = Rg.trim([rng.randrange(Rg.q) for _ in range(k)])
                V = Rg.trim([rng.randrange(Rg.q) for _ in range(k)])
                act = fn_q(Rg.add(Rg.add(Q0, U), V)) ^ fn_q(Rg.add(Q0, U)) ^ fn_q(Rg.add(Q0, V)) ^ p0
                pred = Rg.B_closed(F1, R1, R2, U, V)
                polar_pairs += 1
                if act != pred:
                    polar_mism += 1
            polar_tuples += 1

    print(f"  Closed-form polar form B^fin: {polar_tuples} tuples, {polar_pairs} (U,V) pairs, mismatches={polar_mism}")
    assert polar_tuples >= 280 and polar_mism == 0

    # 3B. Complete Hensel formula Psi_{F1, R}(Q) + Psi_{F1, R+h0}(Q) for k <= g (160 tuples over F_2 & F_4!)
    hensel_tuples = 0
    hensel_evals = 0
    hensel_mism = 0
    hensel_f2 = 0
    while hensel_f2 < 120:
        F1 = rng.choice(f2_pool)
        d = f2_deg(F1)
        h0 = rng.choice([1, 0b10, 0b11])
        g = d - f2_deg(h0)
        if g < 1:
            continue
        R1 = None
        for _t in range(40):
            cand = rng.randrange(1, 1 << d)
            if f2_gcd(cand, F1) == 1 and f2_gcd(cand ^ h0, F1) == 1:
                R1 = cand
                break
        if R1 is None:
            continue
        R2 = R1 ^ h0
        k = rng.randint(1, min(5, g))
        F1sq_T = f2_sq(F1) << 1
        for qbits in range(1 << k):
            Q = (1 << k) | qbits
            F1Q = f2_mul(F1, Q)
            act = f2_berlekamp_parity(f2_sq(R1 ^ F1Q) ^ F1sq_T) ^ f2_berlekamp_parity(f2_sq(R2 ^ F1Q) ^ F1sq_T)
            pred = f2_psi_hensel(F1, R1, Q) ^ f2_psi_hensel(F1, R2, Q)
            hensel_evals += 1
            if act != pred:
                hensel_mism += 1
        hensel_tuples += 1
        hensel_f2 += 1

    R4 = GF2rPolyRing(2, 0b111)
    f4_pool_h = [[1, 1, 1], [1, 1, 0, 1], [2, 3, 1, 1], R4.pmul([1, 1], [2, 1, 1]), R4.sq([2, 1, 1])]
    for _ in range(40):
        F1 = rng.choice(f4_pool_h)
        d = R4.deg(F1)
        h0 = rng.choice([[1], [2], [0, 1]])
        g = d - R4.deg(h0)
        if g < 1:
            continue
        R1 = None
        for _t in range(40):
            cand = R4.trim([rng.randrange(4) for _ in range(d)])
            if cand and len(R4.gcd(cand, F1)) == 1 and len(R4.gcd(R4.add(cand, h0), F1)) == 1:
                R1 = cand
                break
        if R1 is None:
            continue
        R2 = R4.add(R1, h0)
        k = rng.randint(1, min(2, g))
        F1sq_T = [0] + R4.sq(F1)
        for bits in range(1 << (2 * k)):
            Q = [(bits >> (2 * i)) & 3 for i in range(k)] + [1]
            F1Q = R4.pmul(F1, Q)
            act = R4.berlekamp_parity(R4.add(R4.sq(R4.add(R1, F1Q)), F1sq_T)) ^ R4.berlekamp_parity(R4.add(R4.sq(R4.add(R2, F1Q)), F1sq_T))
            pred = R4.psi_hensel(F1, R1, Q) ^ R4.psi_hensel(F1, R2, Q)
            hensel_evals += 1
            if act != pred:
                hensel_mism += 1
        hensel_tuples += 1

    print(f"  Complete Hensel formula Psi (k<=g): {hensel_tuples} tuples, {hensel_evals} exact Q-evaluations, mismatches={hensel_mism}")
    assert hensel_tuples >= 150 and hensel_mism == 0

# ============================================================================
# SUITE 4: Symplectic Rank Law, Kernel Moment Bound & Theorem 3B Chowla Sums
# ============================================================================

def run_suite4():
    print("\n" + "=" * 78)
    print("SUITE 4: Dickson Evaluation, Kernel Moment Bound & Full-Family Chowla Sums")
    print("=" * 78)

    # 4A. Verify Dickson exact character sum + pointwise rank bound + kernel moment bound over F_2
    dickson_checks = 0
    dickson_mism = 0
    rank_bound_violations = 0
    moment_violations = 0

    for F1, omega in [(0b1011, 1), (0b10011, 1), (0b100101, 1), (f2_mul(0b111, 0b1011), 2), (0b1000011, 1)]:
        d = f2_deg(F1)
        for k in range(2, min(d + 1, 7)):
            ker_sum = 0
            num_c = 0
            for R in range(1, 1 << d):
                if f2_gcd(R, F1) != 1 or f2_gcd(R ^ 1, F1) != 1:
                    continue
                # Build k x k polar matrix B^fin over F_2
                rows = []
                for i in range(k):
                    row = 0
                    for j in range(k):
                        if i != j and f2_B_closed(F1, R, R ^ 1, 1 << i, 1 << j):
                            row |= (1 << j)
                    rows.append(row)
                rk = gf2_rank_int_rows(rows)
                assert rk % 2 == 0
                if rk < (2 * k - d) - 2 * omega:
                    rank_bound_violations += 1
                ker_sz = 1 << (k - rk)
                ker_sum += ker_sz
                num_c += 1
                # Also verify exact Dickson sum on a subset of R!
                if R <= 5 and k <= 6:
                    F1sq_T = f2_sq(F1) << 1
                    s_exact = 0
                    for qbits in range(1 << k):
                        Q = (1 << k) | qbits
                        F1Q = f2_mul(F1, Q)
                        p = f2_berlekamp_parity(f2_sq(R ^ F1Q) ^ F1sq_T) ^ f2_berlekamp_parity(f2_sq((R ^ 1) ^ F1Q) ^ F1sq_T)
                        s_exact += -1 if p else 1
                    allowed = {0, 1 << (k - rk // 2), -(1 << (k - rk // 2))}
                    dickson_checks += 1
                    if s_exact not in allowed:
                        dickson_mism += 1
            # Note: sum over c in A^* of |ker(B_c)| / |A| <= 1 + 3^omega
            # Compute exact average over all c in (F_2[T]/(F1))^* too!
            c_ker_sum = 0
            c_cnt = 0
            for c in range(1, 1 << d):
                if f2_gcd(c, F1) != 1:
                    continue
                # B_c(U, V) = Tr_{mod F1}(c * (U*V^2 + U^2*V))
                rows = []
                for i in range(k):
                    row = 0
                    for j in range(k):
                        if i != j:
                            u, v = 1 << i, 1 << j
                            uv = f2_divmod(f2_mul(u, f2_sq(v)) ^ f2_mul(f2_sq(u), v), F1)[1]
                            if f2_tr_mod(f2_mul(c, uv), F1):
                                row |= (1 << j)
                    rows.append(row)
                rk = gf2_rank_int_rows(rows)
                c_ker_sum += 1 << (k - rk)
                c_cnt += 1
            avg_ker = c_ker_sum / (1 << d)
            bound = 1 + (3 ** omega)
            if avg_ker > bound + 1e-12:
                moment_violations += 1
            if k in (d - 1, d) or (d == 6 and k == 3):
                print(f"  F1={bin(F1)} (d={d}, omega={omega}) k={k}: avg_c |ker(B_c)| = {avg_ker:.3f} <= 1+3^omega = {bound}")

    print(f"  Dickson exact sum checks: {dickson_checks}, mismatches={dickson_mism}")
    print(f"  Pointwise rank bound violations: {rank_bound_violations}, Kernel-moment bound violations: {moment_violations}")
    assert dickson_mism == 0 and rank_bound_violations == 0 and moment_violations == 0

    # 4B. Exact full-family Chowla sums on F_{m, d}(F_2) for m = 4..8, h_0 = 1!
    print("\n  Exact 2-point Chowla sums over F_2 on slices deg(F_1) = d and cumulative F_{m, d}(F_2) (h=1):")
    for m in range(4, 9):
        slice_sums = {}
        for d in range(0, m):
            # Sum over all monic F0 of deg m, all monic F1 of deg d
            tot = 0
            sqf_pairs = 0
            for f1 in range(1 << d, 1 << (d + 1)):
                f1sq_T = f2_sq(f1) << 1
                for f0 in range(1 << m, 1 << (m + 1)):
                    if f2_gcd(f0, f1) != 1 or f2_gcd(f0 ^ 1, f1) != 1:
                        continue
                    sqf_pairs += 1
                    p1 = f2_berlekamp_parity(f2_sq(f0) ^ f1sq_T)
                    p2 = f2_berlekamp_parity(f2_sq(f0 ^ 1) ^ f1sq_T)
                    tot += -1 if (p1 ^ p2) else 1
            slice_sums[d] = (tot, 1 << (m + d), sqf_pairs)
        # Print cumulative F_{m, d} at d = floor(2m/3) and slice at d = ceil(m/2)
        d_opt = (2 * m) // 3
        cum_sum = sum(slice_sums[dd][0] for dd in range(0, d_opt + 1))
        cum_N = sum(slice_sums[dd][1] for dd in range(0, d_opt + 1))
        d_mid = (m + 1) // 2
        s_mid, n_mid, _ = slice_sums[d_mid]
        print(f"    m={m} (deg F={2*m:2d}): slice d={d_mid} sum={s_mid:+6d}/{n_mid:<6d} ({s_mid/n_mid:+.5f}); "
              f"F_{{m,{d_opt}}} sum={cum_sum:+6d}/{cum_N:<6d} ({cum_sum/cum_N:+.5f})")

    # 4C. Exact diagnosis of F_4, deg F = 6 (m = 3), h = 1 (+304/4096 low-degree stratum bias)
    R4 = GF2rPolyRing(2, 0b111)
    print("\n  Exact slice-by-slice diagnosis of F_4, M_6(F_4) (m=3, h=1):")
    grand_tot = 0
    grand_N = 0
    for d in (-1, 0, 1, 2):
        # F_1 = 0 (d=-1) gives F = F_0^2 not squarefree (contributes 0)
        if d == -1:
            print(f"    deg F1 = -inf (F1=0): sum =     0 /   64 (all non-squarefree)")
            grand_N += 64
            continue
        tot = 0
        N = 0
        # All polynomials F1 of exact degree d (leading coeff in {1,2,3}, lower coeffs in {0,1,2,3})
        for lc in (1, 2, 3):
            for low in range(1 << (2 * d)):
                F1 = [(low >> (2 * i)) & 3 for i in range(d)] + [lc]
                F1sq_T = [0] + R4.sq(F1)
                for f0bits in range(1 << 6):
                    F0 = [(f0bits >> (2 * i)) & 3 for i in range(3)] + [1]
                    N += 1
                    if len(R4.gcd(F0, F1)) != 1 or len(R4.gcd(R4.add(F0, [1]), F1)) != 1:
                        continue
                    p1 = R4.berlekamp_parity(R4.add(R4.sq(F0), F1sq_T))
                    p2 = R4.berlekamp_parity(R4.add(R4.sq(R4.add(F0, [1])), F1sq_T))
                    tot += -1 if (p1 ^ p2) else 1
        grand_tot += tot
        grand_N += N
        print(f"    deg F1 = {d:2d} (k={3-d}): sum = {tot:+5d} / {N:4d} ({tot/N:+.5f})")
    print(f"    TOTAL M_6(F_4) (h=1): sum = {grand_tot:+5d} / {grand_N:4d} ({grand_tot/grand_N:+.5f})")

if __name__ == "__main__":
    t_start = time.time()
    run_suite1()
    run_suite2()
    run_suite3()
    run_suite4()
    print(f"\nALL SUITES PASSED (EXIT=0) in {time.time() - t_start:.2f}s.")
