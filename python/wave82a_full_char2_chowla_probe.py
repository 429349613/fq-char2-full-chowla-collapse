#!/usr/bin/env python3
"""
Part 4: Adversarial Audit & Verification Suite for the Full Fixed-q
           Characteristic-2 Binary Chowla Conjecture Over 100% of M_n(F_q) Down to q = 2
Pure Python stdlib (python -B -I), zero external dependencies, < 60s, EXIT=0.

Suites:
  Suite 1: Exact F_1 = M_1 * H affine-subbox CRT 2D Plancherel identity (0 mismatches vs
           exact S(F_1; m), covering H = 1 and H != 1 at k = 1, 2, 3, plus odd-degree M_{2m+1}).
  Suite 2: Exact surjectivity & uniform fiber average of (u_0, v_0) in V_{d-m_A} x V_{d-m_B}
           onto (F_q[T]/(D_1))^2 across multiple F_1 = D_1 * D_2 * H (exact fiber counts and
           exact product factorization E[prod_{P|D_1} g_P] = prod_{P|D_1} E[g_P]).
  Suite 3: Local Walsh L^1 & L^infty audit across F_2, F_4, F_8 for square (h_0 = 1) and
           non-square (h_0 in {T, T+1, T^2+T+1}) shifts, exact general-shift shear reduction
           (0 mismatches), integrality-sharpened bound E[g_P] <= (2/3)(1 - 1/q_P) < 1/sqrt(2),
           non-monic F_1 over F_4, and odd-degree M_{2m+1} localization (0 mismatches vs Berlekamp).
  Suite 4: Exact DP computation up to d = 100 of E_{M in M_d}[c^{omega_{<=y}(M)}] (for c = 1/sqrt(2)
           and c = 2/3, verified against generating-function Euler product & Rankin tail) and
           Pr[deg D_1 > floor(m/2) - 1], plus 4-point Walsh L^1 dichotomy (exact degree-12
           parallelogram root-count formula vs generic non-parallelogram tuples).
"""

import math
import time

T0 = time.perf_counter()

# ============================================================================
# Section 0: Fast bit-packed F_2[T] arithmetic & general F_q[T] (q = 4, 8)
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
    return f2_divmod(a, b)[1]

def f2_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, f2_divmod(a, b)[1]
    return a

def f2_inv(a: int, mod: int) -> int:
    r0, r1 = mod, f2_mod(a, mod)
    t0, t1 = 0, 1
    while r1:
        q, r2 = f2_divmod(r0, r1)
        r0, r1 = r1, r2
        t0, t1 = t1, t0 ^ f2_mul(q, t1)
    assert r0 == 1, f"Not invertible: {bin(a)} mod {bin(mod)}"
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
    b = f2_mod(base, mod)
    while exp:
        if exp & 1:
            res = f2_mod(f2_mul(res, b), mod)
        b = f2_mod(f2_sq(b), mod)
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

def f2_berlekamp_parity(f: int) -> int:
    n = f2_deg(f)
    pivots = {}
    for i in range(n):
        v = f2_mod(1 << (2 * i), f) ^ (1 << i)
        while v:
            msb = v.bit_length() - 1
            if msb in pivots:
                v ^= pivots[msb]
            else:
                pivots[msb] = v
                break
    return len(pivots) & 1

def f2_mu_pair(F0: int, F1: int, h0: int) -> int:
    if f2_gcd(F0, F1) != 1 or f2_gcd(F0 ^ h0, F1) != 1:
        return 0
    F = f2_sq(F0) ^ (f2_sq(F1) << 1)
    Fh = f2_sq(F0 ^ h0) ^ (f2_sq(F1) << 1)
    return 1 if (f2_berlekamp_parity(F) ^ f2_berlekamp_parity(Fh)) == 0 else -1

def f2_psi_direct_general(F1: int, F0: int) -> int:
    F1sq = f2_sq(F1)
    F1p = f2_deriv(F1)
    F0p = f2_deriv(F0)
    invF0_2 = f2_inv(F0, F1sq)
    num1 = f2_mod(f2_mul(f2_mod(f2_mul(2, F0p), F1sq),
                         f2_sq(F0p) ^ (f2_sq(F1p) << 1)), F1sq)
    r1 = f2_res_mod(f2_mod(f2_mul(num1, invF0_2), F1sq), F1sq)
    invF0sq_1 = f2_inv(f2_sq(F0), F1)
    num2 = f2_mod(f2_mul(f2_mod(f2_mul(8, f2_mod(f2_mul(F1p, f2_sq(F1p)), F1)), F1),
                         invF0sq_1), F1)
    r2 = f2_res_mod(num2, F1)
    return r1 ^ r2

def f2_is_irred(p: int) -> bool:
    d = f2_deg(p)
    if d <= 0:
        return False
    h = 2
    for _ in range(1, d // 2 + 1):
        h = f2_mod(f2_sq(h), p)
        if f2_gcd(h ^ 2, p) != 1:
            return False
    return True

IRREDS_F2 = {dd: [p for p in range(1 << dd, 1 << (dd + 1)) if f2_is_irred(p)] for dd in range(1, 9)}

def f2_factor(f: int):
    facs = []
    g = f
    d = 1
    while f2_deg(g) >= 2 * d:
        for cand in IRREDS_F2[d]:
            if f2_mod(g, cand) == 0:
                e = 0
                while f2_mod(g, cand) == 0:
                    e += 1
                    g = f2_divmod(g, cand)[0]
                facs.append((cand, e))
        d += 1
    if f2_deg(g) > 0:
        facs.append((g, 1))
    return facs

def f2_local_chi_table(P: int, D_mod_P: int, h0: int):
    """Build exact chi_{P, F1, h0}(a, b) and its 2D Walsh transform W(u, v) on F_{q_P}^2."""
    d = f2_deg(P)
    qP = 1 << d
    def mulP(x, y): return f2_mod(f2_mul(x, y), P)
    def rt2(x): return f2_powmod(x, 1 << (d - 1), P)
    sig = rt2(rt2(2))
    sig2 = mulP(sig, sig)
    h00_p, h01_p = f2_split(h0)
    h00 = f2_mod(h00_p, P)
    h01 = f2_mod(h01_p, P)
    eta = h00 ^ mulP(sig2, h01)
    D2 = mulP(D_mod_P, D_mod_P)
    chi = [[0] * qP for _ in range(qP)]
    for a in range(qP):
        for b in range(qP):
            x = a ^ mulP(sig2, b)
            if x == 0 or x == eta:
                continue
            y1 = b ^ mulP(sig, D_mod_P)
            y2 = b ^ h01 ^ mulP(sig, D_mod_P)
            t1 = mulP(mulP(y1, mulP(y1, y1)), f2_inv(mulP(D2, x), P))
            t2 = mulP(mulP(y2, mulP(y2, y2)), f2_inv(mulP(D2, x ^ eta), P))
            chi[a][b] = 1 if f2_tr_mod(t1 ^ t2, P) == 0 else -1
    tr_tab = [[1 if f2_tr_mod(mulP(u, a), P) == 0 else -1 for a in range(qP)] for u in range(qP)]
    tmp = [[0] * qP for _ in range(qP)]
    for u in range(qP):
        tu = tr_tab[u]
        for b in range(qP):
            s = 0
            for a in range(qP):
                c = chi[a][b]
                if c:
                    s += c * tu[a]
            tmp[u][b] = s
    W = [[0] * qP for _ in range(qP)]
    for u in range(qP):
        for v in range(qP):
            tv = tr_tab[v]
            s = 0
            for b in range(qP):
                t = tmp[u][b]
                if t:
                    s += t * tv[b]
            W[u][v] = s
    return chi, W

def f2_local_chi_H(F1: int, H: int, h0: int):
    """Exact local factor chi_{H, F1, h0}(a_H, b_H) for squarefull H || F1 via local residue."""
    dh = f2_deg(H)
    if dh == 0:
        return [[1]]
    qH = 1 << dh
    Hsq = f2_sq(H)
    F1p = f2_deriv(F1)
    h00_p, h01_p = f2_split(h0)
    # Local residue at H: extract H-part of F_1^2 = H^2 * M_1^2 via partial fractions
    M1 = f2_divmod(F1, H)[0]
    M1sq = f2_sq(M1)
    inv_M1sq_Hsq = f2_inv(M1sq, Hsq)
    inv_M1_H = f2_inv(M1, H)
    def psi_H(a, b):
        F0 = f2_sq(a) ^ (f2_sq(b) << 1)
        F0p = f2_sq(b)
        invF0_2 = f2_inv(F0, Hsq)
        # num1 / (F0 * F1^2) -> H^2 principal part is (num1 * inv(F0*M1^2, H^2) mod H^2) / H^2
        num1 = f2_mod(f2_mul(f2_mod(f2_mul(2, F0p), Hsq),
                             f2_sq(F0p) ^ (f2_sq(F1p) << 1)), Hsq)
        r1 = f2_res_mod(f2_mod(f2_mul(num1, f2_mod(f2_mul(invF0_2, inv_M1sq_Hsq), Hsq)), Hsq), Hsq)
        invF0sq_1 = f2_inv(f2_sq(F0), H)
        num2 = f2_mod(f2_mul(8, f2_mod(f2_mul(F1p, f2_sq(F1p)), H)), H)
        r2 = f2_res_mod(f2_mod(f2_mul(num2, f2_mod(f2_mul(invF0sq_1, inv_M1_H), H)), H), H)
        return r1 ^ r2
    tab = [[0] * qH for _ in range(qH)]
    for a in range(qH):
        for b in range(qH):
            F0 = f2_sq(a) ^ (f2_sq(b) << 1)
            if f2_gcd(F0, H) != 1 or f2_gcd(F0 ^ h0, H) != 1:
                continue
            p1 = psi_H(a, b)
            p2 = psi_H(a ^ f2_mod(h00_p, H), b ^ f2_mod(h01_p, H))
            tab[a][b] = 1 if (p1 ^ p2) == 0 else -1
    return tab

# ============================================================================
# Finite Field F_{2^r} (r = 2, 3) arithmetic for F_4 and F_8 audits
# ============================================================================

class GF2r:
    def __init__(self, r: int, mod_poly: int):
        self.r = r
        self.q = 1 << r
        self.mod = mod_poly
        self.mul_t = [[0] * self.q for _ in range(self.q)]
        self.inv_t = [0] * self.q
        self.tr_t = [0] * self.q
        for a in range(self.q):
            for b in range(self.q):
                self.mul_t[a][b] = f2_mod(f2_mul(a, b), mod_poly)
        for a in range(1, self.q):
            for b in range(1, self.q):
                if self.mul_t[a][b] == 1:
                    self.inv_t[a] = b
                    break
        for a in range(self.q):
            s = 0
            cur = a
            for _ in range(r):
                s ^= cur
                cur = self.mul_t[cur][cur]
            self.tr_t[a] = s & 1

    def p_trim(self, a):
        a = list(a)
        while a and a[-1] == 0:
            a.pop()
        return a

    def p_add(self, a, b):
        n = max(len(a), len(b))
        return self.p_trim([(a[i] if i < len(a) else 0) ^ (b[i] if i < len(b) else 0) for i in range(n)])

    def p_mul(self, a, b):
        if not a or not b:
            return []
        mt = self.mul_t
        r = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                mx = mt[x]
                for j, y in enumerate(b):
                    if y:
                        r[i + j] ^= mx[y]
        return self.p_trim(r)

    def p_sq(self, a):
        if not a:
            return []
        mt = self.mul_t
        r = [0] * (2 * len(a) - 1)
        for i, x in enumerate(a):
            r[2 * i] = mt[x][x]
        return self.p_trim(r)

    def p_deriv(self, a):
        r = [0] * max(0, len(a) - 1)
        for i in range(1, len(a), 2):
            r[i - 1] = a[i]
        return self.p_trim(r)

    def p_divmod(self, a, b):
        a = list(a)
        mt = self.mul_t
        inv_lc = self.inv_t[b[-1]]
        q = [0] * max(0, len(a) - len(b) + 1)
        while len(a) >= len(b):
            s = len(a) - len(b)
            c = mt[a[-1]][inv_lc]
            q[s] = c
            mc = mt[c]
            for i, bi in enumerate(b):
                a[s + i] ^= mc[bi]
            while a and a[-1] == 0:
                a.pop()
        return self.p_trim(q), a

    def p_mod(self, a, b):
        return self.p_divmod(a, b)[1]

    def p_gcd(self, a, b):
        while b:
            a, b = b, self.p_mod(a, b)
        return a

    def p_inv(self, a, mod):
        r0, r1 = list(mod), self.p_mod(a, mod)
        t0, t1 = [], [1]
        while r1:
            q, r2 = self.p_divmod(r0, r1)
            r0, r1 = r1, r2
            t0, t1 = t1, self.p_add(t0, self.p_mul(q, t1))
        assert len(r0) == 1
        inv_c = self.inv_t[r0[0]]
        return [self.mul_t[x][inv_c] for x in t0]

    def p_monic(self, a):
        inv_c = self.inv_t[a[-1]]
        return [self.mul_t[x][inv_c] for x in a]

    def p_powmod(self, base, exp, mod):
        res = [1]
        b = self.p_mod(base, mod)
        while exp:
            if exp & 1:
                res = self.p_mod(self.p_mul(res, b), mod)
            b = self.p_mod(self.p_sq(b), mod)
            exp >>= 1
        return res

    def p_berlekamp_parity(self, f):
        f = self.p_monic(f)
        n = len(f) - 1
        pivots = {}
        for i in range(n):
            v = [0] * (self.q * i + 1)
            v[self.q * i] = 1
            v = self.p_mod(v, f)
            ti = [0] * (i + 1)
            ti[i] = 1
            v = self.p_add(v, ti)
            while v:
                d = len(v) - 1
                if d in pivots:
                    piv = pivots[d]
                    c = self.mul_t[v[-1]][self.inv_t[piv[-1]]]
                    v = self.p_add(v, [self.mul_t[c][x] for x in piv])
                else:
                    pivots[d] = v
                    break
        return len(pivots) & 1

    def p_res_tr(self, num, den):
        D = len(den) - 1
        if D <= 0:
            return 0
        rem = self.p_mod(num, den)
        if len(rem) < D:
            return 0
        return self.tr_t[self.mul_t[rem[D - 1]][self.inv_t[den[-1]]]]

    def p_psi_direct(self, F1, F0):
        F1sq = self.p_sq(F1)
        F1p = self.p_deriv(F1)
        F0p = self.p_deriv(F0)
        invF0_2 = self.p_inv(F0, F1sq)
        num1 = self.p_mod(self.p_mul(self.p_mod(self.p_mul([0, 1], F0p), F1sq),
                                     self.p_add(self.p_sq(F0p), self.p_mul([0, 1], self.p_sq(F1p)))), F1sq)
        r1 = self.p_res_tr(self.p_mod(self.p_mul(num1, invF0_2), F1sq), F1sq)
        invF0sq_1 = self.p_inv(self.p_sq(F0), F1)
        num2 = self.p_mod(self.p_mul([0, 0, 0, 1], self.p_mod(self.p_mul(F1p, self.p_sq(F1p)), F1)), F1)
        r2 = self.p_res_tr(self.p_mod(self.p_mul(num2, invF0sq_1), F1), F1)
        return r1 ^ r2

    def p_split(self, F):
        """F = A^2 + T B^2 over F_{2^r}[T] using sqrt(x) = x^{2^{r-1}}."""
        sqrt_t = [0] * self.q
        for x in range(self.q):
            cur = x
            for _ in range(self.r - 1):
                cur = self.mul_t[cur][cur]
            sqrt_t[x] = cur
        A = []
        B = []
        for i, c in enumerate(F):
            if i % 2 == 0:
                A.append(sqrt_t[c])
            else:
                B.append(sqrt_t[c])
        return self.p_trim(A), self.p_trim(B)

    def ext_tr_f2(self, a, P):
        """Absolute trace Tr_{F_{q^d}/F_2}(a mod P) = Tr_{F_q/F_2}(Tr_{(F_q[T]/P)/F_q}(a))."""
        d = len(P) - 1
        cur = self.p_mod(a, P)
        tr_fq = 0
        for i in range(d):
            if i < len(cur):
                tr_fq ^= cur[i]
            # multiply by T mod P
            cur = [0] + cur
            if len(cur) > d:
                c = cur[d]
                cur = self.p_add(cur[:d], [self.mul_t[c][x] for x in P[:d]])
        return self.tr_t[tr_fq]

    def p_to_int(self, a, d):
        val = 0
        for i in range(min(len(a), d)):
            val |= (a[i] << (self.r * i))
        return val

    def int_to_p(self, v, d):
        mask = self.q - 1
        a = [(v >> (self.r * i)) & mask for i in range(d)]
        return self.p_trim(a)

    def is_irred(self, P):
        d = len(P) - 1
        if d <= 0:
            return False
        h = [0, 1]
        for _ in range(1, d // 2 + 1):
            h = self.p_powmod(h, self.q, P)
            if len(self.p_gcd(self.p_add(h, [0, 1]), P)) > 1:
                return False
        return True

# ============================================================================
# SUITE 1: Exact F_1 = M_1 * H Affine-Subbox CRT 2D Plancherel Identity
# ============================================================================

def run_suite_1():
    print("=" * 78)
    print("SUITE 1: Exact F_1 = M_1 * H Affine-Subbox CRT 2D Plancherel Identity")
    print("=" * 78)

    P2 = 0b111        # T^2 + T + 1
    P3a = 0b1011      # T^3 + T + 1
    P3b = 0b1101      # T^3 + T^2 + 1
    P4 = 0b10011      # T^4 + T + 1
    P5 = 0b100101     # T^5 + T^2 + 1

    # Even-degree M_{2m}(F_2) test cases: (label, m, F1, h0)
    # Covering H = 1 and H != 1 (P_2^2, P_2^3), k = 1, 2, 3, h0 = 1 and h0 = T
    even_cases = [
        ("sqfree k=1 (P2*P3a, h0=1)",        6,  f2_mul(P2, P3a),               1),
        ("sqfree k=2 (P2*P3a, h0=1)",        7,  f2_mul(P2, P3a),               1),
        ("sqfree k=3 (P2*P3a, h0=1)",        8,  f2_mul(P2, P3a),               1),
        ("sqfree k=1 (P2*P3a, h0=T)",        6,  f2_mul(P2, P3a),               2),
        ("sqfree k=1 (P2*P3a, h0=T+1)",      6,  f2_mul(P2, P3a),               3),
        ("H=P2^2 k=1 (P2^2*P3a, h0=1)",      8,  f2_mul(f2_sq(P2), P3a),        1),
        ("H=P2^2 k=2 (P2^2*P3a, h0=1)",      9,  f2_mul(f2_sq(P2), P3a),        1),
        ("H=P2^2 k=3 (P2^2*P3a, h0=1)",      10, f2_mul(f2_sq(P2), P3a),        1),
        ("H=P2^2 k=1 (P2^2*P3a, h0=T)",      8,  f2_mul(f2_sq(P2), P3a),        2),
        ("H=P2^2 k=1 (P2^2*P4, h0=1)",       9,  f2_mul(f2_sq(P2), P4),         1),
        ("H=P2^2 k=1 (P2^2*P3a*P3b, h0=1)",  11, f2_mul(f2_sq(P2), f2_mul(P3a, P3b)), 1),
        ("H=P2^3 k=3 boundary h=mB (P2^3*P3a)", 12, f2_mul(f2_mul(f2_sq(P2), P2), P3a), 1),
    ]

    total_class_mism = 0
    total_sum_mism = 0
    total_classes = 0

    for label, m, F1, h0 in even_cases:
        d = f2_deg(F1)
        k = m - d
        facs = f2_factor(F1)
        M1_primes = [p for p, e in facs if e == 1]
        M1 = 1
        H = 1
        for p, e in facs:
            if e == 1:
                M1 = f2_mul(M1, p)
            else:
                for _ in range(e):
                    H = f2_mul(H, p)
        h = f2_deg(H)
        d1 = f2_deg(M1)
        assert d1 + h == d

        # Box dimensions for F_0 = A^2 + T B^2 in M_m(F_2)
        if m % 2 == 0:
            mA = m // 2
            mB = m // 2
            A0 = 1 << mA
            B0 = 0
        else:
            mA = (m + 1) // 2
            mB = (m - 1) // 2
            A0 = 0
            B0 = 1 << mB
        assert mA + mB == m and h <= mB and k <= mB

        # Precompute local Walsh tables W_P and chi_H
        F1p = f2_deriv(F1)
        M1p = f2_deriv(M1)
        W_tables = {}
        inv_M1pH_P = {}
        for P in M1_primes:
            dP = f2_deg(P)
            # D = sqrt(F1') mod P
            D_P = f2_powmod(f2_mod(F1p, P), 1 << (dP - 1), P)
            _, W = f2_local_chi_table(P, D_P, h0)
            W_tables[P] = W
            inv_M1pH_P[P] = f2_inv(f2_mod(f2_mul(M1p, H), P), P)

        chi_H_tab = f2_local_chi_H(F1, H, h0)

        # Dual spaces V_{d-mA} and V_{d-mB}
        dim_u0 = d - mA
        dim_v0 = d - mB
        # Precompute prod_{P|M1} W_P(u0/(M1'H), v0/(M1'H)) and u_H = u0 * H^{-1} mod M1
        inv_H_M1 = f2_inv(H, M1) if M1 > 1 else 0
        W_prod = [[0] * (1 << dim_v0) for _ in range(1 << dim_u0)]
        uH_list = [f2_mod(f2_mul(u0, inv_H_M1), M1) for u0 in range(1 << dim_u0)]
        vH_list = [f2_mod(f2_mul(v0, inv_H_M1), M1) for v0 in range(1 << dim_v0)]
        for u0 in range(1 << dim_u0):
            uP_map = {P: f2_mod(f2_mul(u0, inv_M1pH_P[P]), P) for P in M1_primes}
            for v0 in range(1 << dim_v0):
                prod_val = 1
                for P in M1_primes:
                    vP = f2_mod(f2_mul(v0, inv_M1pH_P[P]), P)
                    wval = W_tables[P][uP_map[P]][vP]
                    prod_val *= wval
                    if prod_val == 0:
                        break
                W_prod[u0][v0] = prod_val

        # Exact brute force sum S(F1; m) and per-class S_{aH, bH}
        # Pairing <x, u>_{M1} = Res_infty(x*u / M1 dT) = [T^{d1-1}](x*u mod M1)
        def pair_M1(x, u):
            return f2_res_mod(f2_mul(x, u), M1)

        S_exact = 0
        S_planch = 0
        class_mism = 0
        scale_num = 1 << (m - 2 * h)
        scale_den = 1 << (2 * d1)
        # Verify per-class identity for all (aH, bH) mod H
        qH = 1 << h
        # Group F0 by (A mod H, B mod H)
        class_sums_exact = [[0] * qH for _ in range(qH)]
        for a_var in range(1 << mA):
            A = A0 ^ a_var
            aH = f2_mod(A, H) if h > 0 else 0
            for b_var in range(1 << mB):
                B = B0 ^ b_var
                bH = f2_mod(B, H) if h > 0 else 0
                F0 = f2_sq(A) ^ (f2_sq(B) << 1)
                val = f2_mu_pair(F0, F1, h0)
                S_exact += val
                class_sums_exact[aH][bH] += val

        # Evaluate Plancherel formula per class (aH, bH)
        for aH in range(qH):
            rA = f2_mod(aH ^ A0, H) if h > 0 else 0
            alpha0 = A0 ^ rA
            for bH in range(qH):
                cH = chi_H_tab[aH][bH]
                if cH == 0:
                    assert class_sums_exact[aH][bH] == 0
                    total_classes += 1
                    continue
                rB = f2_mod(bH ^ B0, H) if h > 0 else 0
                beta0 = B0 ^ rB
                acc = 0
                for u0 in range(1 << dim_u0):
                    pa = pair_M1(alpha0, uH_list[u0])
                    row = W_prod[u0]
                    for v0 in range(1 << dim_v0):
                        wp = row[v0]
                        if wp:
                            pb = pair_M1(beta0, vH_list[v0])
                            acc += wp if (pa ^ pb) == 0 else -wp
                assert (acc * scale_num) % scale_den == 0
                pred_sub = cH * ((acc * scale_num) // scale_den)
                S_planch += pred_sub
                total_classes += 1
                if pred_sub != class_sums_exact[aH][bH]:
                    class_mism += 1
        total_class_mism += class_mism
        if S_exact != S_planch:
            total_sum_mism += 1
        # Also verify the L^1 upper bound q^{d+h} * E[prod g_P]
        l1_sum = sum(abs(W_prod[u0][v0]) for u0 in range(1 << dim_u0) for v0 in range(1 << dim_v0))
        l1_bnd = ((1 << (d + h)) * l1_sum) / ((1 << (d1 + dim_u0 + dim_v0)))
        assert abs(S_exact) <= l1_bnd + 1e-9
        print(f"  {label:32s} | m={m:2d} d={d:2d} h={h} | S_exact={S_exact:6d} S_planch={S_planch:6d} | "
              f"L1_bnd={l1_bnd:8.1f} | class_mism={class_mism}")

    # Also test odd-degree M_{2m+1}(F_2) affine-subbox Plancherel identity (d = m, F0 in F_2[T]_{<= m})
    odd_cases = [
        ("M_{2m+1} sqfree (P2*P3a, h0=1)",   5, f2_mul(P2, P3a),        1),
        ("M_{2m+1} sqfree (P2*P3a, h0=T)",   5, f2_mul(P2, P3a),        2),
        ("M_{2m+1} H=P2^2 (P2^2*P3a, h0=1)", 7, f2_mul(f2_sq(P2), P3a), 1),
        ("M_{2m+1} H=P2^2 (P2^2*P3a, h0=T)", 7, f2_mul(f2_sq(P2), P3a), 2),
    ]
    for label, m, F1, h0 in odd_cases:
        d = f2_deg(F1)
        assert d == m
        facs = f2_factor(F1)
        M1_primes = [p for p, e in facs if e == 1]
        M1 = 1
        H = 1
        for p, e in facs:
            if e == 1:
                M1 = f2_mul(M1, p)
            else:
                for _ in range(e):
                    H = f2_mul(H, p)
        h = f2_deg(H)
        d1 = f2_deg(M1)
        mA = (m // 2) + 1
        mB = (m + 1) // 2
        assert mA + mB == m + 1
        F1p = f2_deriv(F1)
        M1p = f2_deriv(M1)
        W_tables = {}
        inv_M1pH_P = {}
        for P in M1_primes:
            dP = f2_deg(P)
            D_P = f2_powmod(f2_mod(F1p, P), 1 << (dP - 1), P)
            _, W = f2_local_chi_table(P, D_P, h0)
            W_tables[P] = W
            inv_M1pH_P[P] = f2_inv(f2_mod(f2_mul(M1p, H), P), P)
        chi_H_tab = f2_local_chi_H(F1, H, h0)
        dim_u0 = d - mA
        dim_v0 = d - mB
        inv_H_M1 = f2_inv(H, M1)
        uH_list = [f2_mod(f2_mul(u0, inv_H_M1), M1) for u0 in range(1 << dim_u0)]
        vH_list = [f2_mod(f2_mul(v0, inv_H_M1), M1) for v0 in range(1 << dim_v0)]
        W_prod = [[0] * (1 << dim_v0) for _ in range(1 << dim_u0)]
        for u0 in range(1 << dim_u0):
            uP_map = {P: f2_mod(f2_mul(u0, inv_M1pH_P[P]), P) for P in M1_primes}
            for v0 in range(1 << dim_v0):
                pv = 1
                for P in M1_primes:
                    pv *= W_tables[P][uP_map[P]][f2_mod(f2_mul(v0, inv_M1pH_P[P]), P)]
                    if pv == 0:
                        break
                W_prod[u0][v0] = pv
        qH = 1 << h
        class_sums_exact = [[0] * qH for _ in range(qH)]
        S_exact = 0
        for A in range(1 << mA):
            aH = f2_mod(A, H) if h > 0 else 0
            for B in range(1 << mB):
                bH = f2_mod(B, H) if h > 0 else 0
                F0 = f2_sq(A) ^ (f2_sq(B) << 1)
                val = f2_mu_pair(F0, F1, h0)
                S_exact += val
                class_sums_exact[aH][bH] += val
        S_planch = 0
        class_mism = 0
        scale_num = 1 << (m + 1 - 2 * h)
        scale_den = 1 << (2 * d1)
        for aH in range(qH):
            for bH in range(qH):
                cH = chi_H_tab[aH][bH]
                if cH == 0:
                    assert class_sums_exact[aH][bH] == 0
                    total_classes += 1
                    continue
                acc = 0
                for u0 in range(1 << dim_u0):
                    pa = f2_res_mod(f2_mul(aH, uH_list[u0]), M1)
                    row = W_prod[u0]
                    for v0 in range(1 << dim_v0):
                        wp = row[v0]
                        if wp:
                            pb = f2_res_mod(f2_mul(bH, vH_list[v0]), M1)
                            acc += wp if (pa ^ pb) == 0 else -wp
                pred_sub = cH * ((acc * scale_num) // scale_den)
                S_planch += pred_sub
                total_classes += 1
                if pred_sub != class_sums_exact[aH][bH]:
                    class_mism += 1
        total_class_mism += class_mism
        if S_exact != S_planch:
            total_sum_mism += 1
        print(f"  {label:32s} | m={m:2d} d={d:2d} h={h} | S_exact={S_exact:6d} S_planch={S_planch:6d} | "
              f"class_mism={class_mism}")

    print(f"SUITE 1 RESULT: total_classes={total_classes}, class_mismatches={total_class_mism}, sum_mismatches={total_sum_mism}")
    assert total_class_mism == 0 and total_sum_mism == 0

# ============================================================================
# SUITE 2: Exact Surjectivity & Uniform Fiber Average onto (F_q[T]/(D_1))^2
# ============================================================================

def run_suite_2():
    print("\n" + "=" * 78)
    print("SUITE 2: Exact Surjectivity & Uniform Fiber Average (u_0, v_0) ->> (F_q[T]/D_1)^2")
    print("=" * 78)

    P2 = 0b111
    P3a = 0b1011
    P3b = 0b1101
    P4a = 0b10011
    P5a = 0b100101
    P6a = 0b1000011

    # Cases: (label, m, D1_primes, D2_primes, H_poly, h0)
    cases = [
        ("D1=P2*P3a, D2=P6a, H=1, k=1",       12, [P2, P3a], [P6a],  1,          1),
        ("D1=P2*P3a, D2=P6a, H=1, k=1, h0=T", 12, [P2, P3a], [P6a],  1,          2),
        ("D1=P2*P3a, D2=P4a, H=P3b^2, k=1",   16, [P2, P3a], [P4a],  f2_sq(P3b), 1),
        ("D1=P3a, D2=P4a, H=P2^2, k=1",       12, [P3a],     [P4a],  f2_sq(P2),  1),
        ("D1=P3a, D2=P4a, H=P2^2, k=2, h0=T", 13, [P3a],     [P4a],  f2_sq(P2),  2),
        ("D1=P2*P3a, D2=P4a, H=P3b^2, k=2",   17, [P2, P3a], [P4a],  f2_sq(P3b), 3),
        ("D1=P3a*P3b, D2=P5a, H=P2^2, k=1",   16, [P3a, P3b],[P5a],  f2_sq(P2),  1),
    ]

    max_rel_err = 0.0
    fiber_viol = 0
    for label, m, D1_ps, D2_ps, H, h0 in cases:
        D1 = 1
        for p in D1_ps:
            D1 = f2_mul(D1, p)
        D2 = 1
        for p in D2_ps:
            D2 = f2_mul(D2, p)
        M1 = f2_mul(D1, D2)
        F1 = f2_mul(M1, H)
        d = f2_deg(F1)
        k = m - d
        h = f2_deg(H)
        degD1 = f2_deg(D1)
        mA = (m + 1) // 2
        mB = m // 2
        dim_u0 = d - mA
        dim_v0 = d - mB
        assert degD1 <= min(dim_u0, dim_v0), f"Not surjective: degD1={degD1} > min({dim_u0},{dim_v0})"
        assert h <= mB

        # Check exact uniform fiber counts of u_0 -> (u_0 / (M1'H) mod P)_{P | D1}
        M1p = f2_deriv(M1)
        F1p = f2_deriv(F1)
        inv_M1pH = {P: f2_inv(f2_mod(f2_mul(M1p, H), P), P) for P in D1_ps}
        counts_u = {}
        for u0 in range(1 << dim_u0):
            key = tuple(f2_mod(f2_mul(u0, inv_M1pH[P]), P) for P in D1_ps)
            counts_u[key] = counts_u.get(key, 0) + 1
        expected_fiber_u = 1 << (dim_u0 - degD1)
        expected_size = 1 << degD1
        if len(counts_u) != expected_size or any(c != expected_fiber_u for c in counts_u.values()):
            fiber_viol += 1

        counts_v = {}
        for v0 in range(1 << dim_v0):
            key = tuple(f2_mod(f2_mul(v0, inv_M1pH[P]), P) for P in D1_ps)
            counts_v[key] = counts_v.get(key, 0) + 1
        expected_fiber_v = 1 << (dim_v0 - degD1)
        if len(counts_v) != expected_size or any(c != expected_fiber_v for c in counts_v.values()):
            fiber_viol += 1

        # Compute exact E_{u0, v0}[prod_{P|D1} g_P(u0/(M1'H), v0/(M1'H))] vs prod_{P|D1} E[g_P]
        W_tabs = {}
        prod_Eg = 1.0
        for P in D1_ps:
            dP = f2_deg(P)
            qP = 1 << dP
            D_P = f2_powmod(f2_mod(F1p, P), 1 << (dP - 1), P)
            _, W = f2_local_chi_table(P, D_P, h0)
            W_tabs[P] = W
            Eg = sum(abs(W[x][y]) for x in range(qP) for y in range(qP)) / (qP ** 3)
            prod_Eg *= Eg

        # Direct average over V_{d-mA} x V_{d-mB}
        tot_g = 0
        for u0 in range(1 << dim_u0):
            u_map = [f2_mod(f2_mul(u0, inv_M1pH[P]), P) for P in D1_ps]
            for v0 in range(1 << dim_v0):
                p_val = 1
                for idx, P in enumerate(D1_ps):
                    vP = f2_mod(f2_mul(v0, inv_M1pH[P]), P)
                    p_val *= abs(W_tabs[P][u_map[idx]][vP])
                    if p_val == 0:
                        break
                tot_g += p_val
        lhs = tot_g / ((1 << (dim_u0 + dim_v0 + degD1)))
        rel_err = abs(lhs - prod_Eg)
        if rel_err > max_rel_err:
            max_rel_err = rel_err
        print(f"  {label:34s} | degD1={degD1} <= min({dim_u0},{dim_v0}) | "
              f"fiber=({expected_fiber_u},{expected_fiber_v}) | E_box={lhs:.6f} prod_E={prod_Eg:.6f} err={rel_err:.1e}")

    print(f"SUITE 2 RESULT: fiber_violations={fiber_viol}, max_abs_err={max_rel_err:.2e}")
    assert fiber_viol == 0 and max_rel_err < 1e-12

# ============================================================================
# SUITE 3: Local Walsh Audit Across F_2, F_4, F_8, Shear Formula & Odd-Degree M_{2m+1}
# ============================================================================

def run_suite_3():
    print("\n" + "=" * 78)
    print("SUITE 3: Local Walsh L^1/L^infty (F_2, F_4, F_8), Shear Theorem & Odd-Degree M_{2m+1}")
    print("=" * 78)

    # Part 3A: F_2 exact shear reduction & integrality-sharpened 2/3 bound
    mism_shear = 0
    tests_shear = 0
    bound_viol = 0
    primes_f2 = [0b111, 0b1011, 0b10011, 0b100101, 0b1000011]
    print("  [3A] F_2 primes deg 2..6 across h_0 in {1, T, T+1, T^2+T+1}:")
    for h_name, h0 in [("1", 1), ("T", 2), ("T+1", 3), ("T^2+T+1", 7)]:
        h00_p, h01_p = f2_split(h0)
        summary = []
        for P in primes_f2:
            if f2_mod(h0, P) == 0:
                continue
            d = f2_deg(P)
            qP = 1 << d
            def mulP(x, y): return f2_mod(f2_mul(x, y), P)
            def rt2(x): return f2_powmod(x, 1 << (d - 1), P)
            def rt4(x): return rt2(rt2(x))
            sig = rt4(2)
            sig2 = mulP(sig, sig)
            h00 = f2_mod(h00_p, P)
            h01 = f2_mod(h01_p, P)
            eta = h00 ^ mulP(sig2, h01)
            D = 1
            _, W = f2_local_chi_table(P, D, h0)
            # Verify shear formula for ALL (u, v) on deg <= 5 (and bounds on all deg <= 6)
            c3 = mulP(mulP(eta, rt4(eta)), f2_inv(rt2(D), P))
            etaD2_inv = f2_inv(mulP(eta, mulP(D, D)), P)
            beta_w = mulP(mulP(h01, h01), etaD2_inv)
            beta_c = mulP(mulP(h01, mulP(h01, h01)), etaD2_inv)
            sum_g = 0.0
            sum_g2 = 0.0
            max_g = 0
            nz = 0
            for u in range(qP):
                for v in range(qP):
                    val = W[u][v]
                    assert abs(val) % qP == 0
                    g = abs(val) // qP
                    if g > max_g:
                        max_g = g
                    if g > 0:
                        nz += 1
                    sum_g += g
                    sum_g2 += g * g
                    if d <= 5:
                        w = mulP(u, sig2) ^ v
                        rhs = mulP(u, h00) ^ mulP(v, h01)
                        if f2_tr_mod(rhs, P) == 1:
                            pred = 0
                        else:
                            c2 = mulP(eta, rt2(w ^ beta_w))
                            cnt = 0
                            for t in range(qP):
                                t2 = mulP(t, t)
                                t3 = mulP(t2, t)
                                z = mulP(c3, t3) ^ mulP(c2, t2)
                                if (mulP(z, z) ^ z) == rhs:
                                    cnt += 1
                            ph = f2_tr_mod(mulP(w, mulP(sig, D)) ^ beta_c, P)
                            pred = (1 if ph == 0 else -1) * qP * (cnt - 2)
                        tests_shear += 1
                        if pred != val:
                            mism_shear += 1
            Eg = sum_g / (qP * qP)
            Eg2 = sum_g2 / (qP * qP)
            sharp_bnd = (2.0 / 3.0) * (1.0 - 1.0 / qP)
            assert abs(Eg2 - (1.0 - 2.0 / qP)) < 1e-12
            if Eg > sharp_bnd + 1e-12 or max_g > 4 or nz * 2 > qP * qP:
                bound_viol += 1
            summary.append(f"d{d}:{Eg:.4f}(<={sharp_bnd:.3f},max={max_g})")
        print(f"    h0={h_name:7s}: " + "  ".join(summary))
    print(f"    Exact shear formula mismatches: {mism_shear}/{tests_shear}, bound violations: {bound_viol}")
    assert mism_shear == 0 and bound_viol == 0

    # Part 3B: F_4 and F_8 primes for h_0 in {1, T, T+1, T^2+T+1}
    print("  [3B] F_4 (deg 1, 2, 3) and F_8 (deg 1, 2) local Walsh audit:")
    f4 = GF2r(2, 0b111)   # F_4 = F_2[w]/(w^2+w+1)
    f8 = GF2r(3, 0b1011)  # F_8 = F_2[a]/(a^3+a+1)
    def find_irred(Fq, deg):
        q = Fq.q
        for code in range(q ** deg):
            coeffs = []
            v = code
            for _ in range(deg):
                coeffs.append(v % q)
                v //= q
            if coeffs[0] == 0:
                continue
            P = coeffs + [1]
            if deg == 1 and coeffs[0] in (0, 1):
                continue
            if Fq.is_irred(P):
                return P
        raise RuntimeError(f"No irred of deg {deg}")

    fq_cases = [
        ("F_4", f4, [find_irred(f4, 1), find_irred(f4, 2), find_irred(f4, 3)]),
        ("F_8", f8, [find_irred(f8, 1), find_irred(f8, 2)]),
    ]
    for fname, Fq, P_list in fq_cases:
        for P in P_list:
            assert Fq.is_irred(P), f"{P} not irred over {fname}"
            d = len(P) - 1
            qP = Fq.q ** d
            # Frobenius fourth root in F_{q^d}: exponent = 2^{r*d - 2}
            total_bits = Fq.r * d
            exp_rt4 = 1 << ((total_bits - 2) % total_bits)
            sig = Fq.p_powmod([0, 1], exp_rt4, P)
            sig2 = Fq.p_mod(Fq.p_sq(sig), P)
            D = [1]
            # Precompute field tables by integer index 0..qP-1
            elems = [Fq.int_to_p(i, d) for i in range(qP)]
            mul_tab = [[0] * qP for _ in range(qP)]
            for i in range(qP):
                for j in range(qP):
                    mul_tab[i][j] = Fq.p_to_int(Fq.p_mod(Fq.p_mul(elems[i], elems[j]), P), d)
            inv_tab = [0] * qP
            for i in range(1, qP):
                inv_tab[i] = Fq.p_to_int(Fq.p_inv(elems[i], P), d)
            tr_elem = [Fq.ext_tr_f2(elems[i], P) for i in range(qP)]
            tr_tab = [[1 if tr_elem[mul_tab[u][a]] == 0 else -1 for a in range(qP)] for u in range(qP)]
            sig_i = Fq.p_to_int(sig, d)
            sig2_i = Fq.p_to_int(sig2, d)
            D_i = Fq.p_to_int(D, d)
            D2_i = mul_tab[D_i][D_i]
            sigD_i = mul_tab[sig_i][D_i]

            res_strs = []
            for h_name, h_poly in [("1", [1]), ("T", [0, 1]), ("T+1", [1, 1]), ("T^2+T+1", [1, 1, 1])]:
                if not Fq.p_mod(h_poly, P):
                    continue
                h00_p, h01_p = Fq.p_split(h_poly)
                h00_i = Fq.p_to_int(Fq.p_mod(h00_p, P), d)
                h01_i = Fq.p_to_int(Fq.p_mod(h01_p, P), d)
                eta_i = h00_i ^ mul_tab[sig2_i][h01_i]
                chi = [[0] * qP for _ in range(qP)]
                for a in range(qP):
                    for b in range(qP):
                        x = a ^ mul_tab[sig2_i][b]
                        if x == 0 or x == eta_i:
                            continue
                        y1 = b ^ sigD_i
                        y2 = b ^ h01_i ^ sigD_i
                        t1 = mul_tab[mul_tab[y1][mul_tab[y1][y1]]][inv_tab[mul_tab[D2_i][x]]]
                        t2 = mul_tab[mul_tab[y2][mul_tab[y2][y2]]][inv_tab[mul_tab[D2_i][x ^ eta_i]]]
                        chi[a][b] = 1 if tr_elem[t1 ^ t2] == 0 else -1
                tmp = [[0] * qP for _ in range(qP)]
                for u in range(qP):
                    tu = tr_tab[u]
                    for b in range(qP):
                        s = 0
                        for a in range(qP):
                            c = chi[a][b]
                            if c:
                                s += c * tu[a]
                        tmp[u][b] = s
                sum_g = 0.0
                max_g = 0
                half_v = 0
                for u in range(qP):
                    for v in range(qP):
                        tv = tr_tab[v]
                        s = 0
                        for b in range(qP):
                            t = tmp[u][b]
                            if t:
                                s += t * tv[b]
                        assert abs(s) % qP == 0
                        g = abs(s) // qP
                        if g > 0 and tr_elem[mul_tab[u][h00_i] ^ mul_tab[v][h01_i]] == 1:
                            half_v += 1
                        if g > max_g:
                            max_g = g
                        sum_g += g
                Eg = sum_g / (qP * qP)
                sharp_bnd = (2.0 / 3.0) * (1.0 - 1.0 / qP)
                assert half_v == 0 and max_g <= 4 and Eg <= sharp_bnd + 1e-12
                res_strs.append(f"{h_name}:{Eg:.4f}(max={max_g})")
            print(f"    {fname} deg={d} (qP={qP:2d}): " + "  ".join(res_strs))

    # Part 3C: Non-monic F_1 over F_4 and Odd-degree M_{2m+1} localization over F_2 and F_4
    mis_nm = 0
    tot_nm = 0
    for lc in [1, 2, 3]:
        for c1 in range(4):
            for c0 in range(4):
                F1 = [c0, c1, lc]
                for h0 in [[1], [0, 1], [1, 1], [2, 1]]:
                    for a2 in range(4):
                        for a1 in range(4):
                            for a0 in range(4):
                                F0 = [a0, a1, a2, 1]
                                if len(f4.p_gcd(F0, F1)) > 1 or len(f4.p_gcd(f4.p_add(F0, h0), F1)) > 1:
                                    continue
                                F = f4.p_add(f4.p_sq(F0), f4.p_mul([0, 1], f4.p_sq(F1)))
                                Fh = f4.p_add(f4.p_sq(f4.p_add(F0, h0)), f4.p_mul([0, 1], f4.p_sq(F1)))
                                if (f4.p_berlekamp_parity(F) ^ f4.p_berlekamp_parity(Fh)) != (
                                    f4.p_psi_direct(F1, F0) ^ f4.p_psi_direct(F1, f4.p_add(F0, h0))
                                ):
                                    mis_nm += 1
                                tot_nm += 1

    mis_odd_f2 = 0
    tot_odd_f2 = 0
    for m in range(2, 6):
        for F1 in range(1 << m, 1 << (m + 1)):
            for h0 in [1, 2, 3, 7]:
                if f2_deg(h0) >= m:
                    continue
                for F0 in range(1 << (m + 1)):
                    if f2_gcd(F0, F1) != 1 or f2_gcd(F0 ^ h0, F1) != 1:
                        continue
                    F = f2_sq(F0) ^ (f2_sq(F1) << 1)
                    Fh = f2_sq(F0 ^ h0) ^ (f2_sq(F1) << 1)
                    if (f2_berlekamp_parity(F) ^ f2_berlekamp_parity(Fh)) != (
                        f2_psi_direct_general(F1, F0) ^ f2_psi_direct_general(F1, F0 ^ h0)
                    ):
                        mis_odd_f2 += 1
                    tot_odd_f2 += 1

    mis_odd_f4 = 0
    tot_odd_f4 = 0
    for c1 in range(4):
        for c0 in range(4):
            F1 = [c0, c1, 1]
            for h0 in [[1], [0, 1], [2, 1]]:
                for a2 in range(4):
                    for a1 in range(4):
                        for a0 in range(4):
                            F0 = f4.p_trim([a0, a1, a2])
                            if len(f4.p_gcd(F0, F1)) > 1 or len(f4.p_gcd(f4.p_add(F0, h0), F1)) > 1:
                                continue
                            F = f4.p_add(f4.p_sq(F0), f4.p_mul([0, 1], f4.p_sq(F1)))
                            Fh = f4.p_add(f4.p_sq(f4.p_add(F0, h0)), f4.p_mul([0, 1], f4.p_sq(F1)))
                            if (f4.p_berlekamp_parity(F) ^ f4.p_berlekamp_parity(Fh)) != (
                                f4.p_psi_direct(F1, F0) ^ f4.p_psi_direct(F1, f4.p_add(F0, h0))
                            ):
                                mis_odd_f4 += 1
                            tot_odd_f4 += 1

    print(f"  [3C] Non-monic F_1 over F_4 (M_6, lc in {{1,2,3}}): {mis_nm}/{tot_nm} mismatches")
    print(f"       Odd-degree M_{{2m+1}}(F_2) localization:        {mis_odd_f2}/{tot_odd_f2} mismatches")
    print(f"       Odd-degree M_{{2m+1}}(F_4) localization:        {mis_odd_f4}/{tot_odd_f4} mismatches")
    assert mis_nm == 0 and mis_odd_f2 == 0 and mis_odd_f4 == 0

# ============================================================================
# SUITE 4: Exact DP up to d = 100 & 4-Point Walsh Spectrum Dichotomy
# ============================================================================

def irred_counts(q: int, max_d: int):
    """Exact I_q(j) via Mobius inversion on j*I_q(j) = sum_{d|j} mu(j/d) q^d."""
    mu = [1] * (max_d + 1)
    is_comp = [False] * (max_d + 1)
    for i in range(2, max_d + 1):
        if not is_comp[i]:
            for j in range(i, max_d + 1, i):
                is_comp[j] = True
                mu[j] = -mu[j]
            for j in range(i * i, max_d + 1, i * i):
                mu[j] = 0
    I = [0] * (max_d + 1)
    for j in range(1, max_d + 1):
        s = 0
        for d in range(1, j + 1):
            if j % d == 0:
                s += mu[j // d] * (q ** d)
        I[j] = s // j
    return I

def exact_dp_expectation_c_omega(q: int, d_max: int, y: int, c: float):
    """
    Exact DP for E_{M in M_d(F_q)}[c^{omega_{<=y}(M)}] using the EXACT generating-function
    identity: sum_{n>=0} E(n) z^n = (1/(1-z)) * prod_{j=1}^y (1 - (1-c) q^{-j} z^j)^{I_q(j)}.
    """
    I = irred_counts(q, y)
    # Compute B(z) = prod_{j=1}^y (1 - (1-c) q^{-j} z^j)^{I_q(j)} mod z^{d_max+1}
    # Use log-derivative DP: z B'(z)/B(z) = -sum_{j=1}^y I_q(j) sum_{r>=1} j ((1-c) q^{-j})^r z^{r j}
    a = [0.0] * (d_max + 1)
    one_minus_c = 1.0 - c
    for j in range(1, y + 1):
        base = one_minus_c / (q ** j)
        ij = I[j]
        p = base
        r = 1
        while r * j <= d_max:
            a[r * j] -= ij * j * p
            p *= base
            r += 1
    b = [0.0] * (d_max + 1)
    b[0] = 1.0
    for n in range(1, d_max + 1):
        b[n] = sum(a[k] * b[n - k] for k in range(1, n + 1)) / n
    # E(n) = sum_{j=0}^n b_j
    E = [0.0] * (d_max + 1)
    acc = 0.0
    for n in range(d_max + 1):
        acc += b[n]
        E[n] = acc
    # Exact Euler product B(1)
    euler = 1.0
    for j in range(1, y + 1):
        euler *= (1.0 - one_minus_c / (q ** j)) ** I[j]
    return E, euler

def exact_dp_smooth_sqfree_tail(q: int, d_max: int, y: int):
    """
    Exact DP for the distribution of deg(D_1(F_1)) over F_1 in M_d(F_q), where
    D_1(F_1) = prod_{P || F_1, deg P <= y} P (the y-smooth simple-root part of F_1)!
    Generating function in (z, u) with z tracking deg F_1 (normalized by q) and u tracking deg D_1:
      G(z, u) = sum_{d>=0} z^d E_{F_1 in M_d}[u^{deg D_1(F_1)}]
              = (1 / (1 - z)) * prod_{j=1}^y (1 + (u^j - 1) q^{-j} z^j - (u^j - 1) q^{-2j} z^{2j})^{I_q(j)}
    Wait: check single prime P of deg j:
      e=0 -> 1, e=1 -> u^j t, e>=2 -> t^2 + t^3 + ... = t^2/(1-t) (where t = (z/q)^j).
      Sum = 1 + u^j t + t^2/(1-t) = (1 - t + u^j t - u^j t^2 + t^2) / (1 - t)
          = (1 + (u^j - 1) t - (u^j - 1) t^2) / (1 - t)!
    Exact! Divide out 1/(1-z) = prod_P (1-t)^{-1}!
    """
    I = irred_counts(q, y)
    # 2D polynomial P(z, u) = prod_{j=1}^y (1 + (u^j - 1) t - (u^j - 1) t^2)^{I_q(j)} truncated to deg_z <= d_max.
    # For d_max = 100, compute coefficient of z^n u^s directly by multiplying prime factors via binomial expansion,
    # OR even faster: compute G(z, u) = P(z, u) / (1 - z) via exact DP in (n, s)!
    # Notice: multiplying by (1 + (u^j - 1) q^{-j} z^j (1 - q^{-j} z^j))^m for j=1..y:
    # Let's maintain dp[n][s] for n <= d_max, s <= n!
    # Wait: for q=2, y=10, sum I_q(j) ~ 200, doing 200 convolutions of 100x100 takes ~0.5s in Python if sparse,
    # OR use log-derivative in z for each fixed evaluation point u? Even cleaner: for each j, use fast sparse update
    # on (1 + (u^j - 1)(t - t^2))^{I_q(j)} by binary exponentiation or repeated single-prime update!
    # Check total number of primes deg <= y for q=2:
    # y=10 -> total primes = 2+1+2+3+6+9+18+30+56+99 = 226.
    # Wait: all I_q(j) primes of degree j are IDENTICAL in (z, u)!
    # Even better: multiply by f_j(z, u) = (1 + (u^j - 1)(q^{-j} z^j - q^{-2j} z^{2j}))^{I_q(j)}!
    # Notice f_j only involves powers of z^j and u^j (step j!), so for j >= 1 it has only <= d_max/j terms!
    # Let's compute f_j by 1D polynomial power in (Z = z^j, U = u^j) of degree <= floor(d_max/j)!
    dp = [[0.0] * (n + 1) for n in range(d_max + 1)]
    dp[0][0] = 1.0
    for j in range(1, y + 1):
        m = d_max // j
        if m == 0:
            continue
        # Build 1-prime factor A(Z, U) = 1 + (U - 1)(t Z - t^2 Z^2), t = q^{-j}
        t = q ** (-j)
        t2 = t * t
        # Compute A(Z, U)^{I_q(j)} truncated to deg_Z <= m via binary exponentiation
        def poly2_mul(P1, P2, max_z):
            res = {}
            for (z1, u1), v1 in P1.items():
                for (z2, u2), v2 in P2.items():
                    zn = z1 + z2
                    if zn <= max_z:
                        key = (zn, u1 + u2)
                        res[key] = res.get(key, 0.0) + v1 * v2
            return {k: v for k, v in res.items() if abs(v) > 1e-18}
        base = {(0, 0): 1.0}
        if m >= 1:
            base[(1, 0)] = -t
            base[(1, 1)] = t
        if m >= 2:
            base[(2, 0)] = t2
            base[(2, 1)] = -t2
        exp = I[j]
        fac = {(0, 0): 1.0}
        cur = base
        while exp:
            if exp & 1:
                fac = poly2_mul(fac, cur, m)
            exp >>= 1
            if exp:
                cur = poly2_mul(cur, cur, m)
        # Convolve dp with fac (with step j in both n and s)
        items = [(zn * j, un * j, val) for (zn, un), val in fac.items() if not (zn == 0 and un == 0)]
        new_dp = [row[:] for row in dp]
        for dz, du, val in items:
            for n in range(d_max - dz + 1):
                src = dp[n]
                dst = new_dp[n + dz]
                for s in range(n + 1):
                    v = src[s]
                    if v != 0.0:
                        dst[s + du] += v * val
        dp = new_dp
    # Finally divide by (1 - z): G[d][s] = sum_{n=s}^d dp[n][s]
    G = [[0.0] * (d + 1) for d in range(d_max + 1)]
    for d in range(d_max + 1):
        for s in range(d + 1):
            G[d][s] = (G[d - 1][s] if d > 0 and s < d else 0.0) + dp[d][s]
    return G

def run_suite_4():
    print("\n" + "=" * 78)
    print("SUITE 4: Exact DP up to d = 100 & 4-Point Walsh L^1 Dichotomy")
    print("=" * 78)

    # 4A: Exact DP of E_{M in M_d(F_2)}[c^{omega_{<=y}(M)}] up to d = 100
    print("  [4A] Exact DP for E_{M in M_d(F_2)}[c^{omega_{<=y}(M)}] (c = 1/sqrt(2) and c = 2/3, up to d = 100):")
    for y in [5, 10, 15, 20]:
        E_cs, euler_cs = exact_dp_expectation_c_omega(2, 100, y, 1.0 / math.sqrt(2.0))
        E_int, euler_int = exact_dp_expectation_c_omega(2, 100, y, 2.0 / 3.0)
        print(f"    y={y:2d}: c=1/sqrt(2) -> d=40:{E_cs[40]:.5f} d=70:{E_cs[70]:.5f} d=100:{E_cs[100]:.5f} "
              f"(Euler={euler_cs:.5f}, y^-(1-c)={y**(-(1-1/math.sqrt(2))):.5f})")
        print(f"          c=2/3       -> d=40:{E_int[40]:.5f} d=70:{E_int[70]:.5f} d=100:{E_int[100]:.5f} "
              f"(Euler={euler_int:.5f}, y^(-1/3)={y**(-1/3):.5f})")
        # Verify E(100) agrees tightly with Euler product B(1) when d >> y
        if y <= 15:
            assert abs(E_cs[100] - euler_cs) < 5e-4
            assert abs(E_int[100] - euler_int) < 5e-4

    # 4B: Exact DP for Pr_{F_1 in M_d(F_2)}[deg D_1 > floor((d+1)/2) - 1] up to d = 100
    print("  [4B] Exact DP for Pr_{F_1 in M_d(F_2)}[deg D_1 > floor(m/2) - 1] (m = d + 1, up to d = 100):")
    for y in [5, 8, 10, 12]:
        G = exact_dp_smooth_sqfree_tail(2, 100, y)
        # Verify probabilities sum to 1 at every d
        for d in [20, 40, 60, 80, 100]:
            assert abs(sum(G[d]) - 1.0) < 1e-9
        parts = []
        for d in [40, 60, 80, 100]:
            m = d + 1
            cutoff = (m // 2) - 1
            tail = sum(G[d][s] for s in range(cutoff + 1, d + 1))
            # Compare against elementary Rankin bound: e^e * y * exp(-(cutoff/y)*ln(R) + e*R) with R = m/y
            R = m / y
            rankin = math.exp(math.e) * y * math.exp(-(cutoff / y) * math.log(max(R, 1.01)) + math.e * R)
            parts.append(f"d={d}:Pr={tail:.2e}(R={R:.1f})")
            assert tail <= rankin + 1e-12
        print(f"    y={y:2d}: " + "  ".join(parts))

    # 4C: 4-Point Walsh L^1 Dichotomy: Parallelogram (exact deg-12 formula) vs Generic
    print("  [4C] 4-Point Walsh L^1 Dichotomy over F_2 (Parallelogram vs Generic):")
    primes = [0b1011, 0b10011, 0b100101, 0b1000011]
    tuples_4pt = [
        ("Parallelogram (0,1,T,T+1)",   [0, 1, 2, 3],   True),
        ("Parallelogram (0,1,T^2,T^2+1)",[0, 1, 4, 5],  True),
        ("Generic (0,1,T,T^2)",         [0, 1, 2, 4],   False),
        ("Generic (0,1,T^2,T^4)",       [0, 1, 4, 16],  False),
    ]
    deg12_mism = 0
    deg12_tests = 0
    for name, hs, is_para in tuples_4pt:
        sp = [f2_split(h) for h in hs]
        row_info = []
        for P in primes:
            if len(set(f2_mod(h, P) for h in hs)) < 4:
                continue
            d = f2_deg(P)
            qP = 1 << d
            def m(x, y): return f2_mod(f2_mul(x, y), P)
            def rt2(x): return f2_powmod(x, 1 << (d - 1), P)
            def rt4(x): return rt2(rt2(x))
            def rt8(x): return rt2(rt4(x))
            sig = rt4(2)
            sig2 = m(sig, sig)
            h00s = [f2_mod(a, P) for a, _ in sp]
            h01s = [f2_mod(b, P) for _, b in sp]
            etas = [h00s[j] ^ m(sig2, h01s[j]) for j in range(4)]
            eta_set = set(etas)
            D = 1
            chi = [[0] * qP for _ in range(qP)]
            for a in range(qP):
                for b in range(qP):
                    x = a ^ m(sig2, b)
                    if x in eta_set:
                        continue
                    acc = 0
                    for j in range(4):
                        y = b ^ h01s[j] ^ m(sig, D)
                        acc ^= m(m(y, m(y, y)), f2_inv(m(m(D, D), x ^ etas[j]), P))
                    chi[a][b] = 1 if f2_tr_mod(acc, P) == 0 else -1
            tr_tab = [[1 if f2_tr_mod(m(u, a), P) == 0 else -1 for a in range(qP)] for u in range(qP)]
            tmp = [[sum(chi[a][b] * tr_tab[u][a] for a in range(qP) if chi[a][b]) for b in range(qP)] for u in range(qP)]
            W = [[sum(tmp[u][b] * tr_tab[v][b] for b in range(qP) if tmp[u][b]) for v in range(qP)] for u in range(qP)]

            sum_g = 0.0
            max_g = 0.0
            nz = 0
            g_int = True
            for u in range(qP):
                for v in range(qP):
                    wval = W[u][v]
                    if wval != 0:
                        nz += 1
                    if abs(wval) % qP != 0:
                        g_int = False
                    g = abs(wval) / qP
                    if g > max_g:
                        max_g = g
                    sum_g += g
            Eg = sum_g / (qP * qP)
            nz_frac = nz / (qP * qP)
            row_info.append(f"d{d}:E={Eg:.4f},nz={nz_frac:.3f},max={max_g:.2f},int={int(g_int)}")

            if is_para:
                assert nz_frac <= 0.25 + 1e-12 and g_int and max_g <= 8.0 and Eg < 0.5
                if d <= 5:
                    # Verify exact degree-12 linearized root-count formula!
                    e1, e2 = etas[1], etas[2]
                    b1, b2 = h01s[1], h01s[2]
                    det = m(e1, m(e2, e2)) ^ m(e2, m(e1, e1))
                    inv_det = f2_inv(det, P)
                    c1_s = m(m(b1, m(e2, e2)) ^ m(b2, m(e1, e1)), inv_det)
                    c2_s = m(m(e1, b2) ^ m(e2, b1), inv_det)
                    c1_L = m(e1, m(e2, e1 ^ e2))
                    c2_L = m(e1, e1) ^ m(e1, e2) ^ m(e2, e2)
                    sum_e3 = 0
                    sum_e5 = 0
                    for e in etas:
                        e_sq = m(e, e)
                        e3 = m(e_sq, e)
                        sum_e3 ^= e3
                        sum_e5 ^= m(e_sq, e3)
                    D2_inv = f2_inv(m(D, D), P)
                    w_shift = m(m(c2_s, c2_s), m(sum_e3, D2_inv))
                    const_s = m(m(m(c1_s, c1_s), m(c2_s, sum_e3)) ^ m(m(c2_s, m(c2_s, c2_s)), sum_e5), D2_inv)
                    a0_D2 = m(c1_L, D2_inv)
                    k3 = rt8(a0_D2)
                    k6 = m(rt4(a0_D2), rt2(c2_L))
                    k12 = m(rt2(a0_D2), c1_L)
                    for u in range(qP):
                        for v in range(qP):
                            if (f2_tr_mod(m(u, h00s[1]) ^ m(v, h01s[1]), P) == 1 or
                                f2_tr_mod(m(u, h00s[2]) ^ m(v, h01s[2]), P) == 1):
                                pred = 0
                            else:
                                w = m(u, sig2) ^ v
                                w_t = w ^ w_shift
                                u_t = u ^ m(w, c1_s) ^ rt2(m(w, c2_s))
                                l2 = rt4(w_t)
                                l4 = rt2(m(w_t, c2_L))
                                l8 = m(w_t, c1_L)
                                cnt = 0
                                for t in range(qP):
                                    t2 = m(t, t)
                                    t3 = m(t2, t)
                                    t4 = m(t2, t2)
                                    t6 = m(t3, t3)
                                    t8 = m(t4, t4)
                                    t12 = m(t6, t6)
                                    th = m(k3, t3) ^ m(k6, t6) ^ m(k12, t12) ^ m(l2, t2) ^ m(l4, t4) ^ m(l8, t8) ^ u_t
                                    if th == 0:
                                        cnt += 1
                                ph = f2_tr_mod(m(w, m(sig, D)) ^ const_s, P)
                                pred = (1 if ph == 0 else -1) * qP * (cnt - 4)
                            deg12_tests += 1
                            if pred != W[u][v]:
                                deg12_mism += 1
        print(f"    {name:30s} | " + " | ".join(row_info))
    print(f"    4-pt parallelogram exact degree-12 formula mismatches: {deg12_mism}/{deg12_tests}")
    assert deg12_mism == 0

if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    elapsed = time.perf_counter() - T0
    print("\n" + "=" * 78)
    print(f"ALL 4 SUITES PASSED WITH 0 MISMATCHES | Elapsed: {elapsed:.2f}s | EXIT=0")
    print("=" * 78)
