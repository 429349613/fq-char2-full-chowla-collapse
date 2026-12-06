#!/usr/bin/env python3
"""
Exact Verification of Local Walsh Means (Proposition 5.2 / 5/9),
Hypercube Constants (c_d) & Post-Shear Closed Form (Theorems 13-14 / Cor. 15),
Full-Modulus Parseval (Lemma 5.5), and Fibre van der Corput (Lemma 1 / Prop. 3).

Clean drop-in replacement resolving Appendix A items A.14-A.15:
  - Tests multiple full-chain fibres (deg F_1 <= 6) with D_1 != 1 (good simple prime inside N).
  - Removes dead functions/lists and updates all section/lemma labels to paper numbering.
  - Redraws on 2D shift collision so every q_P in {16, 32, 64} is verified (0 skips).
  - Includes compact verification of Round 2 Part I (W(8) & Prop. 3) and Part II (Thms. 13-14).

Pure Python 3.10+ stdlib only (no NumPy, no SymPy). Run as:
    python -B -I verify_exact_walsh_and_full_parseval.py
"""

from __future__ import annotations

import math
import random
import time
from collections import Counter
from fractions import Fraction


# =========================================================================== #
#  GF(2^f) arithmetic via primitive polynomials
# =========================================================================== #

PRIMITIVE_POLYS = {
    1: 0b11,             # T + 1
    2: 0b111,            # T^2 + T + 1
    3: 0b1011,           # T^3 + T + 1
    4: 0b10011,          # T^4 + T + 1
    5: 0b100101,         # T^5 + T^2 + 1
    6: 0b1000011,        # T^6 + T + 1
    7: 0b10001001,       # T^7 + T^3 + 1
    8: 0b100011101,      # T^8 + T^4 + T^3 + T^2 + 1
    9: 0b1000010001,     # T^9 + T^4 + 1
    10: 0b10000001001,   # T^10 + T^3 + 1
}


class GF2f:
    def __init__(self, f: int):
        self.f = f
        self.q = 1 << f
        poly = PRIMITIVE_POLYS[f]
        mask = self.q - 1
        self.exp = [0] * (2 * mask + 2)
        self.log = [-1] * self.q
        x = 1
        for i in range(mask):
            self.exp[i] = x
            self.exp[i + mask] = x
            self.log[x] = i
            x <<= 1
            if x & self.q:
                x ^= poly
        assert len(set(self.exp[:mask])) == mask
        self.mask = mask
        self.tr = [0] * self.q
        for a in range(self.q):
            s = 0
            cur = a
            for _ in range(f):
                s ^= cur
                cur = self.mul(cur, cur)
            assert cur == a and s in (0, 1)
            self.tr[a] = s
        duals = [0] * f
        for i in range(f):
            for cand in range(self.q):
                if all(self.tr[self.mul(1 << j, cand)] == (1 if j == i else 0) for j in range(f)):
                    duals[i] = cand
                    break
        self.dual_map = [0] * self.q
        for m_bits in range(self.q):
            v = 0
            for i in range(f):
                if (m_bits >> i) & 1:
                    v ^= duals[i]
            self.dual_map[m_bits] = v

    def mul(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        return self.exp[self.log[a] + self.log[b]]

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        if a == 0:
            return 0
        return self.exp[(self.log[a] * (e % self.mask)) % self.mask]

    def inv(self, a: int) -> int:
        assert a != 0
        return self.exp[self.mask - self.log[a]]

    def pow2_inv(self, a: int, k: int) -> int:
        r = k % self.f
        return a if r == 0 else self.pow(a, 1 << (self.f - r))

    def sqrt(self, a: int) -> int:
        return self.pow2_inv(a, 1)

    @staticmethod
    def fwht_1d(arr: list[int]) -> list[int]:
        a = arr[:]
        h = 1
        n = len(a)
        while h < n:
            for i in range(0, n, h << 1):
                for j in range(i, i + h):
                    u = a[j]
                    v = a[j + h]
                    a[j] = u + v
                    a[j + h] = u - v
            h <<= 1
        return a

    def fwht_2d(self, grid_flat: list[int]) -> list[int]:
        """2D Walsh transform over (a, b) -> sum_{a,b} f(a,b) (-1)^{Tr(u a + v b)}."""
        q = self.q
        dmap = self.dual_map
        temp = [0] * (q * q)
        for a in range(q):
            frow = self.fwht_1d(grid_flat[a * q : (a + 1) * q])
            base = a * q
            for mb in range(q):
                temp[base + dmap[mb]] = frow[mb]
        out = [0] * (q * q)
        for v in range(q):
            fcol = self.fwht_1d([temp[a * q + v] for a in range(q)])
            for ma in range(q):
                out[dmap[ma] * q + v] = fcol[ma]
        return out


# =========================================================================== #
#  Part I checks: Proposition 5.2 (Exact Walsh Mean & Distribution) + Prop 5.6
# =========================================================================== #

def closed_form_mean_and_dist(f: int, iota: int | None) -> tuple[int, dict[int, int]]:
    q = 1 << f
    if f % 2 == 1:
        num_sum = 5 * (q + 1) * (q - 2) // 9
        dist = {
            0: (15 * q * q + 2 * q + 32) // 24,
            1: (q - 2) * (4 * q + 13) // 18,
            2: (q - 2) * (5 * q - 4) // 36,
            3: (q - 2) // 6,
            4: (q - 2) * (q - 8) // 72 if q >= 8 else 0,
        }
        return num_sum, dist
    G = -((-2) ** (f // 2))
    if iota == 1:
        num_sum = (5 * q * q - 7 * q - 4 - 6 * G) // 9
        dist = {
            0: (15 * q * q + 8 * q + 8 + 28 * G) // 24,
            1: (4 * q * q + q - 8 - 30 * G) // 18,
            2: (5 * q * q - 16 * q + 32 + 12 * G) // 36,
            3: (q - 8 + 2 * G) // 6,
            4: (q * q - 8 * q + 40 - 12 * G) // 72,
        }
    else:
        assert iota == 0
        num_sum = (5 * q * q - 4 * q + 2 + 3 * G) // 9
        dist = {
            0: (15 * q * q - q - 16 - 14 * G) // 24,
            1: (4 * q * q + 7 * q + 22 + 15 * G) // 18,
            2: (5 * q * q - 13 * q - 16 - 6 * G) // 36,
            3: (q - 2 - G) // 6,
            4: (q * q - 11 * q + 16 + 6 * G) // 72,
        }
    assert sum(dist.values()) == q * q
    assert sum(k * c for k, c in dist.items()) == num_sum
    return num_sum, dist


def check_part_i_exact_walsh() -> int:
    print("[S1] Checking Proposition 5.2 (Exact Walsh Mean <= 5/9 - 1/(9q_P) & Full Dist)...")
    rng = random.Random(1042026)
    total_checks = 0

    # 1A: Brute-force 2D FWHT from pure cube law (4.4) for f = 3..7 (q = 8..128)
    for f in range(3, 8):
        F = GF2f(f)
        q = F.q
        cases = [(None, rng.randint(1, q - 1), rng.randint(1, q - 1))]
        if f % 2 == 0:
            gen = F.exp[1]
            assert (q - 1) % 3 == 0
            # Test non-trivial D != 1 as well as both cubic classes
            d_rand = rng.randint(2, q - 1)
            cases = [
                (1, d_rand, d_rand),                # eta/D = 1 (cube class)
                (0, d_rand, F.mul(d_rand, gen)),    # eta/D = gen (non-cube class)
            ]
        for expected_iota, D, eta_target in cases:
            sigma = rng.randint(0, q - 1)
            h01 = rng.randint(1, q - 1)
            h00 = eta_target ^ F.mul(F.mul(sigma, sigma), h01)
            eta = h00 ^ F.mul(F.mul(sigma, sigma), h01)
            assert eta == eta_target and eta != 0
            sig2 = F.mul(sigma, sigma)
            sigD = F.mul(sigma, D)
            D2inv = F.inv(F.mul(D, D))

            chi = [0] * (q * q)
            for a in range(q):
                a_s = a ^ h00
                for b in range(q):
                    b_s = b ^ h01
                    u1 = a ^ F.mul(sig2, b)
                    u2 = a_s ^ F.mul(sig2, b_s)
                    if u1 == 0 or u2 == 0:
                        continue
                    y1 = b ^ sigD
                    y2 = b_s ^ sigD
                    ph1 = F.mul(F.mul(F.mul(y1, y1), y1), F.mul(D2inv, F.inv(u1)))
                    ph2 = F.mul(F.mul(F.mul(y2, y2), y2), F.mul(D2inv, F.inv(u2)))
                    chi[a * q + b] = 1 if (F.tr[ph1] ^ F.tr[ph2]) == 0 else -1

            W = F.fwht_2d(chi)
            g_counts = Counter(abs(w) // q for w in W)
            assert all(abs(w) % q == 0 for w in W)
            q2_egp = sum(abs(w) // q for w in W)

            if f % 2 == 0:
                ratio = F.mul(eta, F.inv(D))
                iota = 1 if (F.log[ratio] % 3 == 0) else 0
                assert iota == expected_iota
            else:
                iota = None

            exp_sum, exp_dist = closed_form_mean_and_dist(f, iota)
            assert q2_egp == exp_sum, f"Mismatch f={f}: {q2_egp} vs {exp_sum}"
            for k in range(5):
                assert g_counts[k] == exp_dist[k], f"Dist mismatch f={f} k={k}"
            assert 9 * q2_egp <= 5 * q * q - q
            total_checks += 1

    # 1B: Reduced model N_b(c) exact enumeration for f = 1..10 (q = 2..1024)
    for f in range(1, 11):
        F = GF2f(f)
        q = F.q
        xis = [1] if f % 2 == 1 else ([1, F.exp[1]] if q >= 4 else [1])
        for idx, xi in enumerate(xis):
            iota = None if f % 2 == 1 else (1 if idx == 0 else 0)
            q2_egp = 0
            hist: Counter[int] = Counter()
            for b in range(q):
                nb = [0] * q
                for t in range(q):
                    t2 = F.mul(t, t)
                    nb[F.mul(t2, t ^ b)] += 1
                for c in range(q):
                    val = abs(nb[c] + nb[c ^ xi] - 2)
                    q2_egp += val
                    hist[val] += 1
            assert q2_egp % 2 == 0
            q2_egp //= 2
            exp_sum, exp_dist = closed_form_mean_and_dist(f, iota)
            assert q2_egp == exp_sum
            if f >= 3:
                for k in range(5):
                    expected_nonneg = exp_dist[k] - (q * q // 2 if k == 0 else 0)
                    assert hist[k] == 2 * expected_nonneg
            assert 9 * q2_egp <= 5 * q * q - q
            total_checks += 1

    # 1C: Hypercube constants c_1, c_2, c_3 & brute-force d = 2 match (ALL q_P in {16, 32, 64})
    law = {0: Fraction(1, 3), 1: Fraction(1, 2), 3: Fraction(1, 6)}
    pmf = {0: Fraction(1)}
    c_vals = {}
    for step in range(1, 9):
        nxt: dict[int, Fraction] = {}
        for s, ps in pmf.items():
            for x, px in law.items():
                nxt[s + x] = nxt.get(s + x, Fraction(0)) + ps * px
        pmf = nxt
        if step in (2, 4, 8):
            c_vals[step] = Fraction(sum(abs(s - step) * p for s, p in pmf.items()), step)
    assert c_vals[2] == Fraction(5, 9)
    assert c_vals[4] == Fraction(43, 108)
    assert c_vals[8] == Fraction(39299, 139968)

    tested_hyper_qs: list[int] = []
    for f in (4, 5, 6):
        F = GF2f(f)
        q = F.q
        D = rng.randint(1, q - 1)
        D2inv = F.inv(F.mul(D, D))
        sigma = rng.randint(1, q - 1)
        sig2 = F.mul(sigma, sigma)
        # Redraw until the four shift images etas are pairwise distinct (A.15 fix: 0 silent skips!)
        while True:
            v1 = rng.randint(1, q - 1)
            v2 = rng.randint(1, q - 1)
            if v2 == v1:
                continue
            y1 = rng.randint(0, q - 1)
            y2 = rng.randint(0, q - 1)
            V_shifts = [(0, 0), (v1, y1), (v2, y2), (v1 ^ v2, y1 ^ y2)]
            etas = [v0 ^ F.mul(sig2, yb) for v0, yb in V_shifts]
            if len(set(etas)) == 4:
                break

        chi4 = [0] * (q * q)
        sigD = F.mul(sigma, D)
        for a in range(q):
            for b in range(q):
                bad = False
                ph = 0
                for v0, yb in V_shifts:
                    uu = (a ^ v0) ^ F.mul(sig2, b ^ yb)
                    if uu == 0:
                        bad = True
                        break
                    yy = (b ^ yb) ^ sigD
                    term = F.mul(F.mul(F.mul(yy, yy), yy), F.mul(D2inv, F.inv(uu)))
                    ph ^= F.tr[term]
                if not bad:
                    chi4[a * q + b] = 1 if ph == 0 else -1
        W4 = F.fwht_2d(chi4)
        assert all(abs(w) % q == 0 for w in W4)
        max_g4 = max(abs(w) // q for w in W4)
        assert max_g4 <= 8  # Local L^inf bound ||g_P^{(2)}||_inf <= 2 N_V = 8 (Corollary 15)

        # Verify Proposition 5.6(i) coset reduction Phi_2(K') matches exact multiset
        e1, e2, e3 = etas[1], etas[2], etas[3]
        p_coeff = [0, 1]
        for e in (e1, e2, e3):
            nxt_p = [0] * (len(p_coeff) + 1)
            for idx_c, cc in enumerate(p_coeff):
                nxt_p[idx_c] ^= F.mul(cc, e)
                nxt_p[idx_c + 1] ^= cc
            p_coeff = nxt_p
        assert len(p_coeff) == 5 and p_coeff[0] == 0 and p_coeff[3] == 0 and p_coeff[4] == 1
        l0, l1 = p_coeff[1], p_coeff[2]
        assert l0 != 0
        l1_half = F.sqrt(l1)
        alpha_V = F.pow(F.mul(F.sqrt(l0), F.inv(D)), 1 << (f - 2))
        alpha_inv = F.inv(alpha_V)
        K_ker = []
        for Z in range(q):
            Z2 = F.mul(Z, Z)
            Z4 = F.mul(Z2, Z2)
            if (F.mul(l0, Z4) ^ F.mul(l1_half, Z2) ^ Z) == 0:
                K_ker.append(F.mul(alpha_inv, Z))
        assert len(K_ker) == 4
        coset_vals = []
        for b in range(q):
            nb = [0] * q
            for t in range(q):
                nb[F.mul(F.mul(t, t), t ^ b)] += 1
            for c in range(q):
                coset_vals.append(abs(sum(nb[c ^ k] for k in K_ker) - 4))
        brute_hist = Counter(abs(w) // q for w in W4)
        coset_hist = Counter(coset_vals)
        for k_val in range(1, max_g4 + 1):
            assert coset_hist[k_val] == 4 * brute_hist[k_val], f"Proposition 5.6(i) mismatch f={f} k={k_val}"
        assert sum(abs(w) // q for w in W4) * 4 == sum(coset_vals)
        tested_hyper_qs.append(q)
        total_checks += 1

    assert tested_hyper_qs == [16, 32, 64], f"Missing hypercube q_P values: {tested_hyper_qs}"
    print(f"      PASS Part I: {total_checks} exact Walsh/dist/Prop 5.6(i) checks (q_P={tested_hyper_qs}), 0 mismatches.")
    return total_checks


# =========================================================================== #
#  Part II checks: F_2[T] polynomial algebra & Full-Modulus Parseval (Lemma 5.5)
# =========================================================================== #

def deg(a: int) -> int:
    return a.bit_length() - 1


def poly_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def poly_divmod(a: int, b: int) -> tuple[int, int]:
    assert b != 0
    db = deg(b)
    q = 0
    r = a
    while r and deg(r) >= db:
        sh = deg(r) - db
        q ^= 1 << sh
        r ^= b << sh
    return q, r


def poly_gcd(a: int, b: int) -> int:
    while b:
        _, r = poly_divmod(a, b)
        a, b = b, r
    return a


def poly_inv_mod(a: int, m: int) -> int:
    r0, r1 = m, poly_divmod(a, m)[1]
    t0, t1 = 0, 1
    while r1 != 0:
        q, r2 = poly_divmod(r0, r1)
        t0, t1 = t1, t0 ^ poly_mul(q, t1)
        r0, r1 = r1, r2
    assert r0 == 1
    return poly_divmod(t0, m)[1]


def poly_deriv(a: int) -> int:
    res = 0
    k = 1
    while (1 << k) <= a:
        if (a >> k) & 1:
            res ^= 1 << (k - 1)
        k += 2
    return res


def frob_split(F: int) -> tuple[int, int]:
    F0 = 0
    F1 = 0
    pos = 0
    while F:
        if F & 1:
            F0 ^= 1 << pos
        if F & 2:
            F1 ^= 1 << pos
        F >>= 2
        pos += 1
    return F0, F1


def frob_combine(F0: int, F1: int) -> int:
    def sq(p: int) -> int:
        res = 0
        i = 0
        while p:
            if p & 1:
                res ^= 1 << (2 * i)
            p >>= 1
            i += 1
        return res
    return sq(F0) ^ (sq(F1) << 1)


def is_irreducible(p: int) -> bool:
    d = deg(p)
    if d <= 0:
        return False
    x = 2
    cur = x
    for _ in range(1, d // 2 + 1):
        cur = poly_divmod(poly_mul(cur, cur), p)[1]
        if poly_gcd(cur ^ x, p) != 1:
            return False
    return True


_IRREPS_BY_DEG: dict[int, list[int]] | None = None


def get_irreps_up_to(max_d: int = 10) -> dict[int, list[int]]:
    global _IRREPS_BY_DEG
    if _IRREPS_BY_DEG is not None:
        return _IRREPS_BY_DEG
    by_d: dict[int, list[int]] = {}
    for j in range(1, max_d + 1):
        by_d[j] = [p for p in range(1 << j, 1 << (j + 1)) if is_irreducible(p)]
    _IRREPS_BY_DEG = by_d
    return by_d


def factor_f2(F: int) -> list[tuple[int, int]]:
    assert F != 0
    by_d = get_irreps_up_to(10)
    factors = []
    rem = F
    for j in range(1, deg(F) + 1):
        if deg(rem) < 2 * j:
            break
        cands = by_d[j] if j in by_d else range(1 << j, 1 << (j + 1))
        for cand in cands:
            if j not in by_d and not is_irreducible(cand):
                continue
            exp = 0
            while True:
                q, r = poly_divmod(rem, cand)
                if r == 0:
                    exp += 1
                    rem = q
                else:
                    break
            if exp > 0:
                factors.append((cand, exp))
    if rem != 1:
        factors.append((rem, 1))
    return factors


def mu_f2(F: int) -> int:
    if F == 0:
        return 0
    F0, F1 = frob_split(F)
    if poly_gcd(F0, F1) != 1:
        return 0
    fac = factor_f2(F)
    for _, e in fac:
        if e > 1:
            return 0
    return -1 if (len(fac) % 2 == 1) else 1


def residue_lambda(z: int, mod: int) -> int:
    d = deg(mod)
    _, r = poly_divmod(z, mod)
    return (r >> (d - 1)) & 1


def hensel_res_Pe(P: int, e: int, F1: int, A: int, B: int) -> int:
    """Exact char-2 evaluation of psi_{P^e, F1}(A, B) in F_2 via Hensel series."""
    Pe = 1
    for _ in range(e):
        Pe = poly_mul(Pe, P)
    dp = deg(P)
    F0 = frob_combine(A, B)
    _, D = frob_split(F1)
    M_oth, rem_chk = poly_divmod(F1, Pe)
    assert rem_chk == 0
    P2e = poly_mul(Pe, Pe)

    def sq(u: int) -> int:
        return poly_mul(u, u)

    B2 = sq(B)
    B4 = sq(B2)
    D2 = sq(D)
    D4 = sq(D2)
    D6 = poly_mul(D4, D2)
    term1 = poly_mul(2, poly_mul(B2, B4 ^ poly_mul(2, D4)))
    term1 = poly_mul(term1, F0)
    term2 = poly_mul(8, poly_mul(D6, poly_mul(M_oth, Pe)))
    num = term1 ^ term2
    den_unit = poly_mul(sq(F0), sq(M_oth))
    inv_unit = poly_inv_mod(den_unit, P2e)
    Q_mod = poly_divmod(poly_mul(num, inv_unit), P2e)[1]

    def ep_mul(x: int, y: int) -> int:
        return poly_divmod(poly_mul(x, y), P)[1]

    P_der = poly_deriv(P)
    inv_Pder = poly_inv_mod(P_der, P)
    M = 2 * e

    def s_add(a_s: list[int], b_s: list[int]) -> list[int]:
        return [x ^ y for x, y in zip(a_s, b_s)]

    def s_mul(a_s: list[int], b_s: list[int]) -> list[int]:
        out = [0] * M
        for i in range(M):
            ai = a_s[i]
            if ai == 0:
                continue
            for j in range(M - i):
                bj = b_s[j]
                if bj:
                    out[i + j] ^= ep_mul(ai, bj)
        return out

    def eval_poly_series(poly_int: int, T_s: list[int]) -> list[int]:
        res = [0] * M
        for bit in range(deg(poly_int), -1, -1):
            res = s_mul(res, T_s)
            if (poly_int >> bit) & 1:
                res[0] ^= 1
        return res

    T_s = [0] * M
    T_s[0] = poly_divmod(2, P)[1]
    u_s = [0] * M
    u_s[1] = 1
    for _ in range(M):
        P_val = eval_poly_series(P, T_s)
        diff = s_add(P_val, u_s)
        Pder_val = eval_poly_series(P_der, T_s)
        inv_s = [0] * M
        inv_s[0] = inv_Pder
        for k in range(1, M):
            acc = 0
            for i in range(1, k + 1):
                acc ^= ep_mul(Pder_val[i], inv_s[k - i])
            inv_s[k] = ep_mul(acc, inv_Pder)
        step = s_mul(diff, inv_s)
        if all(x == 0 for x in step):
            break
        T_s = s_add(T_s, step)

    assert eval_poly_series(P, T_s) == u_s
    dT_s = [T_s[k + 1] if (k % 2 == 0 and k + 1 < M) else 0 for k in range(M)]
    Q_val = eval_poly_series(Q_mod, T_s)
    coeff = s_mul(Q_val, dT_s)[M - 1]
    tr = 0
    cur = coeff
    for _ in range(dp):
        tr ^= cur
        cur = ep_mul(cur, cur)
    assert cur == coeff and tr in (0, 1)
    return tr


def chi_Pe_val(P: int, e: int, F1: int, h0: int, A: int, B: int) -> int:
    F0 = frob_combine(A, B)
    if poly_gcd(F0, P) != 1 or poly_gcd(F0 ^ h0, P) != 1:
        return 0
    h00, h01 = frob_split(h0)
    p1 = hensel_res_Pe(P, e, F1, A, B)
    p2 = hensel_res_Pe(P, e, F1, A ^ h00, B ^ h01)
    return 1 if (p1 ^ p2) == 0 else -1


def check_part_ii_full_modulus_parseval() -> int:
    print("[S2] Checking Part II Full-Modulus Parseval (Lemma 5.5) over F_2[T]...")
    rng = random.Random(20261205)
    irreps = {
        1: [0b10, 0b11],
        2: [0b111],
        3: [0b1011, 0b1101],
    }
    checks = 0
    configs = []

    # Explicit full-chain fibres (deg F_1 <= 6) with D_1 != 1 (Appendix A.14 fix!)
    P2 = 0b111          # T^2 + T + 1
    P3 = 0b1011         # T^3 + T + 1
    P4 = 0b10011        # T^4 + T + 1
    assert is_irreducible(P2) and is_irreducible(P3) and is_irreducible(P4)
    # (1) m=6, F1 = P2 * P3 (d=5, k=1, Lk=2), H=1, D1=P2 (deg 2 <= Lk), D2=P3, h0=1
    configs.append((6, poly_mul(P2, P3), 1, 1, poly_mul(P2, P3), P2, [P2, P3], []))
    # (2) m=7, F1 = P2 * P4 (d=6, k=1, Lk=2), H=1, D1=P2 (deg 2 <= Lk), D2=P4, h0=1
    configs.append((7, poly_mul(P2, P4), 1, 1, poly_mul(P2, P4), P2, [P2, P4], []))
    # (3) m=7, F1 = T * P2 * P3 (d=6, k=1, Lk=2), H=1, D1=P2, G0=T (h0=T), D2=P3
    configs.append((7, poly_mul(0b10, poly_mul(P2, P3)), 0b10, 1, poly_mul(0b10, poly_mul(P2, P3)), P2, [P2, P3], [0b10]))

    # Systematic fibres with squarefull H across m = 6, 7, 8, 9
    for m in (6, 7, 8, 9):
        mB = m // 2
        trial = 0
        while len([c for c in configs if c[0] == m and c[3] != 1]) < 4 and trial < 500:
            trial += 1
            P_h = rng.choice(irreps[1] if m <= 8 else (irreps[1] + irreps[2]))
            H = poly_mul(P_h, P_h)
            h_deg = deg(H)
            target_k = 1 if m <= 7 else rng.choice([1, 2])
            d = m - target_k
            deg_M1 = d - h_deg
            if deg_M1 <= 0:
                continue
            M1 = rng.randint(1 << deg_M1, (1 << (deg_M1 + 1)) - 1)
            if poly_gcd(M1, H) != 1:
                continue
            fac_M1 = factor_f2(M1)
            if any(exp > 1 for _, exp in fac_M1):
                continue
            F1 = poly_mul(M1, H)
            if any(c[0] == m and c[1] == F1 for c in configs):
                continue
            h0 = P_h if deg(P_h) == 1 else 1
            for p, _ in fac_M1:
                if deg(p) == 1 and poly_divmod(h0, p)[1] != 0:
                    h0 = poly_mul(h0, p)
            if h0 == 0 or target_k > d - deg(h0):
                continue
            G0_primes = [p for p, _ in fac_M1 if poly_divmod(h0, p)[1] == 0]
            good_primes = [p for p, _ in fac_M1 if poly_divmod(h0, p)[1] != 0]
            D1 = 1
            for p in good_primes:
                if deg(D1) + deg(p) + h_deg <= mB - target_k:
                    D1 = poly_mul(D1, p)
            configs.append((m, F1, h0, H, M1, D1, good_primes, G0_primes))

    # Explicit non-zero out-of-range control fibres with d <= 6 and deg(D1 * H) > Lk
    H_ctrl1 = poly_mul(P2, P2)
    configs.append((5, H_ctrl1, 1, H_ctrl1, 1, 1, [], []))
    configs.append((6, H_ctrl1, 1, H_ctrl1, 1, 1, [], []))
    configs.append((7, poly_mul(0b100, P4), 0b10, 0b100, P4, P4, [P4], []))

    # Explicit multi-prime valid fibre at m = 10 with H = T^2 (h=2), D1 = P2 (deg 2), Lk = 4
    Q_ex = 0b100101  # T^5 + T^2 + 1
    assert is_irreducible(Q_ex)
    configs.append((10, poly_mul(0b100, poly_mul(P2, Q_ex)), 0b10, 0b100, poly_mul(P2, Q_ex), P2, [P2, Q_ex], []))

    valid_tested = 0
    nonzero_valid = 0
    full_chain_d1_nontrivial = 0
    control_tested = 0

    for (m, F1, h0, H, M1, D1, good_primes, G0_primes) in configs:
        d = deg(F1)
        k = m - d
        mA = (m + 1) // 2
        mB = m // 2
        Lk = mB - k
        if Lk < 0:
            continue
        fac_F1 = factor_f2(F1)

        Pe_map: dict[int, int] = {}
        chi_tables: dict[int, list[int]] = {}
        for P, e in fac_F1:
            Pe = 1
            for _ in range(e):
                Pe = poly_mul(Pe, P)
            Pe_map[P] = Pe
            RPe_sz = 1 << deg(Pe)
            tbl = [0] * (RPe_sz * RPe_sz)
            for a1 in range(RPe_sz):
                for a2 in range(RPe_sz):
                    tbl[a1 * RPe_sz + a2] = chi_Pe_val(P, e, F1, h0, a1, a2)
            chi_tables[P] = tbl

        # 2A: Brute-force S(F1; m) vs Theorem 4.1 localization
        S_brute = 0
        for F0_tail in range(1 << m):
            F0 = (1 << m) ^ F0_tail
            F = frob_combine(F0, F1)
            Fh = frob_combine(F0 ^ h0, F1)
            lhs = mu_f2(F) * mu_f2(Fh)
            A, B = frob_split(F0)
            rhs = 1
            for P, _e in fac_F1:
                Pe = Pe_map[P]
                RPe_sz = 1 << deg(Pe)
                a_m = poly_divmod(A, Pe)[1]
                b_m = poly_divmod(B, Pe)[1]
                rhs *= chi_tables[P][a_m * RPe_sz + b_m]
                if rhs == 0:
                    break
            assert lhs == rhs, f"CRT localization mismatch m={m}, F1={bin(F1)}"
            S_brute += lhs

        # Full Fourier chain verification on R^2 when d <= 6
        if d <= 6:
            R_sz = 1 << d
            alpha0 = (1 << (m // 2)) if (m % 2 == 0) else 0
            beta0 = 0 if (m % 2 == 0) else (1 << ((m - 1) // 2))
            x0_A = poly_divmod(alpha0, F1)[1]
            x0_B = poly_divmod(beta0, F1)[1]

            f_table = [0] * (R_sz * R_sz)
            for x1 in range(R_sz):
                mods1 = [poly_divmod(x1, Pe_map[P])[1] for P, _ in fac_F1]
                for x2 in range(R_sz):
                    val = 1
                    for (P, _), a1 in zip(fac_F1, mods1):
                        Pe = Pe_map[P]
                        RPe_sz = 1 << deg(Pe)
                        a2 = poly_divmod(x2, Pe)[1]
                        val *= chi_tables[P][a1 * RPe_sz + a2]
                        if val == 0:
                            break
                    f_table[x1 * R_sz + x2] = val

            sum_x0U = 0
            for a_sub in range(1 << mA):
                x1_mod = poly_divmod(x0_A ^ a_sub, F1)[1]
                for b_sub in range(1 << mB):
                    x2_mod = poly_divmod(x0_B ^ b_sub, F1)[1]
                    sum_x0U += f_table[x1_mod * R_sz + x2_mod]
            assert sum_x0U == S_brute

            u1_lim = 1 << (d - mA)
            u2_lim = 1 << (d - mB)

            local_hats: dict[int, list[int]] = {}
            w_Ps: dict[int, int] = {}
            for P, e in fac_F1:
                Pe = Pe_map[P]
                dpe = deg(Pe)
                RPe_sz = 1 << dpe
                w_Ps[P] = poly_inv_mod(poly_divmod(F1, Pe)[0], Pe)
                duals = [0] * dpe
                for bit_i in range(dpe):
                    for cand in range(RPe_sz):
                        if all(residue_lambda(poly_mul(1 << bit_j, cand), Pe) == (1 if bit_j == bit_i else 0) for bit_j in range(dpe)):
                            duals[bit_i] = cand
                            break
                dmap = [0] * RPe_sz
                for mask in range(RPe_sz):
                    vv = 0
                    for bit_i in range(dpe):
                        if (mask >> bit_i) & 1:
                            vv ^= duals[bit_i]
                    dmap[mask] = vv

                tbl = chi_tables[P]
                tmp = [0] * (RPe_sz * RPe_sz)
                for a1 in range(RPe_sz):
                    frow = GF2f.fwht_1d(tbl[a1 * RPe_sz : (a1 + 1) * RPe_sz])
                    for mb in range(RPe_sz):
                        tmp[a1 * RPe_sz + dmap[mb]] = frow[mb]
                loc = [0] * (RPe_sz * RPe_sz)
                for z2 in range(RPe_sz):
                    fcol = GF2f.fwht_1d([tmp[a1 * RPe_sz + z2] for a1 in range(RPe_sz)])
                    for ma in range(RPe_sz):
                        loc[dmap[ma] * RPe_sz + z2] = fcol[ma]

                local_hats[P] = loc
                sum_sq = sum(v * v for v in loc)
                active_a = sum(1 for v in tbl if v != 0)
                assert sum_sq == (RPe_sz * RPe_sz) * active_a
                sum_abs = sum(abs(v) for v in loc)
                assert sum_abs <= (RPe_sz ** 3)  # Lemma 5.5(ii): <= q_P^{3e}

            sum_fhat_abs = 0
            signed_inv = 0
            for z1 in range(u1_lim):
                for z2 in range(u2_lim):
                    crt_prod = 1
                    for P, e in fac_F1:
                        Pe = Pe_map[P]
                        RPe_sz = 1 << (e * deg(P))
                        zp1 = poly_divmod(poly_mul(w_Ps[P], z1), Pe)[1]
                        zp2 = poly_divmod(poly_mul(w_Ps[P], z2), Pe)[1]
                        crt_prod *= local_hats[P][zp1 * RPe_sz + zp2]
                    if (u1_lim * u2_lim <= 64) or ((z1 * u2_lim + z2) % max(1, (u1_lim * u2_lim) // 16) == 0):
                        direct_fhat = 0
                        for x1 in range(R_sz):
                            lx1 = residue_lambda(poly_mul(x1, z1), F1)
                            for x2 in range(R_sz):
                                lx2 = residue_lambda(poly_mul(x2, z2), F1)
                                direct_fhat += f_table[x1 * R_sz + x2] * (1 if (lx1 ^ lx2) == 0 else -1)
                        assert direct_fhat == crt_prod, f"CRT fhat mismatch m={m}"
                    sign_x0 = 1 if (residue_lambda(poly_mul(x0_A, z1), F1) ^ residue_lambda(poly_mul(x0_B, z2), F1)) == 0 else -1
                    signed_inv += crt_prod * sign_x0
                    sum_fhat_abs += abs(crt_prod)

            assert signed_inv * (1 << m) == S_brute * (R_sz * R_sz)

            # Check Lemma 5.5(iii) chain |S| <= B1 <= B2 <= (5.1) <= B_old when deg(D1 * H) <= Lk
            N_mod = poly_mul(D1, H)
            h_deg = deg(H)
            B1 = sum_fhat_abs * (2.0 ** (m - 2 * d))
            deg_N = deg(N_mod)
            D1_primes = [p for p, _ in factor_f2(D1)] if D1 != 1 else []
            H_primes = [p for p, e in fac_F1 if e >= 2]
            if deg_N <= Lk:
                sum_N_prod = 1
                for p in D1_primes + H_primes:
                    sum_N_prod *= sum(abs(v) for v in local_hats[p])
                sup_rest = 1
                D2_cnt = 0
                for p in good_primes:
                    if p not in D1_primes:
                        D2_cnt += 1
                        sup_rest *= max(abs(v) for v in local_hats[p])
                for p in G0_primes:
                    sup_rest *= max(abs(v) for v in local_hats[p])
                B2 = (2.0 ** (-2 * deg_N)) * sum_N_prod * sup_rest
                prod_egp = 1.0
                for p in D1_primes:
                    qp = 1 << deg(p)
                    prod_egp *= sum(abs(v) for v in local_hats[p]) / (qp ** 3)
                G0_deg = sum(deg(p) for p in G0_primes)
                B_new = (2 ** d) * (2 ** G0_deg) * (4 ** D2_cnt) * prod_egp
                B_old = (2 ** h_deg) * B_new
                assert abs(S_brute) <= B1 + 1e-9 <= B2 + 1e-9 <= B_new + 1e-9 <= B_old + 1e-9
                lhs_surj = 0
                for z1 in range(u1_lim):
                    for z2 in range(u2_lim):
                        pr = 1
                        for p in D1_primes + H_primes:
                            Pe = Pe_map[p]
                            RPe_sz = 1 << deg(Pe)
                            zp1 = poly_divmod(poly_mul(w_Ps[p], z1), Pe)[1]
                            zp2 = poly_divmod(poly_mul(w_Ps[p], z2), Pe)[1]
                            pr *= abs(local_hats[p][zp1 * RPe_sz + zp2])
                        lhs_surj += pr
                rhs_surj = (u1_lim * u2_lim // (1 << (2 * deg_N))) * sum_N_prod
                assert lhs_surj == rhs_surj, f"Uniform surjectivity failed: {lhs_surj} != {rhs_surj}"
                valid_tested += 1
                if B_new > 0:
                    nonzero_valid += 1
                if D1 != 1:
                    assert S_brute != 0 or B_new > 0
                    full_chain_d1_nontrivial += 1
            else:
                lhs_surj = 0
                sum_N_prod = 1
                for p in D1_primes + H_primes:
                    sum_N_prod *= sum(abs(v) for v in local_hats[p])
                for z1 in range(u1_lim):
                    for z2 in range(u2_lim):
                        pr = 1
                        for p in D1_primes + H_primes:
                            Pe = Pe_map[p]
                            RPe_sz = 1 << deg(Pe)
                            zp1 = poly_divmod(poly_mul(w_Ps[p], z1), Pe)[1]
                            zp2 = poly_divmod(poly_mul(w_Ps[p], z2), Pe)[1]
                            pr *= abs(local_hats[p][zp1 * RPe_sz + zp2])
                        lhs_surj += pr
                expected_if_surj = (u1_lim * u2_lim * sum_N_prod) / (1 << (2 * deg_N))
                if abs(lhs_surj - expected_if_surj) > 1e-6:
                    control_tested += 1
            checks += 1
        else:
            if deg(D1) + deg(H) <= Lk:
                D1_primes = [p for p, _ in factor_f2(D1)] if D1 != 1 else []
                D2_cnt = sum(1 for p in good_primes if p not in D1_primes)
                G0_deg = sum(deg(p) for p in G0_primes)
                prod_egp = 1.0
                for p in D1_primes:
                    qp = 1 << deg(p)
                    prod_egp *= (5.0 / 9.0 - 1.0 / (9.0 * qp))
                B_new_upper = (2 ** d) * (2 ** G0_deg) * (4 ** D2_cnt) * prod_egp
                assert abs(S_brute) <= B_new_upper + 1e-9
                valid_tested += 1
                if B_new_upper > 0:
                    nonzero_valid += 1
                checks += 1

    assert valid_tested >= 10
    assert nonzero_valid >= 6
    assert full_chain_d1_nontrivial >= 3, f"Expected >= 3 full-chain fibres with D_1 != 1, got {full_chain_d1_nontrivial}"
    assert control_tested >= 2
    print(
        f"      PASS Part II: {checks} F_2[T] CRT + Lemma 5.5 checks "
        f"({valid_tested} valid chains [{full_chain_d1_nontrivial} with D_1 != 1 at deg F_1 <= 6], "
        f"{control_tested} out-of-range controls), 0 mismatches."
    )
    return checks


# =========================================================================== #
#  Part III checks: Compact Round 2 Part I (W(8) & Prop. 3) & Part II (Thm 14)
# =========================================================================== #

def _subspace_poly_coeffs(F: GF2f, basis: list[int]) -> list[int]:
    coeffs = [1]
    for e in basis:
        val = 0
        pw = e
        for c in coeffs:
            val ^= F.mul(c, pw)
            pw = F.mul(pw, pw)
        assert val != 0
        nxt = [0] * (len(coeffs) + 1)
        for j, c in enumerate(coeffs):
            nxt[j] ^= F.mul(val, c)
            nxt[j + 1] ^= F.mul(c, c)
        coeffs = nxt
    return coeffs


def _solve_moore(F: GF2f, basis: list[int], vals: list[int]) -> list[int]:
    d = len(basis)
    mat = []
    for k in range(d):
        row = []
        pw = basis[k]
        for _ in range(d):
            row.append(pw)
            pw = F.mul(pw, pw)
        row.append(vals[k])
        mat.append(row)
    for col in range(d):
        piv = next(r for r in range(col, d) if mat[r][col] != 0)
        mat[col], mat[piv] = mat[piv], mat[col]
        inv_p = F.inv(mat[col][col])
        for c in range(col, d + 1):
            mat[col][c] = F.mul(mat[col][c], inv_p)
        for r in range(d):
            if r != col and mat[r][col] != 0:
                fac = mat[r][col]
                for c in range(col, d + 1):
                    mat[r][c] ^= F.mul(fac, mat[col][c])
    return [mat[i][d] for i in range(d)]


def check_part_iii_round2_upgrades() -> int:
    print("[S3] Checking Round 2 Upgrades: W(8), Prop. 3 (Case A), & Thms. 13-14 / Cor. 15...")
    rng = random.Random(20261206)
    checks = 0

    # 3A: Lemma 1 (W(8)): generic <= 8 q_P, degenerate <= 4 q_P
    for f in (3, 4, 5, 6):
        F = GF2f(f)
        q = F.q
        sigma = rng.randrange(q)
        sig2 = F.mul(sigma, sigma)
        D = rng.randrange(1, q)
        sigD = F.mul(sigma, D)
        D2inv = F.inv(F.mul(D, D))
        eta = rng.randrange(1, q)
        h01 = rng.randrange(q)
        h00 = eta ^ F.mul(sig2, h01)
        chi = [0] * (q * q)
        for a in range(q):
            for b in range(q):
                x = a ^ F.mul(sig2, b)
                if x == 0 or x == eta:
                    continue
                y1, y2 = b ^ sigD, b ^ h01 ^ sigD
                ph1 = F.mul(F.pow(y1, 3), F.mul(D2inv, F.inv(x)))
                ph2 = F.mul(F.pow(y2, 3), F.mul(D2inv, F.inv(x ^ eta)))
                chi[a * q + b] = 1 if (F.tr[ph1] ^ F.tr[ph2]) == 0 else -1
        for _ in range(4):
            # Degenerate: delta_u = 0, s0 != 0
            s0 = rng.randrange(1, q)
            d1, d2 = F.mul(sig2, s0), s0
            W_deg = F.fwht_2d([chi[a * q + b] * chi[(a ^ d1) * q + (b ^ d2)] for a in range(q) for b in range(q)])
            assert max(abs(v) for v in W_deg) <= 4 * q
            # Generic: delta_u not in {0, eta}
            du = rng.randrange(1, q)
            while du == eta:
                du = rng.randrange(1, q)
            d2g = rng.randrange(q)
            d1g = du ^ F.mul(sig2, d2g)
            W_gen = F.fwht_2d([chi[a * q + b] * chi[(a ^ d1g) * q + (b ^ d2g)] for a in range(q) for b in range(q)])
            assert max(abs(v) for v in W_gen) <= 8 * q
            checks += 2

    # 3B: Proposition 3 (Case A fibre van der Corput) on real F_2[T] fibres
    for m, Fa, Fb, h0 in (
        (8, 0b1011, 0b10011, 1),               # k=1, da=3=mB-k, db=4=mA (boundary!)
        (9, 0b111, poly_mul(0b1011, 0b1101), 1),  # k=1, da=2, db=6, omega_b=2
    ):
        F1 = poly_mul(Fa, Fb)
        d = deg(F1)
        k = m - d
        mA, mB = (m + 1) // 2, m // 2
        da, db = deg(Fa), deg(Fb)
        fac_Fb = factor_f2(Fb)
        wb = len(fac_Fb)
        alpha0 = (1 << (m // 2)) if (m % 2 == 0) else 0
        beta0 = 0 if (m % 2 == 0) else (1 << ((m - 1) // 2))
        fb_tbl: dict[tuple[int, int], int] = {}
        S_val = 0
        for a_off in range(1 << mA):
            A = alpha0 ^ a_off
            for b_off in range(1 << mB):
                B = beta0 ^ b_off
                F0 = frob_combine(A, B)
                S_val += mu_f2(frob_combine(F0, F1)) * mu_f2(frob_combine(F0 ^ h0, F1))
                vb = 1
                for P, e in fac_Fb:
                    vb *= chi_Pe_val(P, e, F1, h0, A, B)
                    if vb == 0:
                        break
                fb_tbl[(A, B)] = vb
        sum_C = 0
        for t1 in range(1 << (mA - da)):
            d1 = poly_mul(Fa, t1)
            for t2 in range(1 << (mB - da)):
                d2 = poly_mul(Fa, t2)
                c_val = 0
                for a_off in range(1 << mA):
                    A = alpha0 ^ a_off
                    for b_off in range(1 << mB):
                        B = beta0 ^ b_off
                        c_val += fb_tbl[(A, B)] * fb_tbl[(A ^ d1, B ^ d2)]
                sum_C += c_val
        assert S_val * S_val <= (1 << (2 * da)) * sum_C
        prop3_rhs = 2 * (16 ** wb) * (1 << (2 * m - k - da)) + 2 * (24 ** wb) * (1 << (m + 2 * da))
        assert S_val * S_val <= prop3_rhs
        checks += 1

    # 3C: Theorems 13-14 signed closed form & Corollary 15 ||g^{(d)}||_inf <= 2^{d+1}
    for d in (1, 2, 3):
        N = 1 << d
        for f in (max(4, d + 1), 6):
            F = GF2f(f)
            q = F.q
            sigma = rng.randrange(q)
            sig2 = F.mul(sigma, sigma)
            D = rng.randrange(1, q)
            sigD = F.mul(sigma, D)
            D2inv = F.inv(F.mul(D, D))
            basis_eta: list[int] = []
            span = {0}
            while len(basis_eta) < d:
                cand = rng.randrange(1, q)
                if cand not in span:
                    basis_eta.append(cand)
                    span = span | {x ^ cand for x in span}
            basis_s = [rng.randrange(q) for _ in range(d)]

            V_list = [0] * N
            s_list = [0] * N
            for mask in range(N):
                et, sv = 0, 0
                for j in range(d):
                    if (mask >> j) & 1:
                        et ^= basis_eta[j]
                        sv ^= basis_s[j]
                V_list[mask], s_list[mask] = et, sv

            # Brute-force chi_P^V and 2D FWHT
            chi = [0] * (q * q)
            for a in range(q):
                for b in range(q):
                    x = a ^ F.mul(sig2, b)
                    if x in span:
                        continue
                    acc = 0
                    for idx in range(N):
                        y = b ^ s_list[idx] ^ sigD
                        acc ^= F.mul(F.pow(y, 3), F.mul(D2inv, F.inv(x ^ V_list[idx])))
                    chi[a * q + b] = 1 if F.tr[acc] == 0 else -1
            W_brute = F.fwht_2d(chi)

            # Theorem 14 exact signed formula
            L_c = _subspace_poly_coeffs(F, basis_eta)
            l0, l_dm1 = L_c[0], L_c[d - 1]
            lam_c = _solve_moore(F, basis_eta, basis_s)
            c_dm1 = lam_c[d - 1]
            c_dm2 = lam_c[d - 2] if d >= 2 else 0
            kappa1 = F.mul(l0, F.mul(c_dm1, c_dm1))
            kappa0 = F.mul(l0, F.mul(c_dm1, F.mul(c_dm2, c_dm2)) ^ F.mul(l_dm1, F.pow(c_dm1, 3)))
            alpha_V = F.pow2_inv(F.mul(F.sqrt(l0), F.inv(D)), d)
            Lhat = [0] * q
            for Z in range(q):
                val = 0
                for j in range(d + 1):
                    val ^= F.mul(F.pow2_inv(L_c[j], j), F.pow(Z, 1 << (d - j)))
                Lhat[Z] = val
            V_perp = set(Lhat)
            t2 = [F.mul(t, t) for t in range(q)]
            aV_t3 = [F.mul(alpha_V, F.mul(t2[t], t)) for t in range(q)]
            by_wt: dict[int, dict[int, int]] = {}
            for wt in range(q):
                wtr = F.pow2_inv(wt, d)
                cnt: dict[int, int] = {}
                for t in range(q):
                    u_v = Lhat[aV_t3[t] ^ F.mul(wtr, t2[t])]
                    cnt[u_v] = cnt.get(u_v, 0) + 1
                by_wt[wt] = cnt

            k1_D2 = F.mul(kappa1, D2inv)
            k0_D2 = F.mul(kappa0, D2inv)
            W_t14 = [0] * (q * q)
            for u in range(q):
                for v in range(q):
                    w = F.mul(u, sig2) ^ v
                    wt = w ^ k1_D2
                    lam_star_w = 0
                    for i_c, cc in enumerate(lam_c):
                        lam_star_w ^= F.pow2_inv(F.mul(cc, w), i_c)
                    ut = u ^ lam_star_w
                    if ut not in V_perp:
                        continue
                    k0 = F.mul(w, sigD) ^ k0_D2
                    sgn = 1 if F.tr[k0] == 0 else -1
                    W_t14[u * q + v] = sgn * q * (by_wt[wt].get(ut, 0) - N)

            assert W_brute == W_t14, f"Theorem 14 signed mismatch d={d} f={f}"
            assert all(abs(val) % q == 0 and abs(val) // q <= 2 * N for val in W_brute)
            checks += 1

    print(f"      PASS Part III: {checks} Round 2 W(8)/Prop 3/Thms 13-14/Cor 15 checks, 0 mismatches.")
    return checks


def main() -> int:
    t0 = time.perf_counter()
    print("=" * 78)
    print("EXACT WALSH MEANS (5/9), HYPERCUBE THMS 13-14, FULL-MODULUS PARSEVAL & VDC")
    print("=" * 78)
    n1 = check_part_i_exact_walsh()
    n2 = check_part_ii_full_modulus_parseval()
    n3 = check_part_iii_round2_upgrades()
    dt = time.perf_counter() - t0
    print("-" * 78)
    print(f"ALL CHECKS PASSED ({n1 + n2 + n3} checks, 0 mismatches) in {dt:.2f}s | EXIT=0")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
