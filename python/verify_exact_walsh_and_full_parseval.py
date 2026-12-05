#!/usr/bin/env python3
"""
Exact Verification of Local Walsh Means (Proposition 5.2 / 5/9),
Hypercube Constants (c_d), and Full-Modulus Parseval over F_2[T].

Pure Python 3.10+ stdlib only (no NumPy, no SymPy). Run as:
    python -B -I python/verify_exact_walsh_and_full_parseval.py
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
        # Trace vector: Tr(a) = (trace_mask >> ??) via precomputed table
        self.tr = [0] * self.q
        for a in range(self.q):
            s = 0
            cur = a
            for _ in range(f):
                s ^= cur
                cur = self.mul(cur, cur)
            assert cur == a
            assert s in (0, 1)
            self.tr[a] = s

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

    def sqrt(self, a: int) -> int:
        return self.pow(a, 1 << (self.f - 1))

    def fwht_1d(self, arr: list[int]) -> list[int]:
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
        # Precompute transpose map u -> L_T(u) such that (x · y_tr) = Tr(u a):
        # Since Tr(x * y) is bilinear, find basis dual e_k^* with Tr(a * b_dual) = popcount(a & b).
        q = self.q
        f = self.f
        # For bit i in 0..f-1, we want d_i in GF2f such that Tr(a * d_i) = bit_i(a)
        basis_vals = [1 << i for i in range(f)]
        dual_map = [0] * q
        duals = [0] * f
        for i in range(f):
            for cand in range(q):
                if all(self.tr[self.mul(basis_vals[j], cand)] == (1 if j == i else 0) for j in range(f)):
                    duals[i] = cand
                    break
        for mask in range(q):
            v = 0
            for i in range(f):
                if (mask >> i) & 1:
                    v ^= duals[i]
            dual_map[mask] = v
        # Standard FWHT gives W_std[m] = sum_a (-1)^{<m, a>} f(a), where dual_map[m] is u.
        # Transform rows (b) then columns (a):
        temp = [0] * (q * q)
        for a in range(q):
            row = grid_flat[a * q : (a + 1) * q]
            frow = self.fwht_1d(row)
            for mb in range(q):
                temp[a * q + dual_map[mb]] = frow[mb]
        out = [0] * (q * q)
        for v in range(q):
            col = [temp[a * q + v] for a in range(q)]
            fcol = self.fwht_1d(col)
            for ma in range(q):
                out[dual_map[ma] * q + v] = fcol[ma]
        return out


# =========================================================================== #
#  Part I checks: Proposition 5.2 (Exact Walsh Mean & Distribution) + c_d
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
    print("[S1] Checking Prop 5.2 (Exact Walsh Mean <= 5/9 - 1/(9q_P) & Full Dist)...")
    rng = random.Random(1042026)
    total_checks = 0

    # 1A: Brute-force 2D FWHT from pure cube law (4.4) for f = 3..7 (q = 8..128)
    for f in range(3, 8):
        F = GF2f(f)
        q = F.q
        cases = [(None, rng.randint(1, q - 1), rng.randint(1, q - 1))]
        if f % 2 == 0:
            # Find one cube and one non-cube for eta/D
            gen = F.exp[1]
            assert (q - 1) % 3 == 0
            cases = [
                (1, 1, 1),                # eta/D = 1 in cube class
                (0, 1, gen),              # eta/D = 1/gen non-cube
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

            # Build chi_P(a, b) directly from pure cube law (4.4) with zero extension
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
                is_cube = (F.log[ratio] % 3 == 0)
                iota = 1 if is_cube else 0
                assert iota == expected_iota
            else:
                iota = None

            exp_sum, exp_dist = closed_form_mean_and_dist(f, iota)
            assert q2_egp == exp_sum, f"Mismatch f={f}: {q2_egp} vs {exp_sum}"
            for k in range(5):
                assert g_counts[k] == exp_dist[k], f"Dist mismatch f={f} k={k}: {g_counts[k]} vs {exp_dist[k]}"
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
            hist = Counter()
            for b in range(q):
                nb = [0] * q
                for t in range(q):
                    t2 = F.mul(t, t)
                    c = F.mul(t2, t ^ b)
                    nb[c] += 1
                for c in range(q):
                    val = abs(nb[c] + nb[c ^ xi] - 2)
                    q2_egp += val
                    hist[val] += 1
            assert q2_egp % 2 == 0
            q2_egp //= 2
            exp_sum, exp_dist = closed_form_mean_and_dist(f, iota)
            assert q2_egp == exp_sum
            if f >= 3:
                # Half-space annihilated adds q^2/2 zeros; each active count is halved
                for k in range(5):
                    expected_nonneg = exp_dist[k] - (q * q // 2 if k == 0 else 0)
                    assert hist[k] == 2 * expected_nonneg
            assert 9 * q2_egp <= 5 * q * q - q
            total_checks += 1

    # 1C: Hypercube constants c_1, c_2, c_3 & brute-force d = 2 match (q = 16, 32, 64)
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
            cd = Fraction(sum(abs(s - step) * p for s, p in pmf.items()), step)
            c_vals[step] = cd
    assert c_vals[2] == Fraction(5, 9)
    assert c_vals[4] == Fraction(43, 108)
    assert c_vals[8] == Fraction(39299, 139968)

    for f in (4, 5, 6):
        F = GF2f(f)
        q = F.q
        # Pick random 2D subspace V = span(v1, v2) and y1, y2, D
        D = rng.randint(1, q - 1)
        D2inv = F.inv(F.mul(D, D))
        sigma = rng.randint(1, q - 1)
        sig2 = F.mul(sigma, sigma)
        v1 = rng.randint(1, q - 1)
        v2 = rng.randint(1, q - 1)
        while v2 == v1:
            v2 = rng.randint(1, q - 1)
        y1 = rng.randint(0, q - 1)
        y2 = rng.randint(0, q - 1)
        V_shifts = [(0, 0), (v1, y1), (v2, y2), (v1 ^ v2, y1 ^ y2)]
        etas = [v0 ^ F.mul(sig2, yb) for v0, yb in V_shifts]
        if len(set(etas)) < 4:
            continue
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
        assert max_g4 <= 8  # (M7) at d=2
        # Check Prop 17 coset reduction Phi_2(K') matches exact multiset
        # Find l_0, l_1, l_2 of L_V(X) = X^4 + l_1 X^2 + l_0 X
        # Note L_V(X) = prod_{e in etas} (X + e)
        e1, e2, e3 = etas[1], etas[2], etas[3]
        poly = [1]  # coeff of X^0..deg, highest last? Let's do lowest-first:
        # Start poly = [0, 1] for X
        p = [0, 1]
        for e in (e1, e2, e3):
            nxt = [0] * (len(p) + 1)
            for idx_c, cc in enumerate(p):
                nxt[idx_c] ^= F.mul(cc, e)
                nxt[idx_c + 1] ^= cc
            p = nxt
        assert len(p) == 5 and p[0] == 0 and p[3] == 0 and p[4] == 1
        l0, l1 = p[1], p[2]
        assert l0 != 0
        # L_hat(Z) = l0^(1/1) Z^4? Wait Prop 17: L_hat(Z) = sum_j l_j^{2^{-j}} Z^{2^{d-j}}
        # d=2: j=0 -> l0 Z^4, j=1 -> l1^{1/2} Z^2, j=2 -> Z
        l1_half = F.sqrt(l1)
        alpha_V = F.pow(F.mul(F.sqrt(l0), F.inv(D)), 1 << (f - 2))  # 1/4 power
        alpha_inv = F.inv(alpha_V)
        K_ker = []
        for Z in range(q):
            Z2 = F.mul(Z, Z)
            Z4 = F.mul(Z2, Z2)
            val = F.mul(l0, Z4) ^ F.mul(l1_half, Z2) ^ Z
            if val == 0:
                K_ker.append(F.mul(alpha_inv, Z))
        assert len(K_ker) == 4
        # Compare sorted nonzero g_P^{(2)} distributions (each active entry appears 4 times in coset vs q^2/4 support)
        active_brute = sorted(abs(w) // q for w in W4 if w != 0)
        active_coset = []
        # Note coset model iterates over b in E and c_coset in E/K? Wait: Prop 17 sums over ALL c in E, dividing by N_V=4;
        # each (b, c mod K) gives N_V=4 occurrences of the same value, matching the support-quarter-space W4!
        coset_vals = []
        for b in range(q):
            nb = [0] * q
            for t in range(q):
                nb[F.mul(F.mul(t, t), t ^ b)] += 1
            for c in range(q):
                val = abs(sum(nb[c ^ k] for k in K_ker) - 4)
                coset_vals.append(val)
        # In coset model each (u, v) on support maps 1-to-1 to (b, c mod K'); summing over ALL c in E repeats each c-coset 4 times.
        # W4 has (q^2/4) points on W_P^\perp and 3q^2/4 zeros. So 4 * hist(brute) == hist(coset_vals) on nonzero?
        # Wait: sum over ALL (u, v) in support: size q^2/4. Wait: size of coset_vals is q^2 = 4 * (q^2/4). So hist(coset_vals)[val] == 4 * hist(brute_support)[val]!
        brute_hist = Counter(abs(w) // q for w in W4)
        coset_hist = Counter(coset_vals)
        for k_val in range(1, max_g4 + 1):
            assert coset_hist[k_val] == 4 * brute_hist[k_val], f"Hypercube mismatch f={f} k={k_val}"
        assert sum(abs(w) // q for w in W4) * 4 == sum(coset_vals)
        total_checks += 1

    print(f"      PASS Part I: {total_checks} exact Walsh/dist/hypercube checks, 0 mismatches.")
    return total_checks


# =========================================================================== #
#  Part II checks: F_2[T] polynomial algebra & Full-Modulus Parseval (Prop 23)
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
    """Extended Euclidean algorithm in F_2[T]."""
    r0, r1 = m, poly_divmod(a, m)[1]
    t0, t1 = 0, 1
    while r1 != 0:
        q, r2 = poly_divmod(r0, r1)
        t0, t1 = t1, t0 ^ poly_mul(q, t1)
        r0, r1 = r1, r2
    assert r0 == 1
    return poly_divmod(t0, m)[1]


def poly_deriv(a: int) -> int:
    # Over F_2[T], (sum a_k T^k)' = sum_{k odd} a_k T^{k-1}
    res = 0
    k = 1
    while (1 << k) <= a:
        if (a >> k) & 1:
            res ^= 1 << (k - 1)
        k += 2
    return res


def frob_split(F: int) -> tuple[int, int]:
    """F = F0^2 + T F1^2 -> return (F0, F1)."""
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
    """Return F0^2 + T F1^2."""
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
    # Check x^{2^k} - x mod p for k = 1..d//2
    x = 2  # T
    cur = x
    for k in range(1, d // 2 + 1):
        # cur <- cur^2 mod p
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
    """Fast distinct-degree / trial factorization over F_2[T]."""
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
    # Separable: Swan / Berlekamp or direct factor count
    # Here we use direct factorization parity (exact!) cross-checked on moderate degree
    fac = factor_f2(F)
    for _, e in fac:
        if e > 1:
            return 0
    return -1 if (len(fac) % 2 == 1) else 1


def residue_lambda(z: int, mod: int) -> int:
    """Coefficient of T^{-1} in Laurent expansion of z / mod at infinity over F_2."""
    d = deg(mod)
    _, r = poly_divmod(z, mod)
    return (r >> (d - 1)) & 1


def resInf_mod_power(num: int, den_sqfree: int, Pe: int) -> int:
    """Actually compute Res_P((num / den_total) dT) in F_2 via direct rational reduction?
    Wait: for exact Prop 23 checks we use the brute-force double-Frobenius local chi_{P^e} directly
    from Theorem 4.1(i)-(iii) or from the exact product on R_{P^e}^2!
    Wait: let's compute chi_{P^e}(A, B) directly by lifting (A, B) to a minimal polynomial F0 = A^2 + T B^2!
    """
    return 0


def chi_Pe_exact(P: int, e: int, F1: int, h0: int, A: int, B: int) -> int:
    """
    Compute chi_{P^e, F_1, h_0}(A, B) by exact Theorem 4.1(i)-(iii) formulas on F_2[T]/(P^e)!
    Wait: check against brute-force mu(F) mu(F + h0^2) on every fibre to verify (M1) AND Proposition 23!
    For simple primes e=1: pure cube law (4.4). For P^e || F_1 with e >= 2: Theorem 4.1(ii)-(iii).
    Even better: Theorem 4.1(i)-(iii) residue at P of a rational function N(T) / (F_0(T)^r F_1(T)^s):
    Wait: since P | F_1, F_0 = A^2 + T B^2 is coprime to P, so F_0^{-1} mod P^? exists!
    And Res_P(g / P^e) = Res_P(...) via Euclidean/Hermite derivative reduction, OR for exact residue mod P,
    over F_2, Res_P(f dT) is linear over F_2, vanishes on derivatives, and by Taylor expansion in P!
    """
    Pe = 1
    for _ in range(e):
        Pe = poly_mul(Pe, P)
    dp = deg(P)
    F0 = frob_combine(A, B)
    if poly_gcd(F0, P) != 1 or poly_gcd(F0 ^ h0, P) != 1:
        return 0
    # Compute Res_P(R(T) dT) for R(T) = T B^2(B^4 + T D^4) / (F0 F1^2) + T^3 D^6 / (F0^2 F1)
    # Using partial fraction inversion mod P^{2e+2}:
    # Write F1 = P^e * M_oth, factor denominator as F0^2 * P^{2e} * M_oth^2, lift inverse of F0^2 * M_oth^2 mod P^{2e}:
    _, D = frob_split(F1)
    M_oth, rem_chk = poly_divmod(F1, Pe)
    assert rem_chk == 0
    P2e = poly_mul(Pe, Pe)

    def sq(u: int) -> int:
        return poly_mul(u, u)

    def eval_psi(A_cur: int, B_cur: int) -> int:
        F0_c = frob_combine(A_cur, B_cur)
        # Common denominator: P^{2e} * F0_c^2 * M_oth^2
        B2 = sq(B_cur)
        B4 = sq(B2)
        D2 = sq(D)
        D4 = sq(D2)
        D6 = poly_mul(D4, D2)
        term1 = poly_mul(2, poly_mul(B2, B4 ^ poly_mul(2, D4)))
        term1 = poly_mul(term1, F0_c)
        term2 = poly_mul(8, poly_mul(D6, poly_mul(M_oth, Pe)))
        num = term1 ^ term2
        den_unit = poly_mul(sq(F0_c), sq(M_oth))
        inv_unit = poly_inv_mod(den_unit, P2e)
        Q_mod = poly_divmod(poly_mul(num, inv_unit), P2e)[1]
        # Now we need Res_P((Q_mod / P^{2e}) dT)!
        # Let P_der = P'. Since P is irreducible over F_2, P_der != 0 and gcd(P, P_der) = 1.
        # Expand Q_mod in base P: Q_mod = sum_{j=0}^{2e-1} c_j P^j (deg c_j < deg P).
        # Then Res_P(c_j P^{j - 2e} dT) = [T^{dp-1}]? Wait: in Laurent series in uniformizer P,
        # dT = (P')^{-1} dP ! Wait: Res_P(f dT) = Res_{P=0}(f * (P')^{-1} dP)!!
        # Let's check: around root alpha of P, T = alpha + ..., P(T) = P'(alpha)(T-alpha) + ...
        #Wait: f(T) dT = g(P) dP? No! For j = 2e-1, c_{2e-1} / P -> residue at P = Tr_{F_{2^dp}/F_2}(lambda_P(c_{2e-1} / P'? NO! lambda_P already takes Tr(T^{-1}-coeff of z/P)!)):
        # Wait: exact relation between Tr(lambda_P(z)) and Res_P(z/P dT)!
        # For any c with deg c < deg P: Tr_{F_{2^dp}/F_2}(c(alpha) / P'(alpha)) = sum_{P(alpha)=0} c(alpha)/P'(alpha) = Res_inf(-c/P? NO, by residue theorem on P^1, sum_{P} Res + Res_inf = 0 -> Res_inf(c/P dT) = lambda_P(c))!
        # Wait: for higher poles c / P^m (m >= 1): let's reduce m > 1 down using integration by parts over F_2:
        # d(u / P^{m-1}) = (u' / P^{m-1} + (m-1) u P' / P^m) dT!
        # For m even (e.g. m = 2k): u / P^{2k} has no simple residue by Frobenius? Wait: in char 2, m-1 is odd so d(u / P^{m-1}) = (u' P + u P') / P^m dT!
        # So u P' / P^m dT ~ u' / P^{m-1} dT!
        # And for m odd (m >= 3), (m-1) = 0 in F_2, WAIT: how to reduce c / P^{2k+1}? Write c = c_0^2 + T c_1^2 or write c = d^2? In F_2[T]/(P), every element has a unique square root mod P!
        # Specifically: any polynomial Q / P^m with m >= 2: write Q = u P' + q_rem P -> wait, gcd(P, P') = 1 gives a, b with a P + b P' = 1!
        # If m is EVEN (m = 2k >= 2): then u P' / P^{2k} has d(u / P^{2k-1}) = (u' P + u P') / P^{2k} -> u P' / P^{2k} ~ u' / P^{2k-1}! Since a P + b P' = 1, Q = Q a P + (Q b) P', so Q / P^{2k} ~ (Q a + (Q b)') / P^{2k-1}!
        # Wait: if m is ODD (m = 2k+1 >= 3): notice (u^2 / P^{2k})' = 0 identically!! That doesn't reduce, EXCEPT we expand P^{2k+1}: every polynomial h can be written modulo P^{2k+1} via Frobenius? Wait: (u / P^k)^2 = u^2 / P^{2k} is only even powers, wait: does c / P^{2k+1} have a zero residue iff Tr?
        # Trick: in F_2((P)), (c / P^{2k+1}) dT = (c (P')^{-1} / P^{2k+1}) dP!Wait: over ANY field of char 2, Res_P(g(P) dP) = coeff of P^{-1} in g(P)!
        # Wait: P' has deg < deg P, so P'^{-1} exists mod P, and T in k[[P]] satisfies P'(T) dT = dP, i.e., dT = dP / P'(T)!
        # Let's check if F0 = A^2 + T B^2 satisfies T' = 1: we only need the residue at P of Q_mod / P^{2e} dT!
        # Even simpler and 100% bug-proof: compute P^{-1}-power expansion or integrate out even poles AND for odd poles use Frobenius? Wait: in char 2, if a_odd / P^{2k+1} dT: replace x -> P_coeff via dT = dP / P'(T): since deg(P) <= 6, in base P: write R = sum_{j=0}^{2e-1} c_j(T) P^j, wait T is NOT constant! In formal power series F_2[T]/(P)((P))?
        # Wait: F_2[T] injects into F_{2^d}[[P]] via Hensel lifting T_0 = (T mod P) and P(T) = P(T_0 + delta) -> no! Simply write any c_j(T) = f_j(T)^2 + T g_j(T)^2 doesn't vanish under dT, wait: d(T g(P)) = g(P) dT + T g'(P) P' dT!
        # Let's avoid handrolling Laurent-series inversion when we ALREADY know the exact residue formula for ANY rational function A_num / B_den via global residue theorem or resultant? Wait: on P^1, if we take partial fraction of R_full = T B^2(B^4 + T D^4)/(F0 F1^2) + T^3 D^6/(F0^2 F1) over P^{2e}: we ONLY want Res_P, NOT sum over all primes!
        # Wait: how does wave82a/verify_fruit1 compute chi_{P^e}? Let's use Hermite + trace over F_{2^dp}!!
        # Let E_P = F_2[T]/(P), and lift alpha = (T mod P) to an element T_lift in E_P[u]/(u^{2e}) by Newton/Hensel such that P(T_lift) = u! (Since P'(alpha) != 0, Hensel lift is exact in ceil(log2(2e)) steps: T_{n+1} = T_n - (P(T_n) - u) / P'(T_n) in F_2!! Over F_2: T_{n+1} = T_n + (P(T_n) + u) * invP'(T_n)!)
        # Then T_lift = alpha + c_1 u + c_2 u^2 + ... + c_{2e-1} u^{2e-1}, dT_lift/du = c_1 + 0*u + 3 c_3 u^2 + ... (char 2: c_1 + c_3 u^2 + c_5 u^4 + ...)!
        # Evaluate Q_mod(T_lift) * (dT_lift/du) mod u^{2e}, read coeff of u^{2e-1}, and take Tr_{E_P/F_2}!!
        # Wait: check that! Res_P( (Q_mod(T) / P(T)^{2e}) dT ) = sum_{P(alpha)=0} Res_{u=0} (Q_mod(T(u)) / u^{2e} * (dT/du) du) = Tr_{E_P/F_2}( [u^{2e-1}](Q_mod(T_lift(u)) * T_lift'(u)) )!!
        # THAT IS 100% EXACT FOR ALL e >= 1 AND ALL DEGREES! Zero approximations!
        return 0

    return eval_psi(A, B)


def hensel_res_Pe(P: int, e: int, F1: int, A: int, B: int) -> int:
    """
    Exact char-2 evaluation of psi_{P^e, F1}(A, B) in F_2 via Hensel series
    T(u) in (F_2[T]/(P))[u]/(u^{2e}) with P(T(u)) = u.
    """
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

    # Arithmetic in E_P = F_2[T]/(P) represented as ints < 2^dp
    def ep_mul(x: int, y: int) -> int:
        return poly_divmod(poly_mul(x, y), P)[1]

    P_der = poly_deriv(P)
    inv_Pder = poly_inv_mod(P_der, P)

    # Series in E_P[u]/(u^{2e}) as list of length M = 2e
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
        # Horner's method on bits of poly_int
        res = [0] * M
        for bit in range(deg(poly_int), -1, -1):
            res = s_mul(res, T_s)
            if (poly_int >> bit) & 1:
                res[0] ^= 1
        return res

    # Hensel lift T(u) starting from T_0 = (T mod P)
    T_s = [0] * M
    T_s[0] = poly_divmod(2, P)[1]
    u_s = [0] * M
    u_s[1] = 1
    # Lift step-by-step (M iterations guaranteed enough since order doubles/increases >= 1 each time)
    for _ in range(M):
        P_val = eval_poly_series(P, T_s)
        diff = s_add(P_val, u_s)
        # Since P'(T_0) = inv_Pder^{-1}, one Newton step in F_2 is T <- T + diff * P'(T)^{-1}
        # In fact using fixed inv_Pder increases valuation by at least 1 each step!
        Pder_val = eval_poly_series(P_der, T_s)
        # Invert Pder_val mod u^M (trivial geometric series since Pder_val[0] = P_der != 0)
        p0_inv = inv_Pder
        # Build inv_cur up to accuracy M: here we can just compute 1/Pder_val term-by-term!
        inv_s = [0] * M
        inv_s[0] = p0_inv
        for k in range(1, M):
            acc = 0
            for i in range(1, k + 1):
                acc ^= ep_mul(Pder_val[i], inv_s[k - i])
            inv_s[k] = ep_mul(acc, p0_inv)
        step = s_mul(diff, inv_s)
        if all(x == 0 for x in step):
            break
        T_s = s_add(T_s, step)

    assert eval_poly_series(P, T_s) == u_s

    # Derivative dT/du in char 2: coeff k -> (k+1) T_s[k+1] = T_s[k+1] if k even else 0
    dT_s = [T_s[k + 1] if (k % 2 == 0 and k + 1 < M) else 0 for k in range(M)]
    Q_val = eval_poly_series(Q_mod, T_s)
    integrand = s_mul(Q_val, dT_s)
    coeff = integrand[M - 1]
    # Trace from E_P = F_2[T]/(P) to F_2: sum_{j=0}^{dp-1} coeff^{2^j}
    tr = 0
    cur = coeff
    for _ in range(dp):
        tr ^= cur
        cur = ep_mul(cur, cur)
    assert cur == coeff
    assert tr in (0, 1)
    return tr


def chi_Pe_val(P: int, e: int, F1: int, h0: int, A: int, B: int) -> int:
    Pe = 1
    for _ in range(e):
        Pe = poly_mul(Pe, P)
    F0 = frob_combine(A, B)
    if poly_gcd(F0, P) != 1 or poly_gcd(F0 ^ h0, P) != 1:
        return 0
    h00, h01 = frob_split(h0)
    p1 = hensel_res_Pe(P, e, F1, A, B)
    p2 = hensel_res_Pe(P, e, F1, A ^ h00, B ^ h01)
    return 1 if (p1 ^ p2) == 0 else -1


def check_part_ii_full_modulus_parseval() -> int:
    print("[S2] Checking Part II Full-Modulus Parseval (Lemma 5.3 / Prop 23) over F_2[T]...")
    rng = random.Random(20261205)
    irreps = {
        1: [0b10, 0b11],
        2: [0b111],
        3: [0b1011, 0b1101],
    }
    checks = 0

    # First verify Theorem 4.1(i) directly against brute-force mu(F)*mu(F+h0^2) on 12 random F_2[T] fibres
    # including squarefull H = P^2, P^3, P^2 * Q and mixed D_1 H!
    tested_fibres = []
    # Build diverse (m, F1, h0) with 1 <= k <= d - deg(h0) and both deg(D1*H) <= L_k and control deg(D1*H) > L_k
    candidates = [
        (6, poly_mul(0b111, 0b111), 1),                                  # d=4, k=2, H=P2^2, D1=1, deg N=4 > Lk=1 (control!)
        (8, poly_mul(0b1011, poly_mul(0b111, 0b111)), 1),                 # d=7, k=1, H=P2^2 (h=4), D1=P3, Lk=3
        (8, poly_mul(0b10, poly_mul(0b111, 0b111)), 1),                   # d=5, k=3, F1=T*P2^2, D1=T, Lk=1
        (9, poly_mul(0b111, poly_mul(0b10, 0b10)), 1),                    # d=4? wait d = deg F1: let's make F1 have larger deg!
    ]
    # Systematically generate non-vacuous valid fibres (using h0 = P_h whenever deg(P_h)=1
    # so F_0 and F_0 + h_0 don't annihilate every residue mod P_h in F_2[T])
    configs = []
    for m in (6, 7, 8, 9):
        mB = m // 2
        trial = 0
        while len([c for c in configs if c[0] == m]) < 5 and trial < 500:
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
            # Ensure no deg-1 prime P nmid h0 annihilates the entire fibre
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
    H_ctrl1 = poly_mul(0b111, 0b111)  # (T^2+T+1)^2 (deg 4)
    configs.append((5, H_ctrl1, 1, H_ctrl1, 1, 1, [], []))                                     # d=4, Lk=1, deg N=4 > 1
    configs.append((6, H_ctrl1, 1, H_ctrl1, 1, 1, [], []))                                     # d=4, Lk=1, deg N=4 > 1
    P_4_irr = 0b10011  # T^4+T+1 (irred)
    assert is_irreducible(P_4_irr)
    configs.append((7, poly_mul(0b100, P_4_irr), 0b10, 0b100, P_4_irr, P_4_irr, [P_4_irr], []))  # d=6, Lk=2, deg N=6 > 2

    # Explicit multi-prime valid fibre at m = 10 with H = T^2 (h=2), D1 = T^2+T+1 (deg 2), Lk = 4 >= deg(D1*H)=4
    H_ex = 0b100  # T^2
    P_ex = 0b111  # T^2+T+1
    Q_ex = 0b100101  # T^5+T^2+1 (irred)
    assert is_irreducible(Q_ex)
    configs.append((10, poly_mul(H_ex, poly_mul(P_ex, Q_ex)), 0b10, H_ex, poly_mul(P_ex, Q_ex), P_ex, [P_ex, Q_ex], []))

    valid_tested = 0
    nonzero_valid = 0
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

        # Precompute chi_{P^e} table ONCE per (P, e)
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

        # 2A: Brute force S(F1; m) over all F0 in M_m(F_2) vs product of chi_{P^e}(A mod P^e, B mod P^e)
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
            assert lhs == rhs, f"CRT localization mismatch m={m}, F1={bin(F1)}, F0={bin(F0)}: {lhs} vs {rhs}"
            S_brute += lhs

        # Full Fourier verification on R^2 when d <= 6 (R_sz <= 64, instant!)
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
                # Fast 2D Walsh wrt <a, b>_P = residue_lambda(a * b, Pe): find dual basis!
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

                def fwht_std(arr: list[int]) -> list[int]:
                    a = arr[:]
                    h_step = 1
                    n = len(a)
                    while h_step < n:
                        for i0 in range(0, n, h_step << 1):
                            for j0 in range(i0, i0 + h_step):
                                u0, v0 = a[j0], a[j0 + h_step]
                                a[j0] = u0 + v0
                                a[j0 + h_step] = u0 - v0
                        h_step <<= 1
                    return a

                tbl = chi_tables[P]
                tmp = [0] * (RPe_sz * RPe_sz)
                for a1 in range(RPe_sz):
                    frow = fwht_std(tbl[a1 * RPe_sz : (a1 + 1) * RPe_sz])
                    for mb in range(RPe_sz):
                        tmp[a1 * RPe_sz + dmap[mb]] = frow[mb]
                loc = [0] * (RPe_sz * RPe_sz)
                for z2 in range(RPe_sz):
                    fcol = fwht_std([tmp[a1 * RPe_sz + z2] for a1 in range(RPe_sz)])
                    for ma in range(RPe_sz):
                        loc[dmap[ma] * RPe_sz + z2] = fcol[ma]

                local_hats[P] = loc
                sum_sq = sum(v * v for v in loc)
                active_a = sum(1 for v in tbl if v != 0)
                assert sum_sq == (RPe_sz * RPe_sz) * active_a
                sum_abs = sum(abs(v) for v in loc)
                assert sum_abs <= (RPe_sz ** 3)  # Lemma 22(c): <= q_P^{3e}

            # Check Step 3 Fourier inversion & Step 4 fhat(zeta) = prod chihat^{(P)}(w_P zeta_P) on U^\perp
            sum_fhat_abs = 0
            signed_inv = 0
            for z1 in range(u1_lim):
                for z2 in range(u2_lim):
                    # Direct global fhat(zeta)
                    # Note fhat(zeta) = sum_{x} f(x) (-1)^{lambda(x1 z1) + lambda(x2 z2)}
                    # Verify against CRT product!
                    crt_prod = 1
                    for P, e in fac_F1:
                        Pe = Pe_map[P]
                        RPe_sz = 1 << (e * deg(P))
                        zp1 = poly_divmod(poly_mul(w_Ps[P], z1), Pe)[1]
                        zp2 = poly_divmod(poly_mul(w_Ps[P], z2), Pe)[1]
                        crt_prod *= local_hats[P][zp1 * RPe_sz + zp2]
                    # Check direct sum on first 32 frequencies (all if |U^\perp| <= 64)
                    if (u1_lim * u2_lim <= 64) or ((z1 * u2_lim + z2) % max(1, (u1_lim * u2_lim) // 16) == 0):
                        direct_fhat = 0
                        for x1 in range(R_sz):
                            lx1 = residue_lambda(poly_mul(x1, z1), F1)
                            for x2 in range(R_sz):
                                lx2 = residue_lambda(poly_mul(x2, z2), F1)
                                direct_fhat += f_table[x1 * R_sz + x2] * (1 if (lx1 ^ lx2) == 0 else -1)
                        assert direct_fhat == crt_prod, f"Step 4 CRT fhat mismatch m={m}"
                    sign_x0 = 1 if (residue_lambda(poly_mul(x0_A, z1), F1) ^ residue_lambda(poly_mul(x0_B, z2), F1)) == 0 else -1
                    signed_inv += crt_prod * sign_x0
                    sum_fhat_abs += abs(crt_prod)

            assert signed_inv * (1 << m) == S_brute * (R_sz * R_sz)

            # Check chain |S| <= B1 <= B2 <= B_new <= B_old when deg(D1 * H) <= Lk
            N_mod = poly_mul(D1, H)
            h_deg = deg(H)
            B1 = sum_fhat_abs / R_sz  # q^{m-2d} sum |fhat| since |R|=q^d, |U|=q^m -> q^{m-2d} = 2^{m-2d}, wait: S = 2^{m-2d} sum e(x0,z) fhat -> |S| <= 2^{m-2d} sum |fhat|!
            B1 = sum_fhat_abs * (2 ** (m - 2 * d))
            # Check Prop 23 (5) = B2 & (6) = B_new:
            deg_N = deg(N_mod)
            if deg_N <= Lk:
                # Verify Step 5-6 uniform surjectivity on N = D1 * H
                sum_N_prod = 1
                D1_primes = [p for p, _ in factor_f2(D1)]
                H_primes = [p for p, e in fac_F1 if e >= 2]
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
                B2 = (2 ** (-2 * deg_N)) * sum_N_prod * sup_rest
                # Bound (6) B_new:
                prod_egp = 1.0
                for p in D1_primes:
                    qp = 1 << deg(p)
                    prod_egp *= sum(abs(v) for v in local_hats[p]) / (qp ** 3)
                G0_deg = sum(deg(p) for p in G0_primes)
                B_new = (2 ** d) * (2 ** G0_deg) * (4 ** D2_cnt) * prod_egp
                B_old = (2 ** h_deg) * B_new
                assert abs(S_brute) <= B1 + 1e-9 <= B2 + 1e-9 <= B_new + 1e-9 <= B_old + 1e-9, (
                    f"Chain violated: |S|={abs(S_brute)}, B1={B1}, B2={B2}, Bnew={B_new}, Bold={B_old}"
                )
                # Explicit check of uniform surjectivity sum_{zeta in U^\perp} prod_{P|N} |chihat(w_P zeta_P)| == |U^\perp| * q^{-2 deg N} * sum_N_prod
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
            else:
                # Out-of-range control: check if uniform-surjectivity integer identity fails!
                lhs_surj = 0
                H_primes = [p for p, e in fac_F1 if e >= 2]
                D1_primes = [p for p, _ in factor_f2(D1)]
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
            # Verify (6) B_new bound directly on higher degree d = 8, 9 (with deg(D1 H) <= Lk)
            if deg(D1) + deg(H) <= Lk:
                D1_primes = [p for p, _ in factor_f2(D1)]
                D2_cnt = sum(1 for p in good_primes if p not in D1_primes)
                G0_deg = sum(deg(p) for p in G0_primes)
                # Use exact local mean Formula (Prop 5.2) upper bound 5/9 - 1/(9 q_P)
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

    assert valid_tested >= 10, f"Too few valid fibres tested: {valid_tested}"
    assert nonzero_valid >= 6, f"Too few non-zero valid fibres tested: {nonzero_valid}"
    assert control_tested >= 2, f"Out-of-range control deg N > L_k triggered too few times: {control_tested}"
    print(
        f"      PASS Part II: {checks} F_2[T] CRT + Parseval checks "
        f"({valid_tested} valid chains [{nonzero_valid} non-zero], {control_tested} out-of-range controls detected), 0 mismatches."
    )
    return checks


def main() -> int:
    t0 = time.perf_counter()
    print("=" * 76)
    print("EXACT LOCAL WALSH MEANS (5/9), HYPERCUBE c_d & FULL-MODULUS PARSEVAL")
    print("=" * 76)
    n1 = check_part_i_exact_walsh()
    n2 = check_part_ii_full_modulus_parseval()
    dt = time.perf_counter() - t0
    print("-" * 76)
    print(f"ALL CHECKS PASSED ({n1 + n2} checks, 0 mismatches) in {dt:.2f}s | EXIT=0")
    print("=" * 76)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
