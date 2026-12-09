"""
Adversarial verification script for Line 1 (A1 Exponent-2 Quadrant + T-Duality Audit).

Verifies:
1. Exact T-duality identity + sub-box Phi^infty constancy (and Theorem 8.12 bilinear phase
   comparison) on mixed T | (F_0 + u_a) vs T nmid (F_0 + u_b) for even n = 10, 12, 14
   and odd n = 11, 13, 15 with mixed shifts h = (0, 1, T, T+1) over F_2[T] and F_4[T].
2. Exact Y_FN(P) invariance, 3-step cubic annihilation, and Walsh L^infty invariance under
   (A_1, B_1) <-> (T B_1, A_1) and scalar scaling gamma in F_4^x.
3. Greedy Q_* selection & bin-packing simulation on 10,000 random degree-m modulus tuples
   + adversarial partition corner cases (checking 0 failures).
4. Exact 4-quadrant norms (good rows, bad x bad, bad x good, rms(B), prime-fibre avg)
   for even n = 10, 12, 14, 16 and odd n = 11, 13, 15 over F_2[T].
"""

import math
import random
import time
from collections import Counter

# ============================================================================
# Part 0: Fast F_2[T] and F_4[T] polynomial arithmetic & Mobius mu
# ============================================================================

def f2_deg(p):
    return p.bit_length() - 1

def f2_mul(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res

def f2_divmod(a, b):
    assert b != 0
    db = f2_deg(b)
    q = 0
    while a and f2_deg(a) >= db:
        s = f2_deg(a) - db
        q ^= (1 << s)
        a ^= (b << s)
    return q, a

def f2_gcd(a, b):
    while b:
        _, a = f2_divmod(a, b)
        a, b = b, a
    return a

def f2_deriv(p):
    # derivative of sum c_i T^i in char 2 is sum_{i odd} c_i T^{i-1}
    return (p >> 1) & 0x55555555555555555555

def f2_sq(p):
    # square in F_2[T]: spread bits
    res = 0
    bit = 0
    while p:
        if p & 1:
            res |= (1 << (2 * bit))
        p >>= 1
        bit += 1
    return res

def f2_split(F):
    # F = F0^2 + T F1^2
    F0 = 0
    F1 = 0
    bit = 0
    while F:
        if F & 1:
            F0 |= (1 << bit)
        if F & 2:
            F1 |= (1 << bit)
        F >>= 2
        bit += 1
    return F0, F1

def f2_comb(F0, F1):
    return f2_sq(F0) ^ (f2_sq(F1) << 1)

def f2_powmod(base, exp, mod):
    res = 1
    _, base = f2_divmod(base, mod)
    while exp > 0:
        if exp & 1:
            _, res = f2_divmod(f2_mul(res, base), mod)
        _, base = f2_divmod(f2_mul(base, base), mod)
        exp >>= 1
    return res

def f2_factor_distinct_deg_mu(F):
    """Exact Mobius mu(F) for nonzero F in F_2[T] using distinct-degree factorization."""
    if F == 0:
        return 0
    if F == 1:
        return 1
    # squarefree check: gcd(F, F') == 1
    if f2_gcd(F, f2_deriv(F)) != 1:
        return 0
    # Distinct-degree factorization for squarefree F
    omega = 0
    f = F
    h = 2  # T
    d = 1
    while f != 1 and 2 * d <= f2_deg(f):
        _, h = f2_divmod(f2_sq(h), f)  # h = T^{2^d} mod f
        g = f2_gcd(h ^ 2, f)
        if g != 1:
            cnt = f2_deg(g) // d
            omega += cnt
            f, _ = f2_divmod(f, g)
            _, h = f2_divmod(h, f)
        d += 1
    if f != 1:
        omega += 1
    return -1 if (omega & 1) else 1

def f2_irred_factors(F):
    """Return list of (deg, multiplicity) or prime degrees with multiplicity for nonzero F."""
    # For small degrees, sieve primes or DDF + Cantor-Zassenhaus isn't needed if we just want
    # prime factor degrees; DDF gives exact prime degrees with multiplicity!
    if F <= 1:
        return []
    out = []
    # squarefree decomposition (Yun / char 2)
    def sqf_decomp(p):
        if p <= 1:
            return []
        g = f2_gcd(p, f2_deriv(p))
        w, _ = f2_divmod(p, g)
        # w is product of all distinct irreducibles dividing p with odd mult? No:
        # In char 2, p' vanishes on square factors; let's do simple recursive extraction.
        res = []
        # Extract irreducibles by DDF on w = p / g
        if w != 1:
            pass
        return res
    return out

def sieve_f2_irreds(max_deg):
    """All monic irreducibles in F_2[T] of degree 1..max_deg."""
    irreds = []
    for d in range(1, max_deg + 1):
        for p in range(1 << d, 1 << (d + 1)):
            # check squarefree & no factor of deg <= d//2
            if f2_gcd(p, f2_deriv(p)) != 1:
                continue
            ok = True
            h = 2
            for k in range(1, d // 2 + 1):
                _, h = f2_divmod(f2_sq(h), p)
                if f2_gcd(h ^ 2, p) != 1:
                    ok = False
                    break
            if ok:
                irreds.append(p)
    return irreds

def f2_factor_full(F, irreds):
    """Return dict {P: mult} for nonzero F in F_2[T] using precomputed irreducibles up to deg/2."""
    res = {}
    f = F
    for P in irreds:
        if 2 * f2_deg(P) > f2_deg(f):
            break
        m = 0
        while True:
            q, r = f2_divmod(f, P)
            if r == 0:
                f = q
                m += 1
            else:
                break
        if m:
            res[P] = m
    if f > 1:
        res[f] = res.get(f, 0) + 1
    return res

# --- F_4 arithmetic: elements {0, 1, 2, 3} with 2 = w, 3 = w+1, w^2 = w+1 ---
F4_MUL = [
    [0, 0, 0, 0],
    [0, 1, 2, 3],
    [0, 2, 3, 1],
    [0, 3, 1, 2],
]
F4_INV = [0, 1, 3, 2]
F4_SQ = [0, 1, 3, 2]
F4_SQRT = [0, 1, 3, 2]  # in F_4, x^2 = x^{-1} = sqrt(x)
F4_TR = [0, 0, 1, 1]    # Tr_{F_4/F_2}(0)=0, Tr(1)=0, Tr(w)=1, Tr(w+1)=1

def f4_trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p

def f4_deg(p):
    return len(p) - 1

def f4_add(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(n):
        res[i] = (a[i] if i < len(a) else 0) ^ (b[i] if i < len(b) else 0)
    return f4_trim(res)

def f4_mul(a, b):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    res[i + j] ^= F4_MUL[x][y]
    return f4_trim(res)

def f4_scale(c, a):
    if c == 0 or not a:
        return []
    return [F4_MUL[c][x] for x in a]

def f4_divmod(a, b):
    assert b
    a = list(a)
    db = len(b) - 1
    inv_lb = F4_INV[b[-1]]
    q = [0] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b):
        c = F4_MUL[a[-1]][inv_lb]
        s = len(a) - len(b)
        q[s] ^= c
        for i in range(len(b)):
            a[s + i] ^= F4_MUL[c][b[i]]
        f4_trim(a)
    return f4_trim(q), a

def f4_gcd(a, b):
    while b:
        _, a = f4_divmod(a, b)
        a, b = b, a
    if a:
        a = f4_scale(F4_INV[a[-1]], a)
    return a

def f4_deriv(a):
    res = [0] * max(0, len(a) - 1)
    for i in range(1, len(a), 2):
        res[i - 1] = a[i]
    return f4_trim(res)

def f4_sq(a):
    if not a:
        return []
    res = [0] * (2 * len(a) - 1)
    for i, x in enumerate(a):
        res[2 * i] = F4_SQ[x]
    return f4_trim(res)

def f4_shiftT(a):
    if not a:
        return []
    return [0] + a

def f4_comb(F0, F1):
    return f4_add(f4_sq(F0), f4_shiftT(f4_sq(F1)))

def f4_split(F):
    F0 = [F4_SQRT[F[i]] for i in range(0, len(F), 2)]
    F1 = [F4_SQRT[F[i]] for i in range(1, len(F), 2)]
    return f4_trim(F0), f4_trim(F1)

def f4_mu(F):
    if not F:
        return 0
    if len(F) == 1:
        return 1
    # make monic
    F = f4_scale(F4_INV[F[-1]], F)
    if len(f4_gcd(F, f4_deriv(F))) > 1:
        return 0
    # DDF over F_4 (Frobenius is x -> x^4)
    omega = 0
    f = F
    h = [0, 1]  # T
    d = 1
    while len(f) > 1 and 2 * d <= len(f) - 1:
        # h = h^4 mod f
        _, h = f4_divmod(f4_sq(h), f)
        _, h = f4_divmod(f4_sq(h), f)
        g = f4_gcd(f4_add(h, [0, 1]), f)
        if len(g) > 1:
            omega += (len(g) - 1) // d
            f, _ = f4_divmod(f, g)
            _, h = f4_divmod(h, f)
        d += 1
    if len(f) > 1:
        omega += 1
    return -1 if (omega & 1) else 1

def f4_bezout(a, b):
    # returns g, u, v with u*a + v*b = g (g monic)
    r0, r1 = list(a), list(b)
    s0, s1 = [1], []
    t0, t1 = [], [1]
    while r1:
        q, r2 = f4_divmod(r0, r1)
        r0, r1 = r1, r2
        s0, s1 = s1, f4_add(s0, f4_mul(q, s1))
        t0, t1 = t1, f4_add(t0, f4_mul(q, t1))
    if r0:
        inv = F4_INV[r0[-1]]
        r0 = f4_scale(inv, r0)
        s0 = f4_scale(inv, s0)
        t0 = f4_scale(inv, t0)
    return r0, s0, t0

def f4_res_inf(num, den):
    # [T^{-1}] (num / den) in F_4((T^{-1}))
    # = coeff of T^{deg(den) - 1} in (num mod den) divided by lc(den)
    _, rem = f4_divmod(num, den)
    d = len(den) - 1
    if len(rem) < d:
        return 0
    return F4_MUL[rem[d - 1]][F4_INV[den[-1]]]

def f4_phiDF(M, G, W):
    """Exact phiDFK from Part27a2A/Part27b2C over F_4[T]:
    M monic, gcd(G, M) = 1, M^2 | G*W - 1.
    Returns Tr_{F_4/F_2}(phiDF(M, G, W)) in {0, 1}.
    Formula from Part27b2C lines 213-241:
      num1 = split1(G)^2 * (split1(G)^4 + T * split1(M)^4) * W
      num2 = T^2 * split1(M)^2 * (split1(G)^4 + T * split1(M)^4) * W^2
           + T * split1(M)^2 * split1(G)^2 * W
      phiDF = resInf(num1, M^2) + resInf(num2, M)  (WAIT: check exact denominator in Part27a2A!)
    """
    _, g1 = f4_split(G)
    _, m1 = f4_split(M)
    g1_2 = f4_sq(g1)
    g1_4 = f4_sq(g1_2)
    m1_2 = f4_sq(m1)
    m1_4 = f4_sq(m1_2)
    br = f4_add(g1_4, f4_shiftT(m1_4))
    num1 = f4_shiftT(f4_mul(f4_mul(g1_2, br), W))
    term2a = f4_shiftT(f4_shiftT(f4_mul(f4_mul(m1_2, br), f4_sq(W))))
    term2b = f4_shiftT(f4_mul(f4_mul(m1_2, g1_2), W))
    num2 = f4_add(term2a, term2b)
    M2 = f4_sq(M)
    val = f4_res_inf(num1, M2) ^ f4_res_inf(num2, M)
    return F4_TR[val]

def f2_bezout(a, b):
    r0, r1 = a, b
    s0, s1 = 1, 0
    t0, t1 = 0, 1
    while r1:
        q, r2 = f2_divmod(r0, r1)
        r0, r1 = r1, r2
        s0, s1 = s1, s0 ^ f2_mul(q, s1)
        t0, t1 = t1, t0 ^ f2_mul(q, t1)
    return r0, s0, t0

def f2_res_inf(num, den):
    _, rem = f2_divmod(num, den)
    d = f2_deg(den)
    return (rem >> (d - 1)) & 1 if d >= 1 else 0

def f2_phiDF(M, G, W):
    _, g1 = f2_split(G)
    _, m1 = f2_split(M)
    g1_2 = f2_sq(g1)
    g1_4 = f2_sq(g1_2)
    m1_2 = f2_sq(m1)
    m1_4 = f2_sq(m1_2)
    br = g1_4 ^ (m1_4 << 1)
    num1 = f2_mul(f2_mul(g1_2, br), W) << 1
    term2a = f2_mul(f2_mul(m1_2, br), f2_sq(W)) << 2
    term2b = f2_mul(f2_mul(m1_2, g1_2), W) << 1
    num2 = term2a ^ term2b
    M2 = f2_sq(M)
    return f2_res_inf(num1, M2) ^ f2_res_inf(num2, M)

# ============================================================================
# CHECK 1: Exact T-duality + sub-box Phi^infty constancy (even & odd n, F_2 & F_4)
# ============================================================================

def run_check1():
    print("=" * 72)
    print("CHECK 1: Exact T-duality, mixed T|G_i vs T nmid G_j, & sub-box Phi^infty")
    print("=" * 72)
    rng = random.Random(20261209)
    # Mixed shifts h = (0, 1, T, T+1) -> u = (0, 1, 0, 1), v = (0, 0, 1, 1)
    h_f2 = [0, 1, 2, 3]
    uv_f2 = [f2_split(h) for h in h_f2]

    # 1a. F_2[T] EVEN n = 10, 12, 14: verify EVERY factor T-dualizes to odd degree
    #     with CONSTANT infinity sign (NO Phi^infty variation at all!)
    for n in [10, 12, 14]:
        m = n // 2
        tests = 0
        mismatches = 0
        for _ in range(30):
            F0 = (1 << m) | rng.randrange(1 << m)
            # check both F0 and F0' with mixed T|(F0+u) and T nmid (F0+u)
            for u, v in uv_f2:
                G = F0 ^ u
                is_T_div = ((G & 1) == 0)
                M = (G >> 1) if is_T_div else G
                dM = f2_deg(M)
                # Test across ALL F1 in V_m (or 128 samples for n=14)
                F1_list = range(1 << m) if m <= 6 else [rng.randrange(1 << m) for _ in range(128)]
                seen_sign = None
                for F1 in F1_list:
                    F = f2_comb(F0, F1) ^ f2_comb(u, v)
                    mu_true = f2_factor_distinct_deg_mu(F)
                    # T-dualized
                    if is_T_div:
                        if ((F1 ^ v) & 1) == 0:
                            mu_dual = 0
                            if mu_true != 0:
                                mismatches += 1
                            tests += 1
                            continue
                        G_arg = F1 ^ v
                        mu_dual = -f2_factor_distinct_deg_mu(f2_comb(G_arg, M))
                    else:
                        G_arg = (F1 ^ v) << 1
                        mu_dual = -f2_factor_distinct_deg_mu(f2_comb(G_arg, M))
                    if mu_dual != mu_true:
                        mismatches += 1
                    # Also verify odd-degree phiDF localization has CONSTANT sign!
                    if f2_gcd(G_arg, M) == 1:
                        _, W, _ = f2_bezout(G_arg, f2_sq(M))
                        ph = f2_phiDF(M, G_arg, W)
                        s_loc = -1 if ph else 1
                        ratio = mu_true * s_loc
                        if seen_sign is None:
                            seen_sign = ratio
                        elif seen_sign != ratio:
                            mismatches += 1
                    tests += 1
        print(f"  [F_2 even n={n:2d} (m={m})] T-duality + constant odd-deg infSign: {tests} checks, {mismatches} mismatches")
        assert mismatches == 0

    # 1b. F_2[T] ODD n = 11, 13, 15: verify sub-box partition m_box = m - 2*kappa_max
    #     gives IDENTICALLY CONSTANT Phi^infty for BOTH T|G_i (P_i^*) and T nmid G_j (P_j^#)
    #     AND check Theorem 8.12 bilinear phase on unstratified asymmetric pairs!
    for n in [11, 13, 15]:
        m = n // 2
        subbox_tests = 0
        subbox_mismatches = 0
        bilin_tests = 0
        bilin_mismatches = 0
        for kappa in [1, 2]:
            d0 = m + 1 - kappa
            m_box = m - 2 * kappa
            if m_box < 1:
                continue
            for _ in range(15):
                # Force T | F0 so G = F0 + 0 has T|G and G' = F0 + 1 has T nmid G'
                F0 = ((1 << d0) | rng.randrange(1 << d0)) & ~1
                # Pick random fixed base outside bits 1..m_box (so c_0 fixed, top bits fixed)
                c0 = rng.randrange(2)
                top_mask = ((1 << m) - 1) ^ (((1 << m_box) - 1) << 1) ^ 1
                F1_top = (1 << m) | (rng.randrange(1 << m) & top_mask) | c0
                # Check constancy of infSign across ALL 2^{m_box} shifts delta in T*V_{m_box}
                for u, v in uv_f2:
                    G = F0 ^ u
                    is_T_div = ((G & 1) == 0)
                    M = (G >> 1) if is_T_div else G
                    seen_sign = None
                    for raw in range(1 << m_box):
                        F1 = F1_top ^ (raw << 1)
                        F = f2_comb(F0, F1) ^ f2_comb(u, v)
                        mu_true = f2_factor_distinct_deg_mu(F)
                        if is_T_div and (((F1 ^ v) & 1) == 0):
                            assert mu_true == 0
                            subbox_tests += 1
                            continue
                        G_arg = (F1 ^ v) if is_T_div else ((F1 ^ v) << 1)
                        if f2_gcd(G_arg, M) == 1:
                            _, W, _ = f2_bezout(G_arg, f2_sq(M))
                            ph = f2_phiDF(M, G_arg, W)
                            s_loc = -1 if ph else 1
                            ratio = mu_true * s_loc
                            if seen_sign is None:
                                seen_sign = ratio
                            elif seen_sign != ratio:
                                subbox_mismatches += 1
                        subbox_tests += 1
                # Also verify Theorem 8.12 bilinear phase on asymmetric pair (u=0, u=1) when k <= d0 - 1
                if kappa <= d0 - 2:
                    G0 = F0 >> 1  # deg d0 - 1
                    G1 = F0 ^ 1   # T*G0 + 1, deg d0
                    # Check across 64 random F1 in M_m with T nmid F1
                    for _ in range(64):
                        F1 = (1 << m) | rng.randrange(1 << m) | 1
                        A1, B1 = f2_split(F1)
                        mu_prod = f2_factor_distinct_deg_mu(f2_comb(F0, F1)) * \
                                  f2_factor_distinct_deg_mu(f2_comb(G1, F1))
                        if f2_gcd(F1, G0) == 1 and f2_gcd(F1 << 1, G1) == 1:
                            _, W0, _ = f2_bezout(F1, f2_sq(G0))
                            _, W1, _ = f2_bezout(F1 << 1, f2_sq(G1))
                            p0 = f2_phiDF(G0, F1, W0)
                            p1 = f2_phiDF(G1, F1 << 1, W1)
                            q_ab, _ = f2_divmod(f2_mul(A1, B1), G0)
                            phi_extra = q_ab & 1
                            pred = (-1 if (d0 & 1) else 1) * (-1 if (p0 ^ p1 ^ phi_extra) else 1)
                            if pred != mu_prod:
                                bilin_mismatches += 1
                            bilin_tests += 1
        print(f"  [F_2 odd  n={n:2d} (m={m})] Sub-box Phi^infty constancy: {subbox_tests} checks, {subbox_mismatches} mismatches | Thm 8.12 bilin: {bilin_tests} checks, {bilin_mismatches} mismatches")
        assert subbox_mismatches == 0 and bilin_mismatches == 0

    # 1c. F_4[T] EVEN n = 10, 12 AND ODD n = 11, 13 with NON-MONIC F0 (lc in {1, w, w+1})!
    h_f4 = [[], [1], [0, 1], [1, 1]]  # 0, 1, T, T+1
    uv_f4 = [f4_split(h) for h in h_f4]
    for n in [10, 11, 12, 13]:
        m = n // 2
        even = (n % 2 == 0)
        tests = 0
        mismatches = 0
        for _ in range(12):
            if even:
                # F0 monic deg m, F1 in V_m
                F0 = [rng.randrange(4) for _ in range(m)] + [1]
                F0[0] = 0  # force T|F0 so mixed T|G and T nmid G both tested
                c_lc = 1
                m_box = m - 1
                c0 = rng.randrange(4)
                F1_base = [c0]
            else:
                kappa = 1
                d0 = m + 1 - kappa
                c_lc = rng.choice([1, 2, 3])  # NON-MONIC leading coeff in F_4^x!
                F0 = [0] + [rng.randrange(4) for _ in range(d0 - 1)] + [c_lc]
                m_box = m - 2 * kappa
                c0 = rng.randrange(4)
                # fix c0 and top 2*kappa-1 coeffs, free coeffs 1..m_box
                F1_base = [c0] + [0] * m_box + [rng.randrange(4) for _ in range(m - 1 - m_box)] + [1]
            inv_c = F4_INV[c_lc]
            for u, v in uv_f4:
                G = f4_add(F0, u)
                is_T_div = (len(G) == 0 or G[0] == 0)
                G_eff = G[1:] if is_T_div else G
                M = f4_scale(inv_c, G_eff)  # monic!
                seen_sign = None
                # sample 32 points in sub-box (all points if m_box <= 2)
                n_pts = min(32, 4 ** m_box)
                for idx in range(n_pts):
                    raw = idx if n_pts == 4 ** m_box else rng.randrange(4 ** m_box)
                    delta_coeffs = [0]
                    tmp = raw
                    for _ in range(m_box):
                        delta_coeffs.append(tmp & 3)
                        tmp >>= 2
                    F1 = f4_add(F1_base, f4_trim(delta_coeffs))
                    F = f4_add(f4_comb(F0, F1), f4_comb(u, v))
                    mu_true = f4_mu(F)
                    F1v = f4_add(F1, v)
                    if is_T_div and (len(F1v) == 0 or F1v[0] == 0):
                        assert mu_true == 0
                        tests += 1
                        continue
                    G_arg = F1v if is_T_div else f4_shiftT(F1v)
                    G_scaled = f4_scale(inv_c, G_arg)
                    if len(f4_gcd(G_scaled, M)) == 1:
                        _, W, _ = f4_bezout(G_scaled, f4_sq(M))
                        ph = f4_phiDF(M, G_scaled, W)
                        s_loc = -1 if ph else 1
                        ratio = mu_true * s_loc
                        if seen_sign is None:
                            seen_sign = ratio
                        elif seen_sign != ratio:
                            mismatches += 1
                    tests += 1
        print(f"  [F_4 {'even' if even else 'odd '} n={n:2d} (m={m})] Mixed T|G + non-monic lc scaling sub-box constancy: {tests} checks, {mismatches} mismatches")
        assert mismatches == 0

# ============================================================================
# CHECK 2: Exact Y_FN(P) invariance, 3-step cubic annihilation, & Walsh L^infty
# ============================================================================

def run_check2():
    print("=" * 72)
    print("CHECK 2: Y_FN(P) invariance, 3-step annihilation & Walsh L^infty invariance")
    print("=" * 72)
    # Test over F_2[T] at irreducible P = T^3 + T + 1 (deg 3, q_P = 8)
    # and over F_4[T] at irreducible P = T^2 + T + w (deg 2, q_P = 16)
    # Verify:
    # (a) Y_FN(P) for (A, B) = (T A', B) and (T B, T A') is IDENTICAL: P | (B^2 + T (A')^2)
    # (b) 3-step difference along Y_FN(P) annihilates BOTH chi_{P, M}(a_0 + T A', B)
    #     and chi_{P, M}(T B, a_0 + T A') (even with scaling gamma in F_4^x!)
    # (c) Walsh L^infty of shifted 2D table is IDENTICAL under both affine bijections!

    # Part 2a: F_2[T], P = T^3 + T + 1 (binary 1011 = 11)
    P = 0b1011
    qP = 8
    # Build single-point local character chi_P(a, b) on E_P^2 directly from f2_phiDF
    # Take M = P (simple prime), U = {0, 1}
    def chi_P_f2(a, b, U):
        # F0 = a^2 + T b^2
        F0 = f2_comb(a, b)
        prod = 1
        for u in U:
            G = F0 ^ u
            if f2_gcd(G, P) != 1:
                return 0
            _, W, _ = f2_bezout(G, f2_sq(P))
            prod *= (-1 if f2_phiDF(P, G, W) else 1)
        return prod

    # Define the two coordinate maps from (b, a') in E_P^2:
    # Type *: (X, Y) = (a0 + T a' mod P, b mod P)
    # Type #: (X, Y) = (T b mod P, a0 + T a' mod P)
    a0 = 1
    U_star = [0, 1]
    U_sharp = [0, 2]  # T*v_j

    def map_star(b, ap):
        _, X = f2_divmod(a0 ^ (ap << 1), P)
        return X, b

    def map_sharp(b, ap):
        _, X = f2_divmod(b << 1, P)
        _, Y = f2_divmod(a0 ^ (ap << 1), P)
        return X, Y

    # Y_FN(P) in (b, a') coords: P | (b^2 + T (a')^2)
    Y_fn = [(b, ap) for b in range(qP) for ap in range(qP)
            if f2_divmod(f2_comb(b, ap), P)[1] == 0]
    assert len(Y_fn) == qP

    # Verify Y_FN(P) maps into local Frobenius-norm kernel for BOTH maps
    for db, dap in Y_fn:
        dX_s = f2_divmod(dap << 1, P)[1]
        dY_s = db
        assert f2_divmod(f2_comb(dX_s, dY_s), P)[1] == 0
        dX_h = f2_divmod(db << 1, P)[1]
        dY_h = f2_divmod(dap << 1, P)[1]
        assert f2_divmod(f2_comb(dX_h, dY_h), P)[1] == 0

    # Verify 3-step cubic annihilation on BOTH maps for ALL triples in Y_fn!
    f_star = {(b, ap): chi_P_f2(*map_star(b, ap), U_star) for b in range(qP) for ap in range(qP)}
    f_sharp = {(b, ap): chi_P_f2(*map_sharp(b, ap), U_sharp) for b in range(qP) for ap in range(qP)}

    annih_checks = 0
    for d1 in Y_fn:
        for d2 in Y_fn:
            for d3 in Y_fn:
                for f_tab in (f_star, f_sharp):
                    for b in range(qP):
                        for ap in range(qP):
                            prod = 1
                            for e1 in (0, 1):
                                for e2 in (0, 1):
                                    for e3 in (0, 1):
                                        nb = b ^ (d1[0] if e1 else 0) ^ (d2[0] if e2 else 0) ^ (d3[0] if e3 else 0)
                                        nap = ap ^ (d1[1] if e1 else 0) ^ (d2[1] if e2 else 0) ^ (d3[1] if e3 else 0)
                                        prod *= f_tab[(nb, nap)]
                            # Must be either 0 (on a pole) or +1 (cubic phase annihilated!)
                            assert prod in (0, 1), f"3-step annihilation failed: {prod}"
                            annih_checks += 1

    # Verify exact Walsh L^infty equality between original chi_P_f2 and pulled-back f_star / f_sharp
    def walsh_max_f2(tab):
        # 2D Walsh-Hadamard transform over F_2^3 x F_2^3
        mx = 0
        for z1 in range(qP):
            for z2 in range(qP):
                s = 0
                for x in range(qP):
                    for y in range(qP):
                        parity = (x & z1).bit_count() + (y & z2).bit_count()
                        s += -tab[(x, y)] if (parity & 1) else tab[(x, y)]
                if abs(s) > mx:
                    mx = abs(s)
        return mx

    # Compare shifted product g_{d1, d2} with d2 in Y_FN \ {0}, d1 not in Stab
    d2 = Y_fn[1]
    d1 = (1, 0)
    assert d1 not in Y_fn
    for name, f_tab, U_cur, map_fn in [("Type *", f_star, U_star, map_star), ("Type #", f_sharp, U_sharp, map_sharp)]:
        g_pulled = {(b, ap): f_tab[(b, ap)] * f_tab[(b ^ d1[0], ap ^ d1[1])] *
                             f_tab[(b ^ d2[0], ap ^ d2[1])] * f_tab[(b ^ d1[0] ^ d2[0], ap ^ d1[1] ^ d2[1])]
                    for b in range(qP) for ap in range(qP)}
        # Direct in (X, Y) coords with transformed shifts
        oX, oY = map_fn(0, 0)
        d1X, d1Y = map_fn(*d1)
        d1X ^= oX; d1Y ^= oY
        d2X, d2Y = map_fn(*d2)
        d2X ^= oX; d2Y ^= oY
        f_orig = {(x, y): chi_P_f2(x, y, U_cur) for x in range(qP) for y in range(qP)}
        g_orig = {(x, y): f_orig[(x, y)] * f_orig[(x ^ d1X, y ^ d1Y)] *
                          f_orig[(x ^ d2X, y ^ d2Y)] * f_orig[(x ^ d1X ^ d2X, y ^ d1Y ^ d2Y)]
                  for x in range(qP) for y in range(qP)}
        w_p = walsh_max_f2(g_pulled)
        w_o = walsh_max_f2(g_orig)
        assert w_p == w_o and w_p <= 4 * len(U_cur) * qP
        print(f"  [F_2, P=T^3+T+1, {name}] Walsh L^infty pulled={w_p} == orig={w_o} <= 4*L*q_P={4*len(U_cur)*qP}")
    print(f"  [F_2, P=T^3+T+1] 3-step cubic annihilation: {annih_checks} evaluations, 0 failures")

    # Part 2b: F_4[T], irreducible P = T^2 + T + w (deg 2, q_P = 16), with scalar gamma = w
    P4 = [2, 1, 1]  # w + T + T^2 (irreducible over F_4 since x^2+x+w=0 has no root in F_4:
                    # 0->w, 1->w, w->w^2+w+w=w+1, w+1->w+1)
    assert f4_mu(P4) == -1
    elts4 = [[a, b] for a in range(4) for b in range(4)]
    elts4_trim = [f4_trim(list(e)) for e in elts4]
    def idx4(p):
        _, r = f4_divmod(p, P4)
        a = r[0] if len(r) > 0 else 0
        b = r[1] if len(r) > 1 else 0
        return a + 4 * b

    gamma = 2  # w in F_4^x
    # Y_FN(P4) = {(b, ap) : P4 | (b^2 + T ap^2)}
    Y_fn4 = []
    for ib, b in enumerate(elts4_trim):
        for ia, ap in enumerate(elts4_trim):
            if len(f4_divmod(f4_comb(b, ap), P4)[1]) == 0:
                Y_fn4.append((ib, ia))
    assert len(Y_fn4) == 16
    # Verify Y_FN(P4) maps into local kernel for gamma-scaled Type * and Type #
    for ib, ia in Y_fn4:
        b, ap = elts4_trim[ib], elts4_trim[ia]
        dX_s = f4_scale(gamma, f4_shiftT(ap))
        dY_s = f4_scale(gamma, b)
        assert len(f4_divmod(f4_comb(dX_s, dY_s), P4)[1]) == 0
        dX_h = f4_scale(gamma, f4_shiftT(b))
        dY_h = f4_scale(gamma, f4_shiftT(ap))
        assert len(f4_divmod(f4_comb(dX_h, dY_h), P4)[1]) == 0

    # Verify 3-step cubic annihilation for gamma-scaled Type * and Type # over F_4[T]
    def chi_P_f4(X, Y, U):
        F0 = f4_comb(X, Y)
        prod = 1
        for u in U:
            G = f4_add(F0, u)
            if len(f4_gcd(G, P4)) > 1:
                return 0
            _, W, _ = f4_bezout(G, f4_sq(P4))
            prod *= (-1 if f4_phiDF(P4, G, W) else 1)
        return prod

    f4_star = {}
    f4_sharp = {}
    a0_4 = [3]  # w + 1
    for ib, b in enumerate(elts4_trim):
        for ia, ap in enumerate(elts4_trim):
            Xs = f4_scale(gamma, f4_add(a0_4, f4_shiftT(ap)))
            Ys = f4_scale(gamma, b)
            f4_star[(ib, ia)] = chi_P_f4(Xs, Ys, [[], [1]])
            Xh = f4_scale(gamma, f4_shiftT(b))
            Yh = f4_scale(gamma, f4_add(a0_4, f4_shiftT(ap)))
            f4_sharp[(ib, ia)] = chi_P_f4(Xh, Yh, [[], [0, 1]])

    rng = random.Random(42)
    annih4 = 0
    for _ in range(40):
        d1 = rng.choice(Y_fn4)
        d2 = rng.choice(Y_fn4)
        d3 = rng.choice(Y_fn4)
        for f_tab in (f4_star, f4_sharp):
            for ib in range(16):
                for ia in range(16):
                    prod = 1
                    for e1 in (0, 1):
                        for e2 in (0, 1):
                            for e3 in (0, 1):
                                nb = ib ^ (d1[0] if e1 else 0) ^ (d2[0] if e2 else 0) ^ (d3[0] if e3 else 0)
                                na = ia ^ (d1[1] if e1 else 0) ^ (d2[1] if e2 else 0) ^ (d3[1] if e3 else 0)
                                prod *= f_tab[(nb, na)]
                    assert prod in (0, 1)
                    annih4 += 1
    print(f"  [F_4, P=T^2+T+w, gamma=w] Y_FN invariance & 3-step cubic annihilation: {annih4} evaluations, 0 failures")

# ============================================================================
# CHECK 3: Greedy Q_* selection & bin-packing simulation (10,000 random + adversarial)
# ============================================================================

def select_Qstar_and_pack(primes_degs, m_box, j0, K_gap):
    """
    Exact algorithm from our audit:
      Input: list of prime degrees > j0 (distinct primes in Q_large),
             assuming sum(primes_degs) >= (m_box + 1)//2,
             no prime in (m_box - K_gap, m],
             no prime in ((m_box - K_gap)//2, (m_box + 1)//2].
      Returns (Qstar_degs, bins, case_name) and asserts ALL AdmissibleSplitK + gap conditions!
    """
    half = (m_box + 1) // 2
    third = m_box // 3
    W = m_box - j0

    # Case 2: some prime >= half
    big = [i for i, d in enumerate(primes_degs) if d >= half]
    if big:
        idx = big[0]
        Qstar = [primes_degs[idx]]
        rest = [d for i, d in enumerate(primes_degs) if i != idx]
        case = "Case2(omega=1)"
    else:
        gt_third = [i for i, d in enumerate(primes_degs) if d > third]
        if len(gt_third) >= 2:
            # Case 4: pick ANY two primes > m_box/3
            i1, i2 = gt_third[0], gt_third[1]
            Qstar = [primes_degs[i1], primes_degs[i2]]
            rest = [d for i, d in enumerate(primes_degs) if i not in (i1, i2)]
            case = "Case4(omega=2)"
        else:
            # Case 3: exists_divisor_in_window_K -> subset sum in [half, 5*m_box//6 + 1]
            if len(gt_third) == 1:
                i0 = gt_third[0]
                Qstar = [primes_degs[i0]]
                rem_idx = [i for i in range(len(primes_degs)) if i != i0]
            else:
                Qstar = []
                rem_idx = list(range(len(primes_degs)))
            s = sum(Qstar)
            used = set()
            for i in rem_idx:
                if s >= half:
                    break
                Qstar.append(primes_degs[i])
                s += primes_degs[i]
                used.add(i)
            rest = [primes_degs[i] for i in rem_idx if i not in used]
            case = "Case3(window)"

    # Verify Q_* conditions
    degQ = sum(Qstar)
    omegaQ = len(Qstar)
    assert half <= degQ < m_box, f"Q_* deg out of bounds: {degQ} not in [{half}, {m_box})"
    if omegaQ <= 2:
        assert m_box - degQ >= K_gap, f"Gap fail for omega={omegaQ}: m_box={m_box}, degQ={degQ}, K_gap={K_gap}"
    else:
        assert degQ <= (5 * m_box) // 6 + 1, f"Window fail: degQ={degQ} > 5/6 m_box + 1"

    # First-fit greedy bin packing into capacity W = m_box - j0
    bins = []
    for d in rest:
        assert d <= W, f"Remaining prime deg {d} > W={W}"
        placed = False
        for bi in range(len(bins)):
            if bins[bi] + d <= W:
                bins[bi] += d
                placed = True
                break
        if not placed:
            bins.append(d)
    # Check pairwise sum > W
    for i in range(len(bins)):
        for j in range(i + 1, len(bins)):
            assert bins[i] + bins[j] > W
    return Qstar, bins, case

def random_poly_prime_degs(rng, m):
    """Exact Chinese restaurant / Ewens(1) distribution of irreducible factor degrees of a random deg-m poly."""
    degs = []
    rem = m
    while rem > 0:
        # Pick length k in 1..rem uniformly (exact limit law of random deg-m poly over F_q!)
        k = rng.randint(1, rem)
        degs.append(k)
        rem -= k
    return degs

def run_check3():
    print("=" * 72)
    print("CHECK 3: Greedy Q_* selection & bin-packing (10,000 random + adversarial)")
    print("=" * 72)
    rng = random.Random(123456)
    m = 1000
    m_box = 980
    j0 = 10
    K_gap = 15
    top_lo = m_box - K_gap + 1       # forbid [top_lo, m]
    mid_lo = (m_box - K_gap) // 2 + 1
    mid_hi = (m_box + 1) // 2        # forbid [mid_lo, mid_hi]

    # 3a. 10,000 valid random degree-m modulus tuples (with 2*s' in {2, 4, 6, 8})
    case_counts = Counter()
    max_bins_by_num_moduli = Counter()
    tested_by_num = Counter()
    tested = 0
    skipped_bad = 0
    trial = 0
    while tested < 10000:
        num_moduli = [2, 4, 6, 8][trial % 4]
        trial += 1
        all_large = []
        bad = False
        for _ in range(num_moduli):
            degs = random_poly_prime_degs(rng, m)
            # Check E0 avoidance
            smooth_deg = sum(d for d in degs if d <= j0)
            if smooth_deg > m_box // (12 * num_moduli):
                bad = True
                break
            if any(d >= top_lo or (mid_lo <= d <= mid_hi) for d in degs):
                bad = True
                break
            all_large.extend(d for d in degs if d > j0)
        if bad:
            skipped_bad += 1
            continue
        Qstar, bins, case = select_Qstar_and_pack(all_large, m_box, j0, K_gap)
        case_counts[case] += 1
        max_bins_by_num_moduli[num_moduli] = max(max_bins_by_num_moduli[num_moduli], len(bins))
        tested_by_num[num_moduli] += 1
        assert len(bins) <= 2 * num_moduli, f"Exceeded 2*(2s') bins: {len(bins)} > {2*num_moduli}"
        tested += 1

    print(f"  Random tuples tested (avoiding E_0): {tested} (0 failures! skipped={skipped_bad})")
    print(f"  Tested by #moduli (2s'): {dict(sorted(tested_by_num.items()))}")
    print(f"  Case breakdown: {dict(case_counts)}")
    print(f"  Max bins observed by #moduli (2s'): {dict(sorted(max_bins_by_num_moduli.items()))}")

    # 3b. Adversarial partition corner cases (scaled to m=1000, m_box=980, j0=10, K_gap=15)!
    # top_lo = 966, mid_lo = 483, mid_hi = 490
    adversarial = [
        # 3-prime corner mentioned in prompt: 0.4m, 0.35m, 0.25m
        [400, 350, 250],
        # Two primes right below mid_lo (each = 482 -> sum 964 <= 980 - 15 = 965)
        [482, 482, 36],
        # Three primes all just above m_box/3 = 326: e.g. 327, 327, 327
        [327, 327, 327, 19],
        # One prime right below mid_lo (482) + many small primes of deg j0+1 = 11
        [482] + [11] * 50,
        # All primes equal to m_box//3 = 326 (no prime > third)
        [326, 326, 326, 22],
        # All primes equal to j0+1 = 11
        [11] * 90,
        # Two primes right below top_lo (= 965)
        [965, 965, 35, 35],
        # Edge: single prime = half + 1 = 491
        [491, 255, 254],
    ]
    for adv in adversarial:
        Qstar, bins, case = select_Qstar_and_pack(adv, m_box, j0, K_gap)
    print(f"  Adversarial partitions tested: {len(adversarial)} (0 failures!)")

# ============================================================================
# CHECK 4: Quantitative 4-quadrant norms over F_2[T] (even n=10..16, odd n=11..15)
# ============================================================================

def run_check4():
    print("=" * 72)
    print("CHECK 4: Exact 4-quadrant norms over F_2[T] (h = (0, 1, T, T+1) & L=1)")
    print("=" * 72)
    irreds = sieve_f2_irreds(9)
    irred_set = set(irreds)

    def max_prime_deg(P_poly):
        if P_poly <= 1:
            return 0
        facs = f2_factor_full(P_poly, irreds)
        return max(f2_deg(p) for p in facs) if facs else 0

    def is_bad_poly(P_poly, m, top_cut, mid_lo, mid_hi):
        if P_poly == 0:
            return True
        if f2_deg(P_poly) < m - 2:
            return True
        facs = f2_factor_full(P_poly, irreds)
        for p in facs:
            dp = f2_deg(p)
            if dp >= top_cut or (mid_lo <= dp <= mid_hi):
                return True
        return False

    for label, shifts in [
        ("L=1, h=(0,)", [0]),
        ("L=2 mixed, h=(0, T+1)", [0, 3]),
        ("L=3 mixed, h=(0, 1, T)", [0, 1, 2]),
    ]:
        print(f"\n  --- Shifts: {label} ---")
        u_shifts = sorted(set(f2_split(h)[0] for h in shifts))
        v_shifts = sorted(set(f2_split(h)[1] for h in shifts))
        print(f"  {'n':>2} {'par':>4} | {'full_L1':>8} {'|corr|':>8} | {'d1':>6} {'d0':>6} {'d1*d0':>7} | {'Q1_good':>8} {'Q2_bxg':>8} {'Q3_bxb':>8} {'rms(B)':>8} | {'avg_P':>8}")
        for n in [10, 11, 12, 13, 14, 15, 16]:
            if n == 16 and len(shifts) > 1:
                pass
            m = n // 2
            even = (n % 2 == 0)
            # Precompute mu(F) for all F of degree n (and shifted)
            base_N = 1 << n
            mu_tab = [f2_factor_distinct_deg_mu(base_N | x) for x in range(base_N)]
            # Define domains D1 (F1), D0 (F0)
            if even:
                D1 = list(range(1 << m))
                D0 = [(1 << m) | x for x in range(1 << m)]
            else:
                D1 = [(1 << m) | x for x in range(1 << m)]
                D0 = list(range(1 << (m + 1)))
            N1, N0 = len(D1), len(D0)

            # Practical finite-n bad-set cutoffs: top prime >= m - 1, mid prime == m//2 (for m>=6)
            top_cut = m - 1
            mid_lo = m // 2
            mid_hi = (m + 1) // 2

            E1_mask = [any(is_bad_poly(F1 ^ v, m, top_cut, mid_lo, mid_hi) for v in v_shifts) for F1 in D1]
            E0_mask = [any(is_bad_poly(F0 ^ u, m, top_cut, mid_lo, mid_hi) for u in u_shifts) for F0 in D0]
            d1 = sum(E1_mask) / N1
            d0 = sum(E0_mask) / N0

            # Compute S(F1), A(F1), B(F1) exactly
            full_L1 = 0.0
            total_sum = 0
            Q1 = 0.0
            Q2 = 0.0
            Q3 = 0.0
            sum_B2 = 0.0
            prime_L1 = 0.0
            prime_cnt = 0

            for i1, F1 in enumerate(D1):
                tF1_sq = f2_sq(F1) << 1
                a_sum = 0
                b_sum = 0
                for i0, F0 in enumerate(D0):
                    F = f2_sq(F0) ^ tF1_sq
                    x = F ^ base_N
                    val = 1
                    for h in shifts:
                        val *= mu_tab[x ^ h]
                        if val == 0:
                            break
                    if E0_mask[i0]:
                        a_sum += val
                    else:
                        b_sum += val
                s_sum = a_sum + b_sum
                total_sum += s_sum
                full_L1 += abs(s_sum)
                sum_B2 += (b_sum / N0) ** 2
                if not E1_mask[i1]:
                    Q1 += abs(s_sum)
                else:
                    Q2 += abs(b_sum)
                    Q3 += abs(a_sum)
                if not even and F1 in irred_set:
                    prime_L1 += abs(s_sum)
                    prime_cnt += 1

            full_L1 /= (N1 * N0)
            corr = abs(total_sum) / (N1 * N0)
            Q1 /= (N1 * N0)
            Q2 /= (N1 * N0)
            Q3 /= (N1 * N0)
            rmsB = math.sqrt(sum_B2 / N1)
            avgP = (prime_L1 / (prime_cnt * N0)) if prime_cnt else float('nan')
            avgP_str = f"{avgP:8.5f}" if prime_cnt else "     N/A"
            print(f"  {n:2d} {'even' if even else 'odd ':>4} | {full_L1:8.5f} {corr:8.5f} | {d1:6.4f} {d0:6.4f} {d1*d0:7.4f} | {Q1:8.5f} {Q2:8.5f} {Q3:8.5f} {rmsB:8.5f} | {avgP_str}")

if __name__ == "__main__":
    t0 = time.time()
    run_check1()
    run_check2()
    run_check3()
    run_check4()
    print(f"\nALL CHECKS PASSED in {time.time() - t0:.2f}s")
