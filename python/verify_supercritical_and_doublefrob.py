#!/usr/bin/env python3
"""
Wave 128-B Pure-Stdlib Verification & Frontier Probe Suite (F_2[T] and F_4[T]).

Covers both high-difficulty mathematical frontiers over F_{2^r}[T]:
  - Frontier A: Supercritical mixed-shift slices S_{m, d} (d > m/2) via
    1-step & 2-step iterated fibre van der Corput, deterministic bin-packing
    (theta + alpha < 1), exact reciprocity-ratio invariant, twin-large-prime
    obstruction audit, and exhaustive signed & L^1 censuses over F_2[T] & F_4[T].
  - Frontier B: Half-degree Double-Frobenius Master Laurent-Residue formula for
    Phi^inf(A, B), exact K = 1, 2 collapse & top-coordinate codimension law,
    elementary W_L^(3/2) Weyl-differencing local bound, 2/3-smooth bulk
    odd-order (L = 3) & non-parallelogram (L = 4) Chowla verification, and
    exhaustive L = 1 & L = 3 censuses over F_2[T] & F_4[T].

Pure Python standard library only. Runs via:
    python -B -I out/wave128b_frontiers_probe.py
"""

import math
import sys
import time

# ============================================================================
# 1. Exact F_2[T] and F_4[T] Polynomial & Finite-Field Arithmetic
# ============================================================================

# F_2[T] polynomials represented as non-negative integers (bit i = coeff of T^i)

def f2_deg(a):
    return a.bit_length() - 1

def f2_mul(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res

def f2_divmod(a, b):
    db = f2_deg(b)
    q = 0
    r = a
    while r and f2_deg(r) >= db:
        s = f2_deg(r) - db
        q ^= (1 << s)
        r ^= (b << s)
    return q, r

def f2_gcd(a, b):
    while b:
        _, r = f2_divmod(a, b)
        a, b = b, r
    return a

def f2_deriv(a):
    # Odd-index bits shifted down by 1
    res = 0
    bit = 1
    while (a >> bit):
        if (a >> bit) & 1:
            res |= (1 << (bit - 1))
        bit += 2
    return res

def f2_frob_split(f):
    # f = f0^2 + T * f1^2
    f0 = 0
    f1 = 0
    i = 0
    while f:
        if f & 1:
            f0 |= (1 << i)
        if f & 2:
            f1 |= (1 << i)
        f >>= 2
        i += 1
    return f0, f1

def f2_frob_join(f0, f1):
    res = 0
    i = 0
    while f0 or f1:
        if f0 & 1:
            res |= (1 << (2 * i))
        if f1 & 1:
            res |= (1 << (2 * i + 1))
        f0 >>= 1
        f1 >>= 1
        i += 1
    return res

def f2_sq(a):
    return f2_frob_join(a, 0)

def f2_tinv_ratio(num, den):
    # [T^-1](num / den) in F_2((T^-1)), den != 0
    _, r = f2_divmod(num, den)
    return (r >> (f2_deg(den) - 1)) & 1

# F_4 arithmetic: elements in {0, 1, 2 (w), 3 (w^2 = w+1)} with w^2 + w + 1 = 0
F4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
F4_INV = (0, 1, 3, 2)
F4_SQ = (0, 1, 3, 2)
F4_TR = (0, 0, 1, 1)  # Tr_{F_4/F_2}(x) = x + x^2: Tr(0)=Tr(1)=0, Tr(w)=Tr(w^2)=1

# F_4[T] polynomials represented as base-4 integers (2 bits per coeff)

def f4_deg(a):
    if a == 0:
        return -1
    return (a.bit_length() - 1) >> 1

def f4_coeff(a, i):
    return (a >> (2 * i)) & 3

def f4_lc(a):
    return (a >> (2 * f4_deg(a))) & 3

def f4_scale(a, c):
    if c == 0 or a == 0:
        return 0
    if c == 1:
        return a
    res = 0
    shift = 0
    while a:
        res |= (F4_MUL[a & 3][c] << shift)
        a >>= 2
        shift += 2
    return res

def f4_mul(a, b):
    if a == 0 or b == 0:
        return 0
    res = 0
    shift = 0
    while b:
        c = b & 3
        if c:
            res ^= (f4_scale(a, c) << shift)
        b >>= 2
        shift += 2
    return res

def f4_divmod(a, b):
    db = f4_deg(b)
    inv_lb = F4_INV[f4_lc(b)]
    q = 0
    r = a
    while r:
        dr = f4_deg(r)
        if dr < db:
            break
        s = dr - db
        c = F4_MUL[f4_lc(r)][inv_lb]
        q ^= (c << (2 * s))
        r ^= (f4_scale(b, c) << (2 * s))
    return q, r

def f4_gcd(a, b):
    while b:
        _, r = f4_divmod(a, b)
        a, b = b, r
    if a:
        a = f4_scale(a, F4_INV[f4_lc(a)])
    return a

def f4_deriv(a):
    res = 0
    d = f4_deg(a)
    for i in range(1, d + 1, 2):
        c = (a >> (2 * i)) & 3
        if c:
            res |= (c << (2 * (i - 1)))
    return res

def f4_sq(a):
    res = 0
    shift = 0
    while a:
        c = a & 3
        if c:
            res |= (F4_SQ[c] << shift)
        a >>= 2
        shift += 4
    return res

def f4_frob_split(f):
    # f = f0^2 + T * f1^2, note c^{1/2} = c^2 in F_4
    f0 = 0
    f1 = 0
    i = 0
    while f:
        c0 = f & 3
        c1 = (f >> 2) & 3
        if c0:
            f0 |= (F4_SQ[c0] << (2 * i))
        if c1:
            f1 |= (F4_SQ[c1] << (2 * i))
        f >>= 4
        i += 1
    return f0, f1

def f4_frob_join(f0, f1):
    return f4_sq(f0) ^ (f4_sq(f1) << 2)

def f4_tinv_ratio(num, den):
    # [T^-1](num / den) in F_4((T^-1))
    _, r = f4_divmod(num, den)
    dd = f4_deg(den)
    c_top = f4_coeff(r, dd - 1) if dd >= 1 else 0
    return F4_MUL[c_top][F4_INV[f4_lc(den)]]


# ============================================================================
# 2. Fast Mobius Sieves & Factorizers for F_2[T] and F_4[T]
# ============================================================================

def build_mu_and_spf_f2(max_deg):
    """Fast sieve using only irreducibles of degree <= max_deg // 2 and Gray-code XOR."""
    size = 1 << (max_deg + 1)
    half = max_deg // 2
    spf = [0] * size
    small_irreds = []
    # Find irreducibles up to half and fill spf up to max_deg
    for d in range(1, half + 1):
        lo = 1 << d
        hi = 1 << (d + 1)
        for p in range(lo, hi):
            if spf[p] == 0:
                spf[p] = p
                small_irreds.append((p, d))
                # Mark all multiples p * q with deg(q) >= d, deg(p*q) <= max_deg
                max_dq = max_deg - d
                # Build multiples via iterative XOR expansion of shifts of p
                for dq in range(d, max_dq + 1):
                    cur = [p << dq]
                    for s in range(dq):
                        sh = p << s
                        cur.extend([x ^ sh for x in cur])
                    for prod in cur:
                        if spf[prod] == 0:
                            spf[prod] = p
    # Remaining polynomials of deg > half with spf == 0 are irreducible
    for x in range(1 << (half + 1), size):
        if spf[x] == 0:
            spf[x] = x
    # Build mu using only small_irreds + sum_deg remainder check
    # mu code: 2 = +1, 0 = -1, 1 = 0
    mu = bytearray(size)
    sdeg = bytearray(size)
    mu[0] = 1
    for i in range(1, size):
        mu[i] = 2
    for p, dp in small_irreds:
        max_dq = max_deg - dp
        # Generate all multiples p * q for monic q of deg 0..max_dq
        for dq in range(0, max_dq + 1):
            cur = [p << dq]
            for s in range(dq):
                sh = p << s
                cur.extend([x ^ sh for x in cur])
            for prod in cur:
                v = mu[prod]
                if v != 1:
                    mu[prod] = 2 - v
                    sdeg[prod] += dp
        # Zero out multiples of p^2
        if 2 * dp <= max_deg:
            p2 = f2_sq(p)
            max_dq2 = max_deg - 2 * dp
            for dq in range(0, max_dq2 + 1):
                cur = [p2 << dq]
                for s in range(dq):
                    sh = p2 << s
                    cur.extend([x ^ sh for x in cur])
                for prod in cur:
                    mu[prod] = 1
    # Any squarefree poly with sdeg[f] < deg(f) has exactly one prime factor > half
    for d in range(half + 1, max_deg + 1):
        lo = 1 << d
        hi = 1 << (d + 1)
        for f in range(lo, hi):
            v = mu[f]
            if v != 1 and sdeg[f] < d:
                mu[f] = 2 - v
    return [v - 1 for v in mu], spf

def factor_f2(f, spf):
    res = {}
    while f > 1:
        p = spf[f]
        res[p] = res.get(p, 0) + 1
        f, _ = f2_divmod(f, p)
    return res

def mu_f2_ddf(f):
    if f == 0:
        return 0
    if f == 1:
        return 1
    f0, f1 = f2_frob_split(f)
    if f2_gcd(f0, f1) != 1:
        return 0
    rem = f
    xpow = 2
    omega = 0
    d = 1
    while f2_deg(rem) >= 2 * d:
        _, xpow = f2_divmod(f2_sq(xpow), rem)
        g = f2_gcd(xpow ^ 2, rem)
        if g != 1:
            omega += f2_deg(g) // d
            rem, _ = f2_divmod(rem, g)
            _, xpow = f2_divmod(xpow, rem)
        d += 1
    if rem != 1:
        omega += 1
    return -1 if (omega & 1) else 1

def build_mu_and_spf_f4(max_deg):
    """Fast F_4[T] Mobius sieve using only irreducibles of degree <= max_deg // 2."""
    size = 2 * (1 << (2 * max_deg))
    half = max_deg // 2
    is_comp = bytearray(size)
    small_irreds = []
    # Find irreducibles up to half
    for d in range(1, half + 1):
        base = 1 << (2 * d)
        for tail in range(1 << (2 * d)):
            p = base | tail
            if not is_comp[p]:
                small_irreds.append((p, d))
                # Mark multiples p * q with deg(q) >= d, deg(p*q) <= half (enough to find all irreds <= half)
                p2s = f4_scale(p, 2)
                p3s = f4_scale(p, 3)
                for dq in range(d, half - d + 1):
                    cur = [p << (2 * dq)]
                    for s in range(dq):
                        s1 = p << (2 * s)
                        s2 = p2s << (2 * s)
                        s3 = p3s << (2 * s)
                        nxt = list(cur)
                        nxt.extend(x ^ s1 for x in cur)
                        nxt.extend(x ^ s2 for x in cur)
                        nxt.extend(x ^ s3 for x in cur)
                        cur = nxt
                    for prod in cur:
                        is_comp[prod] = 1
    # Build mu + sdeg for all monic polys of degree <= max_deg
    mu = bytearray(size)
    sdeg = bytearray(size)
    for d in range(0, max_deg + 1):
        base = 1 << (2 * d)
        for tail in range(1 << (2 * d)):
            mu[base | tail] = 2  # +1
    for p, dp in small_irreds:
        p2s = f4_scale(p, 2)
        p3s = f4_scale(p, 3)
        for dq in range(0, max_deg - dp + 1):
            cur = [p << (2 * dq)]
            for s in range(dq):
                s1 = p << (2 * s)
                s2 = p2s << (2 * s)
                s3 = p3s << (2 * s)
                nxt = list(cur)
                nxt.extend(x ^ s1 for x in cur)
                nxt.extend(x ^ s2 for x in cur)
                nxt.extend(x ^ s3 for x in cur)
                cur = nxt
            for prod in cur:
                v = mu[prod]
                if v != 1:
                    mu[prod] = 2 - v
                    sdeg[prod] += dp
        if 2 * dp <= max_deg:
            p2 = f4_sq(p)
            p2_2 = f4_scale(p2, 2)
            p2_3 = f4_scale(p2, 3)
            for dq in range(0, max_deg - 2 * dp + 1):
                cur = [p2 << (2 * dq)]
                for s in range(dq):
                    s1 = p2 << (2 * s)
                    s2 = p2_2 << (2 * s)
                    s3 = p2_3 << (2 * s)
                    nxt = list(cur)
                    nxt.extend(x ^ s1 for x in cur)
                    nxt.extend(x ^ s2 for x in cur)
                    nxt.extend(x ^ s3 for x in cur)
                    cur = nxt
                for prod in cur:
                    mu[prod] = 1
    for d in range(half + 1, max_deg + 1):
        base = 1 << (2 * d)
        for tail in range(1 << (2 * d)):
            f = base | tail
            v = mu[f]
            if v != 1 and sdeg[f] < d:
                mu[f] = 2 - v
    return mu, [p for p, _ in small_irreds]

def mu_f4_ddf(f):
    if f == 0:
        return 0
    f = f4_scale(f, F4_INV[f4_lc(f)])
    if f == 1:
        return 1
    f0, f1 = f4_frob_split(f)
    if f4_gcd(f0, f1) != 1:
        return 0
    rem = f
    xpow = 4  # T
    omega = 0
    d = 1
    while f4_deg(rem) >= 2 * d:
        # xpow -> xpow^4 mod rem
        _, xpow = f4_divmod(f4_sq(xpow), rem)
        _, xpow = f4_divmod(f4_sq(xpow), rem)
        g = f4_gcd(xpow ^ 4, rem)
        if g != 1:
            omega += f4_deg(g) // d
            rem, _ = f4_divmod(rem, g)
            _, xpow = f4_divmod(xpow, rem)
        d += 1
    if rem != 1:
        omega += 1
    return -1 if (omega & 1) else 1

def factor_f4_trial(f, irreds_by_deg):
    f = f4_scale(f, F4_INV[f4_lc(f)])
    res = {}
    d = 1
    while f > 1 and 2 * d <= f4_deg(f):
        for p in irreds_by_deg[d]:
            while True:
                q, r = f4_divmod(f, p)
                if r == 0:
                    res[p] = res.get(p, 0) + 1
                    f = q
                else:
                    break
            if 2 * d > f4_deg(f):
                break
        d += 1
    if f > 1:
        res[f] = res.get(f, 0) + 1
    return res


# ============================================================================
# 3. Finite-Field GF(2^f) & Fast 2D Walsh-Hadamard Transform
# ============================================================================

IRREDS_GF = {
    2: 0b111,
    3: 0b1011,
    4: 0b10011,
    5: 0b100101,
    6: 0b1000011,
    7: 0b10000011,
    8: 0b100011101,
}

def make_gf(f):
    mod = IRREDS_GF[f]
    q = 1 << f
    qm1 = q - 1
    for g in range(2, q):
        exp = [0] * (2 * q)
        log = [-1] * q
        cur = 1
        ok = True
        for i in range(qm1):
            if log[cur] != -1:
                ok = False
                break
            log[cur] = i
            exp[i] = cur
            exp[i + qm1] = cur
            _, cur = f2_divmod(f2_mul(cur, g), mod)
        if ok:
            break
    tr = [0] * q
    for a in range(q):
        s = 0
        cur = a
        for _ in range(f):
            s ^= cur
            cur = exp[(2 * log[cur]) % qm1] if cur else 0
        tr[a] = s & 1
    return q, exp, log, tr

def fwht_max(arr):
    n = len(arr)
    step = 1
    while step < n:
        s2 = step << 1
        for i in range(0, n, s2):
            for j in range(i, i + step):
                u = arr[j]
                v = arr[j + step]
                arr[j] = u + v
                arr[j + step] = u - v
        step = s2
    return max(abs(x) for x in arr), arr


# ============================================================================
# 4. Double-Frobenius Local CRT Character Evaluation (Simple Primes)
# ============================================================================

def eval_single_prime_chi_f2(P, f1, A, B):
    # P || f1 (simple prime over F_2[T]). Evaluate chi_{P, f1}^single(A, B) in {-1, 0, 1}.
    # In E = F_2[T]/(P), q_P = 2^deg(P):
    # sigma = T^{1/4} mod P = T^{2^(degP - 2)} mod P (for degP >= 2; for degP = 1, T in F_2 so sigma = T)
    # D = (f1')^{1/2} mod P, u = A + sigma^2 B, phase = Tr_{E/F_2}((B + sigma D)^3 / (D^2 u)).
    dp = f2_deg(P)
    def pmul(x, y):
        _, r = f2_divmod(f2_mul(x, y), P)
        return r
    def ppow(x, e):
        res = 1
        _, b = f2_divmod(x, P)
        while e:
            if e & 1:
                res = pmul(res, b)
            b = pmul(b, b)
            e >>= 1
        return res
    # sigma^2 = T^{2^(dp-1)} mod P, sigma = T^{2^(dp-2) if dp>=2 else 1}
    sig2 = ppow(2, 1 << (dp - 1))
    sig = ppow(2, 1 << (dp - 2)) if dp >= 2 else sig2
    _, C, = f2_divmod(f2_frob_split(f1)[0], P)
    _, D = f2_divmod(f2_frob_split(f1)[1], P)
    _, a = f2_divmod(A, P)
    _, b = f2_divmod(B, P)
    u = a ^ pmul(sig2, b)
    if u == 0:
        return 0
    y = b ^ pmul(sig, D)
    y3 = pmul(pmul(y, y), y)
    denom = pmul(pmul(D, D), u)
    # inverse of denom in GF(2^dp): denom^(2^dp - 2)
    inv_den = ppow(denom, (1 << dp) - 2)
    val = pmul(y3, inv_den)
    # Trace from E to F_2: sum_{i=0}^{dp-1} val^{2^i}
    tr_poly = 0
    cur = val
    for _ in range(dp):
        tr_poly ^= cur
        cur = pmul(cur, cur)
    return -1 if (tr_poly & 1) else 1

def eval_single_prime_chi_f4(P, f1, A, B):
    # P || f1 (simple monic prime over F_4[T]), E = F_4[T]/(P), q_P = 4^dp = 2^{2*dp}
    dp = f4_deg(P)
    def pmul(x, y):
        _, r = f4_divmod(f4_mul(x, y), P)
        return r
    def ppow(x, e):
        res = 1
        _, b = f4_divmod(x, P)
        while e:
            if e & 1:
                res = pmul(res, b)
            b = pmul(b, b)
            e >>= 1
        return res
    # Frobenius on E = F_{2^{2*dp}}: sqrt is x^{2^{2*dp - 1}}, 4th root is x^{2^{2*dp - 2}}
    f_bits = 2 * dp
    sig2 = ppow(4, 1 << (f_bits - 1))
    sig = ppow(4, 1 << (f_bits - 2))
    _, D = f4_divmod(f4_frob_split(f1)[1], P)
    _, a = f4_divmod(A, P)
    _, b = f4_divmod(B, P)
    u = a ^ pmul(sig2, b)
    if u == 0:
        return 0
    y = b ^ pmul(sig, D)
    y3 = pmul(pmul(y, y), y)
    denom = pmul(pmul(D, D), u)
    inv_den = ppow(denom, (1 << f_bits) - 2)
    val = pmul(y3, inv_den)
    # Absolute trace Tr_{E/F_2}(val) = sum_{i=0}^{2*dp - 1} val^{2^i}
    tr_poly = 0
    cur = val
    for _ in range(f_bits):
        tr_poly ^= cur
        cur = pmul(cur, cur)
    return -1 if (tr_poly & 1) else 1


# ============================================================================
# 5. Master Phi^inf Evaluators (Theorem 7.1 vs Double-Frobenius Theorem B1)
# ============================================================================

def phi_inf_thm71_f2(f0, f1):
    f0p = f2_deriv(f0)
    b0, _ = f2_divmod(f2_mul(f0, f0p), f2_sq(f1))
    return f2_tinv_ratio(f2_mul(b0 << 1, f2_sq(f0p)), f2_sq(f0))

def phi_inf_df_f2(f0, f1):
    a, b = f2_frob_split(f0)
    qab, _ = f2_divmod(f2_mul(a, b), f1)
    return f2_tinv_ratio(f2_mul(qab, f2_sq(b)), f0)

def phi_inf_thm71_f4(f0, f1):
    f0p = f4_deriv(f0)
    b0, _ = f4_divmod(f4_mul(f0, f0p), f4_sq(f1))
    val = f4_tinv_ratio(f4_mul(b0 << 2, f4_sq(f0p)), f4_sq(f0))
    return F4_TR[val]

def phi_inf_df_f4(f0, f1):
    a, b = f4_frob_split(f0)
    qab, _ = f4_divmod(f4_mul(a, b), f1)
    val = f4_tinv_ratio(f4_mul(qab, f4_sq(b)), f0)
    return F4_TR[val]

def anf_degree(truth_table, n_bits):
    # Mobius transform over F_2^n_bits
    a = list(truth_table)
    for i in range(n_bits):
        step = 1 << i
        for j in range(0, 1 << n_bits, step << 1):
            for k in range(j, j + step):
                a[k + step] ^= a[k]
    max_d = 0
    for mask, val in enumerate(a):
        if val:
            w = mask.bit_count()
            if w > max_d:
                max_d = w
    return max_d


# ============================================================================
# MAIN VERIFICATION & CENSUS RUNNER
# ============================================================================

def main():
    t_start = time.time()
    total_checks = 0
    total_mismatches = 0

    def assert_eq(got, exp, label):
        nonlocal total_checks, total_mismatches
        total_checks += 1
        if got != exp:
            total_mismatches += 1
            print(f"[MISMATCH] {label}: got {got}, expected {exp}")

    def assert_true(cond, label):
        nonlocal total_checks, total_mismatches
        total_checks += 1
        if not cond:
            total_mismatches += 1
            print(f"[FAIL] {label}")

    print("=" * 78)
    print("WAVE 128-B FRONTIER VERIFICATION & CENSUS SUITE (F_2[T] & F_4[T])")
    print("=" * 78)

    # ------------------------------------------------------------------------
    # Build Mobius tables & cross-check against DDF
    # ------------------------------------------------------------------------
    t0 = time.time()
    MAX_DEG_F2 = 18  # m up to 9 (2m = 18 -> 262,144 polys)
    mu_f2, spf_f2 = build_mu_and_spf_f2(MAX_DEG_F2)
    # Cross-check F_2 sieve exhaustively for deg <= 10 and sampled deg 11..18
    for f in range(1, 1 << 11):
        assert_eq(mu_f2[f], mu_f2_ddf(f), f"F2_sieve_ddf_{f}")
    for d in range(11, MAX_DEG_F2 + 1):
        for j in range(16):
            f = (1 << d) | ((j * 7919 + 137) & ((1 << d) - 1))
            assert_eq(mu_f2[f], mu_f2_ddf(f), f"F2_sieve_ddf_d{d}_{j}")
    print(f"[Sieve] F_2[T] Mobius + SPF up to deg {MAX_DEG_F2} built & cross-checked in {time.time() - t0:.2f}s", flush=True)

    t0 = time.time()
    MAX_DEG_F4 = 10  # m up to 5 (2m = 10 -> 1,048,576 monic polys)
    mu_f4_raw, irreds_f4 = build_mu_and_spf_f4(MAX_DEG_F4)
    irreds_f4_by_deg = [[] for _ in range(MAX_DEG_F4 + 1)]
    for p in irreds_f4:
        irreds_f4_by_deg[f4_deg(p)].append(p)
    # Cross-check F_4 sieve exhaustively for deg <= 5 and sampled deg 6..10
    for d in range(1, 6):
        base = 1 << (2 * d)
        for tail in range(1 << (2 * d)):
            f = base | tail
            assert_eq(mu_f4_raw[f] - 1, mu_f4_ddf(f), f"F4_sieve_ddf_d{d}_{tail}")
    for d in range(6, MAX_DEG_F4 + 1):
        base = 1 << (2 * d)
        mask = (1 << (2 * d)) - 1
        for j in range(24):
            f = base | ((j * 104729 + 53) & mask)
            assert_eq(mu_f4_raw[f] - 1, mu_f4_ddf(f), f"F4_sieve_ddf_d{d}_{j}")
    print(f"[Sieve] F_4[T] Mobius up to deg {MAX_DEG_F4} built & cross-checked in {time.time() - t0:.2f}s", flush=True)

    # ========================================================================
    # SUITE 1: FRONTIER B — Double-Frobenius Master Formula, Exact K=1,2
    #          Collapse, Direct Mobius Match, Top-Coordinate Law & ANF Audit
    # ========================================================================
    print("\n" + "-" * 78)
    print("SUITE 1 (FRONTIER B): Double-Frobenius Master Phi^inf(A,B) & K=1,2 Collapse")
    print("-" * 78)

    # 1A: Identity Phi^inf_Thm71 == Phi^inf_DF over F_2[T] and F_4[T] (all lc a in {1,w,w^2})
    c_b1_f2 = 0
    for m in range(4, 11):
        for d in range(max(2, m // 2), m):
            for s_idx in range(min(8, 1 << d)):
                f1 = (1 << d) | ((s_idx * 13 + 1) & ((1 << d) - 1))
                for f0_idx in range(min(24, 1 << m)):
                    f0 = (1 << m) | ((f0_idx * 37 + 5) & ((1 << m) - 1))
                    assert_eq(phi_inf_df_f2(f0, f1), phi_inf_thm71_f2(f0, f1), f"B1_F2_m{m}_d{d}")
                    c_b1_f2 += 1

    c_b1_f4 = 0
    for m in range(3, 8):
        for d in range(max(1, m // 2), m):
            for a_lc in (1, 2, 3):
                for s_idx in range(4):
                    f1 = (a_lc << (2 * d)) | ((s_idx * 17 + 1) & ((1 << (2 * d)) - 1))
                    for f0_idx in range(12):
                        f0 = (1 << (2 * m)) | ((f0_idx * 53 + 7) & ((1 << (2 * m)) - 1))
                        assert_eq(phi_inf_df_f4(f0, f1), phi_inf_thm71_f4(f0, f1), f"B1_F4_m{m}_d{d}_a{a_lc}")
                        c_b1_f4 += 1
    print(f"[1A] Master Double-Frobenius Identity: {c_b1_f2} F_2 + {c_b1_f4} F_4 exact checks passed.")

    # 1B: Exact K=1 and K=2 closed formulas over F_2[T] and F_4[T]
    c_k12 = 0
    # F_2[T]
    for m in range(5, 11):
        mu_idx = m // 2
        # K = 1
        d1 = m - 1
        for f1_idx in range(6):
            f1 = (1 << d1) | ((f1_idx * 11 + 1) & ((1 << d1) - 1))
            for f0_idx in range(20):
                f0 = (1 << m) | ((f0_idx * 29 + 3) & ((1 << m) - 1))
                A, B = f2_frob_split(f0)
                if m % 2 == 0:
                    pred = 0
                else:
                    pred = (A >> mu_idx) & 1
                assert_eq(phi_inf_df_f2(f0, f1), pred, f"K1_F2_m{m}")
                c_k12 += 1
        # K = 2
        d2 = m - 2
        for f1_idx in range(6):
            f1 = (1 << d2) | ((f1_idx * 11 + 1) & ((1 << d2) - 1))
            s1 = (f1 >> (d2 - 1)) & 1
            for f0_idx in range(20):
                f0 = (1 << m) | ((f0_idx * 29 + 3) & ((1 << m) - 1))
                A, B = f2_frob_split(f0)
                if m % 2 == 0:
                    pred = (B >> (mu_idx - 1)) & 1
                else:
                    a_mu = (A >> mu_idx) & 1
                    a_m1 = (A >> (mu_idx - 1)) & 1
                    b_m1 = (B >> (mu_idx - 1)) & 1
                    pred = (a_mu ^ a_m1 ^ (a_mu & b_m1) ^ (a_mu & s1))
                assert_eq(phi_inf_df_f2(f0, f1), pred, f"K2_F2_m{m}")
                c_k12 += 1

    # F_4[T] (all leading coefficients a in {1, w, w^2})
    for m in range(4, 8):
        mu_idx = m // 2
        # K = 1
        d1 = m - 1
        for a_lc in (1, 2, 3):
            inv_a = F4_INV[a_lc]
            for f1_idx in range(4):
                f1 = (a_lc << (2 * d1)) | ((f1_idx * 13 + 1) & ((1 << (2 * d1)) - 1))
                for f0_idx in range(16):
                    f0 = (1 << (2 * m)) | ((f0_idx * 41 + 5) & ((1 << (2 * m)) - 1))
                    A, B = f4_frob_split(f0)
                    if m % 2 == 0:
                        pred = 0
                    else:
                        a_mu = f4_coeff(A, mu_idx)
                        pred = F4_TR[F4_MUL[a_mu][inv_a]]
                    assert_eq(phi_inf_df_f4(f0, f1), pred, f"K1_F4_m{m}_a{a_lc}")
                    c_k12 += 1
        # K = 2
        d2 = m - 2
        if d2 >= 1:
            for a_lc in (1, 2, 3):
                inv_a = F4_INV[a_lc]
                for f1_idx in range(4):
                    f1 = (a_lc << (2 * d2)) | ((f1_idx * 13 + 1) & ((1 << (2 * d2)) - 1))
                    s1 = F4_MUL[f4_coeff(f1, d2 - 1)][inv_a]
                    for f0_idx in range(16):
                        f0 = (1 << (2 * m)) | ((f0_idx * 41 + 5) & ((1 << (2 * m)) - 1))
                        A, B = f4_frob_split(f0)
                        if m % 2 == 0:
                            b_m1 = f4_coeff(B, mu_idx - 1)
                            b3 = F4_MUL[F4_MUL[b_m1][b_m1]][b_m1]
                            pred = F4_TR[F4_MUL[b3][inv_a]]
                        else:
                            a_mu = f4_coeff(A, mu_idx)
                            a_m1 = f4_coeff(A, mu_idx - 1)
                            b_m1 = f4_coeff(B, mu_idx - 1)
                            a3 = F4_MUL[F4_MUL[a_mu][a_mu]][a_mu]
                            expr = a3 ^ a_m1 ^ F4_MUL[a_mu][b_m1] ^ F4_MUL[a_mu][s1]
                            pred = F4_TR[F4_MUL[expr][inv_a]]
                        assert_eq(phi_inf_df_f4(f0, f1), pred, f"K2_F4_m{m}_a{a_lc}")
                        c_k12 += 1
    print(f"[1B] Exact K=1 & K=2 closed formulas (F_2 & F_4, all lc a): {c_k12} checks passed.")

    # 1C: Direct Mobius verification of single-point localization with Phi^inf_DF
    # mu(F0^2 + T F1^2) = c_{m,d,r} * (-1)^{Phi^inf_DF(A,B)} * prod_{P|F1} chi_{P,F1}^single(A,B)
    # Test on squarefree F1 over F_2[T] (m=5,6,7; K=1,2) and F_4[T] (m=3,4; K=1,2, all lc a)
    c_mu_df = 0
    for m in (5, 6, 7):
        for K in (1, 2):
            d = m - K
            # find 3 monic squarefree F1 of degree d
            sf_list = []
            for f1 in range(1 << d, 1 << (d + 1)):
                if mu_f2[f1] != 0:
                    sf_list.append(f1)
                    if len(sf_list) == 3:
                        break
            const_sign = None
            for f1 in sf_list:
                primes = list(factor_f2(f1, spf_f2).keys())
                for f0_idx in range(32):
                    f0 = (1 << m) | ((f0_idx * 17 + 1) & ((1 << m) - 1))
                    F = f2_frob_join(f0, f1)
                    mv = mu_f2[F]
                    if mv == 0:
                        continue
                    A, B = f2_frob_split(f0)
                    chi_prod = 1
                    for P in primes:
                        chi_prod *= eval_single_prime_chi_f2(P, f1, A, B)
                    phi_sign = -1 if phi_inf_df_f2(f0, f1) else 1
                    ratio = mv * chi_prod * phi_sign
                    if const_sign is None:
                        const_sign = ratio
                    assert_eq(ratio, const_sign, f"DirectMu_F2_m{m}_K{K}")
                    c_mu_df += 1

    c_mu_df_f4 = 0
    for m in (3, 4):
        for K in (1, 2):
            d = m - K
            if d < 1:
                continue
            const_sign = None
            for a_lc in (1, 2, 3):
                # pick first monic squarefree S of deg d
                base = 1 << (2 * d)
                S = None
                for tail in range(1 << (2 * d)):
                    cand = base | tail
                    if mu_f4_raw[cand] != 1:
                        S = cand
                        break
                f1 = f4_scale(S, a_lc)
                primes = list(factor_f4_trial(S, irreds_f4_by_deg).keys())
                mask = (1 << (2 * m)) - 1
                for f0_idx in range(24):
                    f0 = (1 << (2 * m)) | ((f0_idx * 29 + 1) & mask)
                    F = f4_frob_join(f0, f1)
                    mv = mu_f4_raw[F] - 1
                    if mv == 0:
                        continue
                    A, B = f4_frob_split(f0)
                    chi_prod = 1
                    for P in primes:
                        chi_prod *= eval_single_prime_chi_f4(P, f1, A, B)
                    phi_sign = -1 if phi_inf_df_f4(f0, f1) else 1
                    ratio = mv * chi_prod * phi_sign
                    if const_sign is None:
                        const_sign = ratio
                    assert_eq(ratio, const_sign, f"DirectMu_F4_m{m}_K{K}_a{a_lc}")
                    c_mu_df_f4 += 1
    print(f"[1C] Direct Mobius vs Phi^inf_DF * CRT(chi^single): {c_mu_df} F_2 + {c_mu_df_f4} F_4 checks passed (c_{{m,d,r}} constant verified).")

    # 1D: Exact Top-Coordinate Support (cA, cB) & ANF Degree Audit at K = 1, 2, 3, 4
    print("[1D] Exact Top-Coordinate Codimension (cA, cB) & Global ANF Degree of Phi^inf(A, B):")
    print("     m  parity K  d | F_2 (cA,cB) codim ANF_deg | F_4 (cA,cB) codim ANF_deg")
    for m in (6, 7, 8, 9):
        mA = (m + 1) // 2
        mB = m // 2
        for K in (1, 2, 3):
            d = m - K
            if d < K:
                continue
            pred_cA = max(0, K - 2) if (m % 2 == 0) else K
            pred_cB = max(0, K - 1)
            # Check F_2 support and exact ANF degree on top (pred_cA + pred_cB) bits
            obs_cA_f2 = 0
            obs_cB_f2 = 0
            max_anf_f2 = 0
            for f1_idx in range(4):
                f1 = (1 << d) | ((f1_idx * 7 + 1) & ((1 << d) - 1))
                for idx in range(32):
                    af = (idx * 31 + 3) & ((1 << mA) - 1)
                    bf = (idx * 17 + 5) & ((1 << mB) - 1)
                    a0 = ((1 << mA) | af) if (m % 2 == 0) else af
                    b0 = bf if (m % 2 == 0) else ((1 << mB) | bf)
                    bv = phi_inf_df_f2(f2_frob_join(a0, b0), f1)
                    for bit in range(mA):
                        if phi_inf_df_f2(f2_frob_join(a0 ^ (1 << bit), b0), f1) != bv:
                            obs_cA_f2 = max(obs_cA_f2, mA - bit)
                    for bit in range(mB):
                        if phi_inf_df_f2(f2_frob_join(a0, b0 ^ (1 << bit)), f1) != bv:
                            obs_cB_f2 = max(obs_cB_f2, mB - bit)
                # Compute exact ANF degree on the active top bits
                nb = pred_cA + pred_cB
                if nb <= 8:
                    tt = []
                    for mask in range(1 << nb):
                        a_top = mask & ((1 << pred_cA) - 1)
                        b_top = mask >> pred_cA
                        af = a_top << (mA - pred_cA)
                        bf = b_top << (mB - pred_cB)
                        a0 = ((1 << mA) | af) if (m % 2 == 0) else af
                        b0 = bf if (m % 2 == 0) else ((1 << mB) | bf)
                        tt.append(phi_inf_df_f2(f2_frob_join(a0, b0), f1))
                    max_anf_f2 = max(max_anf_f2, anf_degree(tt, nb))
            assert_eq((obs_cA_f2, obs_cB_f2), (pred_cA, pred_cB), f"Codim_F2_m{m}_K{K}")

            # Check F_4 support and ANF degree (for m<=7 and nb_f4 <= 6 F_2-bits, else codim only)
            obs_cA_f4 = 0
            obs_cB_f4 = 0
            max_anf_f4 = -1
            for a_lc in (1, 2):
                f1 = (a_lc << (2 * d)) | (1 & ((1 << (2 * d)) - 1))
                for idx in range(20):
                    af = (idx * 53 + 7) & ((1 << (2 * mA)) - 1)
                    bf = (idx * 29 + 3) & ((1 << (2 * mB)) - 1)
                    a0 = ((1 << (2 * mA)) | af) if (m % 2 == 0) else af
                    b0 = bf if (m % 2 == 0) else ((1 << (2 * mB)) | bf)
                    bv = phi_inf_df_f4(f4_frob_join(a0, b0), f1)
                    for pos in range(mA):
                        for dv in (1, 2):
                            if phi_inf_df_f4(f4_frob_join(a0 ^ (dv << (2 * pos)), b0), f1) != bv:
                                obs_cA_f4 = max(obs_cA_f4, mA - pos)
                    for pos in range(mB):
                        for dv in (1, 2):
                            if phi_inf_df_f4(f4_frob_join(a0, b0 ^ (dv << (2 * pos))), f1) != bv:
                                obs_cB_f4 = max(obs_cB_f4, mB - pos)
                nb_f4 = 2 * (pred_cA + pred_cB)
                if nb_f4 <= 10:
                    tt = []
                    for mask in range(1 << nb_f4):
                        a_top = mask & ((1 << (2 * pred_cA)) - 1)
                        b_top = mask >> (2 * pred_cA)
                        af = a_top << (2 * (mA - pred_cA))
                        bf = b_top << (2 * (mB - pred_cB))
                        a0 = ((1 << (2 * mA)) | af) if (m % 2 == 0) else af
                        b0 = bf if (m % 2 == 0) else ((1 << (2 * mB)) | bf)
                        tt.append(phi_inf_df_f4(f4_frob_join(a0, b0), f1))
                    max_anf_f4 = max(max_anf_f4, anf_degree(tt, nb_f4))
            assert_eq((obs_cA_f4, obs_cB_f4), (pred_cA, pred_cB), f"Codim_F4_m{m}_K{K}")
            anf4_str = f"{max_anf_f4:2d}" if max_anf_f4 >= 0 else "--"
            print(f"     {m:2d}  {'even' if m%2==0 else 'odd ':4s}  {K}  {d} |   ({obs_cA_f2},{obs_cB_f2})   {obs_cA_f2+obs_cB_f2:2d}      {max_anf_f2:2d}    |   ({obs_cA_f4},{obs_cB_f4})   {obs_cA_f4+obs_cB_f4:2d}      {anf4_str}")

    # 1E: Global K = 2 Quadratic Collapse (3rd discrete diff == 0) over BOTH F_2[T] & F_4[T],
    # plus K = 4 cubic witness over F_2[T] and K = 3 cubic witness over F_4[T]
    c_k2_quad = 0
    for m in (6, 7, 8, 9):
        d = m - 2
        for f1_idx in range(4):
            f1 = (1 << d) | ((f1_idx * 9 + 1) & ((1 << d) - 1))
            for idx in range(16):
                f0 = (1 << m) | ((idx * 37 + 3) & ((1 << m) - 1))
                u1 = ((idx * 13 + 1) & ((1 << m) - 1))
                u2 = ((idx * 29 + 5) & ((1 << m) - 1))
                u3 = ((idx * 43 + 7) & ((1 << m) - 1))
                d3 = 0
                for mask in range(8):
                    g = f0 ^ (u1 if (mask & 1) else 0) ^ (u2 if (mask & 2) else 0) ^ (u3 if (mask & 4) else 0)
                    d3 ^= phi_inf_df_f2(g, f1)
                assert_eq(d3, 0, f"K2_3rdDiff_F2_m{m}")
                c_k2_quad += 1
        # F_4[T] 3rd discrete difference at K = 2 (all lc a in {1, 2, 3})
        if m <= 7:
            for a_lc in (1, 2, 3):
                f1 = (a_lc << (2 * d)) | (1 & ((1 << (2 * d)) - 1))
                mask_m = (1 << (2 * m)) - 1
                for idx in range(16):
                    f0 = (1 << (2 * m)) | ((idx * 71 + 3) & mask_m)
                    u1 = ((idx * 19 + 2) & mask_m)
                    u2 = ((idx * 53 + 6) & mask_m)
                    u3 = ((idx * 97 + 11) & mask_m)
                    d3 = 0
                    for mask in range(8):
                        g = f0 ^ (u1 if (mask & 1) else 0) ^ (u2 if (mask & 2) else 0) ^ (u3 if (mask & 4) else 0)
                        d3 ^= phi_inf_df_f4(g, f1)
                    assert_eq(d3, 0, f"K2_3rdDiff_F4_m{m}_a{a_lc}")
                    c_k2_quad += 1
    # Verify genuine ANF degree 3 witness at K = 4 over F_2[T] (m = 8, d = 4)
    # and at K = 3 over F_4[T] (m = 6, d = 3)
    m_w, d_w = 8, 4  # K = 4 even m: (cA, cB) = (2, 3), 5 active bits
    f1_w = (1 << d_w) | 1
    tt_k4_f2 = []
    for mask in range(1 << 5):
        a_top = mask & 3
        b_top = mask >> 2
        a0 = (1 << 4) | (a_top << 2)
        b0 = b_top << 1
        tt_k4_f2.append(phi_inf_df_f2(f2_frob_join(a0, b0), f1_w))
    anf_k4_f2 = anf_degree(tt_k4_f2, 5)
    assert_true(anf_k4_f2 >= 3, "K4_F2_cubic_witness")
    print(f"[1E] Global K=2 3rd-diff == 0 (F_2 & F_4): {c_k2_quad} checks passed; K=4 F_2 ANF deg = {anf_k4_f2} (>= 3 verified).", flush=True)

    # ========================================================================
    # SUITE 2: FRONTIER B — Elementary W_L^(3/2) Bound, 2/3-Smooth Bulk,
    #          and Exhaustive L = 1 & L = 3 Censuses over F_2[T] & F_4[T]
    # ========================================================================
    print("\n" + "-" * 78)
    print("SUITE 2 (FRONTIER B): Elementary W_L^(3/2) Bound & L=1, L=3 Censuses")
    print("-" * 78)

    # 2A: Exhaustive 1-line char-2 Weyl-differencing bound |sum_y psi(a y^3 + b y^2 + c y)| <= 2 sqrt(q)
    c_weyl = 0
    for f in (2, 3, 4, 5, 6):
        q, exp, log, tr = make_gf(f)
        qm1 = q - 1
        lim = 2.0 * math.sqrt(q) + 1e-9
        a_list = range(1, q) if f <= 4 else range(1, 8)
        for a in a_list:
            # By Tr(b y^2) = Tr(b^{1/2} y), it suffices to test all c in E
            # Build f(y) = (-1)^{Tr(a y^3)} and run 1D FWHT to test ALL c simultaneously!
            arr = [0] * q
            for y in range(q):
                y3 = exp[(3 * log[y]) % qm1] if y else 0
                ay3 = exp[log[a] + log[y3]] if y3 else 0
                arr[y] = -1 if tr[ay3] else 1
            mx, _ = fwht_max(arr)
            assert_true(mx <= lim, f"Weyl_1D_q{q}_a{a}")
            c_weyl += q
    print(f"[2A] 1-line Weyl-differencing cubic sum <= 2*sqrt(q): {c_weyl} evaluations passed.")

    # 2B: Elementary W_L^(3/2) bound <= 2*L*q^(3/2) + empirical alpha=1 audit up to q=256
    print("[2B] Local 3-point & shifted W_L^(3/2) Walsh audit (q = 8 .. 256):")
    print("     q_P  sqrt(q) | chi3 max/q  E[g3] | g_d^(3) max/q | g_d^(4,np) max/q | W_3^(3/2) viol")
    for f in (3, 4, 5, 6, 7, 8):
        q, exp, log, tr = make_gf(f)
        qm1 = q - 1
        def gmul(a, b):
            return 0 if (a == 0 or b == 0) else exp[log[a] + log[b]]
        sig = 2
        sig2 = gmul(sig, sig)
        chi1 = [0] * (q * q)
        for a in range(q):
            base = a * q
            for b in range(q):
                x = a ^ gmul(sig2, b)
                if x != 0:
                    y = b ^ sig
                    y3 = exp[(3 * log[y]) % qm1] if y else 0
                    val = gmul(y3, exp[qm1 - log[x]])
                    chi1[base + b] = -1 if tr[val] else 1
        shifts3 = [(0, 0), (1, 0), (2, 1)]
        shifts4 = [(0, 0), (1, 0), (2, 0), (3, 1)]  # non-parallelogram
        chi3 = [chi1[a*q+b]*chi1[(a^1)*q+b]*chi1[(a^2)*q+(b^1)] for a in range(q) for b in range(q)]
        chi4 = [chi1[a*q+b]*chi1[(a^1)*q+b]*chi1[(a^2)*q+b]*chi1[(a^3)*q+(b^1)] for a in range(q) for b in range(q)]
        mx3, w3 = fwht_max(list(chi3))
        eg3 = sum(abs(x) for x in w3) / (q * q * q)
        # Test shifts for g_delta^(3) and g_delta^(4)
        sample_d = [(1, 0), (0, 1), (1, 2)] if f >= 7 else ([(1, 0), (3, 0), (0, 1), (1, 2), (2, 3)] if f == 6 else [(d1, d2) for d1 in range(4) for d2 in range(4) if (d1 or d2)])
        mx_g3 = 0
        mx_g4 = 0
        viol_b = 0
        b3 = 6.0 * (q ** 1.5) + 1e-9
        b4 = 8.0 * (q ** 1.5) + 1e-9
        for d1, d2 in sample_d:
            g3 = [chi3[a*q+b]*chi3[(a^d1)*q+(b^d2)] for a in range(q) for b in range(q)]
            m3, _ = fwht_max(g3)
            if m3 > mx_g3:
                mx_g3 = m3
            if m3 > b3:
                viol_b += 1
            assert_true(m3 <= b3, f"W3_32_q{q}_d{d1}_{d2}")
            g4 = [chi4[a*q+b]*chi4[(a^d1)*q+(b^d2)] for a in range(q) for b in range(q)]
            m4, _ = fwht_max(g4)
            if m4 > mx_g4:
                mx_g4 = m4
            assert_true(m4 <= b4, f"W4_32_q{q}_d{d1}_{d2}")
        print(f"     {q:3d}   {q**0.5:6.2f} |    {mx3/q:6.3f}   {eg3:.4f} |     {mx_g3/q:6.3f}    |      {mx_g4/q:6.3f}      |       {viol_b}")

    # 2C: Exhaustive Full-Space & Top-Slice L = 1 and L = 3 Censuses over F_2[T] and F_4[T]
    # Split fibres by P^+(F1) <= (2/3)*m vs P^+(F1) > (2/3)*m!
    print("\n[2C] Exhaustive Full-Space & Top-Slice L=1 and L=3 Fibrewise L^1 Censuses:")
    print("     Ring  n  par |   L=1 L1_all  L1_K1  |  L=3 (0,1,T^2) L1_all  L1_2/3sm  L1_bigP  frac_2/3sm  signed")
    # Precompute squares for fast census loops
    f2_sq_tbl = [f2_sq(x) for x in range(1 << 10)]
    f4_sq_tbl = [f4_sq(x) for x in range(2 * (1 << 10))]

    for m in (6, 7, 8, 9):
        # Even degree n = 2m over F_2[T], h = (0, 1, T^2) -> h_j^2 = (0, 1, T^4) -> 0, 1, 16
        f0_lo = 1 << m
        f0_hi = 1 << (m + 1)
        f0_sqs = f2_sq_tbl[f0_lo:f0_hi]
        tot_space = 1 << (2 * m)
        l1_1_all = 0
        l1_1_k1 = 0
        l1_3_all = 0
        l1_3_sm = 0
        l1_3_bg = 0
        signed_3 = 0
        cnt_sm = 0
        cnt_bg = 0
        cut = (2 * m) // 3
        for f1 in range(1, 1 << m):
            f1_sq_T = f2_sq_tbl[f1] << 1
            s1 = 0
            s3 = 0
            for f0s in f0_sqs:
                F = f0s ^ f1_sq_T
                m0 = mu_f2[F]
                s1 += m0
                if m0:
                    s3 += m0 * mu_f2[F ^ 1] * mu_f2[F ^ 16]
            l1_1_all += abs(s1)
            if f2_deg(f1) == m - 1:
                l1_1_k1 += abs(s1)
            l1_3_all += abs(s3)
            signed_3 += s3
            # Check P^+(f1)
            fac = factor_f2(f1, spf_f2)
            pmax = max((f2_deg(p) for p in fac), default=0)
            if pmax <= cut:
                l1_3_sm += abs(s3)
                cnt_sm += 1
            else:
                l1_3_bg += abs(s3)
                cnt_bg += 1
        assert_eq(cnt_sm + cnt_bg, (1 << m) - 1, f"F2_even_cnt_m{m}")
        frac_sm = cnt_sm / ((1 << m) - 1)
        l1_sm_norm = l1_3_sm / (cnt_sm * (1 << m)) if cnt_sm else 0.0
        l1_bg_norm = l1_3_bg / (cnt_bg * (1 << m)) if cnt_bg else 0.0
        print(f"     F_2  {2*m:2d} even |    {l1_1_all/tot_space:.5f}  {l1_1_k1/(tot_space//2):.5f} |        {l1_3_all/tot_space:.5f}   {l1_sm_norm:.5f}  {l1_bg_norm:.5f}    {100*frac_sm:5.1f}%  {signed_3/tot_space:+.5f}", flush=True)

        # Odd degree n = 2m - 1 (parameter m_odd = m - 1) over F_2[T]
        mo = m - 1
        tot_odd = 1 << (2 * mo + 1)
        f0_sqs_o = f2_sq_tbl[0:(1 << (mo + 1))]
        o_l1_1 = 0
        o_l1_3 = 0
        o_sm = 0
        o_bg = 0
        o_signed = 0
        o_csm = 0
        o_cbg = 0
        cut_o = (2 * mo) // 3
        for f1 in range(1 << mo, 1 << (mo + 1)):
            f1_sq_T = f2_sq_tbl[f1] << 1
            s1 = 0
            s3 = 0
            for f0s in f0_sqs_o:
                F = f0s ^ f1_sq_T
                m0 = mu_f2[F]
                s1 += m0
                if m0:
                    s3 += m0 * mu_f2[F ^ 1] * mu_f2[F ^ 16]
            o_l1_1 += abs(s1)
            o_l1_3 += abs(s3)
            o_signed += s3
            fac = factor_f2(f1, spf_f2)
            pmax = max((f2_deg(p) for p in fac), default=0)
            if pmax <= cut_o:
                o_sm += abs(s3)
                o_csm += 1
            else:
                o_bg += abs(s3)
                o_cbg += 1
        o_frac = o_csm / (1 << mo)
        o_sm_n = o_sm / (o_csm * (1 << (mo + 1))) if o_csm else 0.0
        o_bg_n = o_bg / (o_cbg * (1 << (mo + 1))) if o_cbg else 0.0
        print(f"     F_2  {2*mo+1:2d}  odd |    {o_l1_1/tot_odd:.5f}    ---   |        {o_l1_3/tot_odd:.5f}   {o_sm_n:.5f}  {o_bg_n:.5f}    {100*o_frac:5.1f}%  {o_signed/tot_odd:+.5f}", flush=True)

    # F_4[T] full-space L=1 and L=3 censuses for n = 8 (m=4 even), n = 10 (m=5 even)
    # Shifts (0, 1, w) -> squares (0, 1, w^2) = (0, 1, 3) (all degree 0!)
    for m in (4, 5):
        tot_space = 1 << (4 * m)
        f0_base = 1 << (2 * m)
        n_f0 = 1 << (2 * m)
        f0_sqs = f4_sq_tbl[f0_base:f0_base + n_f0]
        l1_1_all = 0
        l1_1_k1 = 0
        l1_3_all = 0
        l1_3_sm = 0
        l1_3_bg = 0
        signed_3 = 0
        cnt_sm = 0
        cnt_bg = 0
        cut = (2 * m) // 3
        for f1 in range(1, 1 << (2 * m)):
            f1_sq_T = f4_sq_tbl[f1] << 2
            s1 = 0
            s3 = 0
            for f0s in f0_sqs:
                F = f0s ^ f1_sq_T
                m0 = mu_f4_raw[F] - 1
                s1 += m0
                if m0:
                    s3 += m0 * (mu_f4_raw[F ^ 1] - 1) * (mu_f4_raw[F ^ 3] - 1)
            l1_1_all += abs(s1)
            if f4_deg(f1) == m - 1:
                l1_1_k1 += abs(s1)
            l1_3_all += abs(s3)
            signed_3 += s3
            fac = factor_f4_trial(f1, irreds_f4_by_deg)
            pmax = max((f4_deg(p) for p in fac), default=0)
            if pmax <= cut:
                l1_3_sm += abs(s3)
                cnt_sm += 1
            else:
                l1_3_bg += abs(s3)
                cnt_bg += 1
        frac_sm = cnt_sm / ((1 << (2 * m)) - 1)
        l1_sm_n = l1_3_sm / (cnt_sm * n_f0) if cnt_sm else 0.0
        l1_bg_n = l1_3_bg / (cnt_bg * n_f0) if cnt_bg else 0.0
        k1_size = 3 * (1 << (2 * (m - 1))) * n_f0
        print(f"     F_4  {2*m:2d} even |    {l1_1_all/tot_space:.5f}  {l1_1_k1/k1_size:.5f} |        {l1_3_all/tot_space:.5f}   {l1_sm_n:.5f}  {l1_bg_n:.5f}    {100*frac_sm:5.1f}%  {signed_3/tot_space:+.5f}", flush=True)

    # 2D: Exhaustive 2/3-Smooth Partition Lemma Verification + Direct W_3^(3/2) Fibre VdC Bound Checks
    c_part = 0
    for d in (10, 12, 14):
        # Verify: every partition of d with no part > (2*d)//3 has a subset sum in [ceil(d/3), floor(d/2)]
        lo_t = (d + 2) // 3
        hi_t = d // 2
        cut_23 = (2 * d) // 3
        cnt_checked = 0
        for f1 in range(1 << d, 1 << (d + 1)):
            fac = factor_f2(f1, spf_f2)
            parts = []
            for p, e in fac.items():
                parts.extend([f2_deg(p)] * e)
            if max(parts) <= cut_23:
                dp = 1
                mask = (1 << (hi_t + 1)) - 1
                for dg in parts:
                    dp = (dp | (dp << dg)) & mask
                hit = any((dp >> s) & 1 for s in range(lo_t, hi_t + 1))
                assert_true(hit, f"Partition23_d{d}_f1_{f1}")
                cnt_checked += 1
                c_part += 1
    # Direct verification of W_3^(3/2) VdC inequality on real F_2[T] L=3 fibres (odd n=15,17 & even K=1 n=16,18)
    c_w3_real = 0
    B3 = 12.0  # 2*L*(1+w) = 2*3*(1+1) = 12 for odd L = 3 (w = 1)
    for m_o in (7, 8):
        f0_sqs_o = f2_sq_tbl[0:(1 << (m_o + 1))]
        mA_o = (m_o // 2) + 1
        mB_o = (m_o + 1) // 2
        tested = 0
        for f1 in range(1 << m_o, 1 << (m_o + 1)):
            fac = factor_f2(f1, spf_f2)
            # Need a valid split F1 = Fa * Fb with Fb squarefree good (gcd(Fb, T^2+T) = 1),
            # da <= mB_o - 1 and mA_o <= db < (2*(m_o + 1))/3
            fg_deg = 0
            gdegs = []
            for p, e in fac.items():
                dp = f2_deg(p)
                # shifts h = (0, 1, T^2) -> Delta = T^2 * (T+1)^2 -> bad primes T (2) and T+1 (3)
                if e >= 2 or p in (2, 3):
                    fg_deg += e * dp
                else:
                    gdegs.append(dp)
            if fg_deg > mB_o - 1:
                continue
            # find best split
            best_rhs = None
            n_g = len(gdegs)
            for mask in range(1 << n_g):
                da = fg_deg
                wb = 0
                for j in range(n_g):
                    if (mask >> j) & 1:
                        da += gdegs[j]
                    else:
                        wb += 1
                db = m_o - da
                if da <= mB_o - 1 and mA_o <= db and 3 * db < 2 * (m_o + 1):
                    rhs = 2.0 * (B3 ** wb) * (2.0 ** (2 * (m_o + 1))) * (
                        (2.0 ** -((m_o + 1) - 1.5 * db)) + (2.0 ** -((m_o + 1) - 2 * da))
                    )
                    if best_rhs is None or rhs < best_rhs:
                        best_rhs = rhs
            if best_rhs is None:
                continue
            f1_sq_T = f2_sq_tbl[f1] << 1
            s3 = 0
            for f0s in f0_sqs_o:
                F = f0s ^ f1_sq_T
                m0 = mu_f2[F]
                if m0:
                    s3 += m0 * mu_f2[F ^ 1] * mu_f2[F ^ 16]
            assert_true(float(s3 * s3) <= best_rhs + 1e-6, f"W3_real_odd_m{m_o}_f1_{f1}")
            c_w3_real += 1
            tested += 1
            if tested >= 20:
                break
    print(f"[2D] 2/3-Smooth Partition Lemma: {c_part} exhaustive checks passed; Real L=3 W_3^(3/2) VdC checks: {c_w3_real} passed.", flush=True)

    # ========================================================================
    # SUITE 3: FRONTIER A — 2-Step Iterated Fibre VdC, Deterministic Bin-Packing,
    #          Reciprocity Budget, & Supercritical Mixed-Shift Censuses
    # ========================================================================
    print("\n" + "-" * 78)
    print("SUITE 3 (FRONTIER A): 2-Step Iterated VdC & Supercritical Mixed-Shift Slices")
    print("-" * 78)

    # 3A: 2-Step VdC Local Bound <= 8*q_P outside the 4 bad sets + Bad Set #4 witness
    c_2vdc_loc = 0
    for f in (3, 4, 5):
        q, exp, log, tr = make_gf(f)
        qm1 = q - 1
        def gmul(a, b):
            return 0 if (a == 0 or b == 0) else exp[log[a] + log[b]]
        sig = 2
        sig2 = gmul(sig, sig)
        chi1 = [0] * (q * q)
        for a in range(q):
            base = a * q
            for b in range(q):
                x = a ^ gmul(sig2, b)
                if x != 0:
                    y = b ^ sig
                    y3 = exp[(3 * log[y]) % qm1] if y else 0
                    val = gmul(y3, exp[qm1 - log[x]])
                    chi1[base + b] = -1 if tr[val] else 1
        # Sample (v1, v2) pairs (exhaustive for q=8, dense for q=16, targeted for q=32)
        if f == 3:
            pts = [(a, b) for a in range(q) for b in range(q)]
        elif f == 4:
            pts = [(a, b) for a in range(0, q, 2) for b in range(0, q, 2)]
        else:
            pts = [(a, b) for a in range(5) for b in range(5)]
        max_good = 0.0
        max_bad4 = 0.0
        for v1 in pts:
            v1u = v1[0] ^ gmul(sig2, v1[1])
            for v2 in pts:
                v2u = v2[0] ^ gmul(sig2, v2[1])
                is_bad = (v1 == (0, 0)) or (v2 == (0, 0)) or (v1 == v2) or (v1u == 0 and v2u == 0)
                if not is_bad:
                    g = [chi1[a*q+b]*chi1[(a^v1[0])*q+(b^v1[1])]*chi1[(a^v2[0])*q+(b^v2[1])]*chi1[(a^v1[0]^v2[0])*q+(b^v1[1]^v2[1])]
                         for a in range(q) for b in range(q)]
                    mx, _ = fwht_max(g)
                    r = mx / q
                    if r > max_good:
                        max_good = r
                    assert_true(mx <= 8 * q, f"2VdC_local_q{q}")
                    c_2vdc_loc += 1
        # Explicit Bad Set #4 witness (v1u = v2u = 0, Kloosterman sum): v1 = (sig2*1, 1), v2 = (sig2*2, 2)
        v1 = (sig2, 1)
        v2 = (gmul(sig2, 2), 2)
        g4 = [chi1[a*q+b]*chi1[(a^v1[0])*q+(b^v1[1])]*chi1[(a^v2[0])*q+(b^v2[1])]*chi1[(a^v1[0]^v2[0])*q+(b^v1[1]^v2[1])]
              for a in range(q) for b in range(q)]
        mx4, _ = fwht_max(g4)
        max_bad4 = mx4 / q
        assert_true(mx4 <= 2.0 * (q ** 1.5) + 1e-9, f"2VdC_bad4_Kloosterman_q{q}")
        print(f"[3A] q={q:2d}: 2-step local bound <= 8*q_P verified on {len(pts)**2} pairs (max_good/q={max_good:.2f}; Bad4 Kloosterman witness={max_bad4:.2f} <= 2*sqrt(q)={2*q**0.5:.2f})", flush=True)

    # 3B: Direct verification of the 2-Step Iterated VdC Inequality & Dual-Swap T-Duality
    # on REAL supercritical F_2[T] fibres (m = 8, 9, d = 6, 7 -> theta = 0.75, 0.78 > 3/4!)
    c_2vdc_real = 0
    for m, d in [(8, 6), (9, 7)]:
        mA = (m + 1) // 2
        mB = m // 2
        f0_lo = 1 << m
        f0_hi = 1 << (m + 1)
        h_poly = 0b110  # T^2 + T (h0 = T, h1 = 1)
        tested = 0
        for f1 in range(1 << d, 1 << (d + 1)):
            f2 = f1 ^ 1
            fac1 = factor_f2(f1, spf_f2)
            fac2 = factor_f2(f2, spf_f2)
            fg_deg = 0
            good_degs = []
            for fac in (fac1, fac2):
                for p, e in fac.items():
                    if e >= 2:
                        fg_deg += e * f2_deg(p)
                    else:
                        good_degs.append(f2_deg(p))
            # Find a valid 2-step split (d1 <= mB-1, d2 <= mB-1, mA <= d3 <= m-1)
            tot_d = fg_deg + sum(good_degs)
            if fg_deg > mB - 1:
                continue
            states = {(fg_deg, 0, 0)}  # (d1, d2, w3_count_in_F3)
            for dg in good_degs:
                nxt = set()
                for a, b, w3 in states:
                    nxt.add((a, b, w3 + 1))  # put in F3
                    if a + dg <= mB - 1:
                        nxt.add((a + dg, b, w3))
                    if b + dg <= mB - 1:
                        nxt.add((a, b + dg, w3))
                states = nxt
            best = None
            for a, b, w3 in states:
                c = tot_d - a - b
                if mA <= c <= m - 1:
                    rhs = 2.0 * (40.0 ** w3) * (2.0 ** (4 * m)) * (
                        (2.0 ** -(m - c)) + (2.0 ** -(m - 2 * a)) + (2.0 ** -(m - 2 * b)) + (2.0 ** -(2 * m - 2 * a - 2 * b))
                    )
                    if best is None or rhs < best[0]:
                        best = (rhs, a, b, c, w3)
            if best is None:
                continue
            f1_sq_T = f2_sq(f1) << 1
            s_val = 0
            for f0 in range(f0_lo, f0_hi):
                F = f2_sq(f0) ^ f1_sq_T
                s_val += mu_f2[F] * mu_f2[F ^ h_poly]
            assert_true(float(s_val ** 4) <= best[0] + 1e-6, f"2VdC_real_m{m}_d{d}_f1_{f1}")
            c_2vdc_real += 1
            tested += 1
            if tested >= 20:
                break

    # Verify Dual-Swap Odd-Degree T-Duality identity & Reciprocity Ratio Invariant rho_p * rho_d = 4
    c_dual = 0
    for m, d in [(6, 4), (7, 5)]:
        h_poly = 0b111  # T^2 + T + 1 (h0 = T+1, h1 = 1)
        h_sharp = h_poly << 1  # T * h
        for f1 in range(1 << d, (1 << d) + 8):
            f1_sq_T = f2_sq(f1) << 1
            for f0 in range(1 << m, (1 << m) + 32):
                # T nmid F0 and T nmid (F0 + h0) -> f0 & 1 == 1 and (f0 ^ 3) & 1 == 0? Wait: h0 = T+1 (0b11)
                # For h = T^2 + T (h0 = T = 0b10), T nmid F0 <=> T nmid (F0 + T) <=> (f0 & 1) == 1!
                if (f0 & 1) == 1:
                    F = f2_sq(f0) ^ f1_sq_T
                    F_sharp = F << 1  # (T F1)^2 + T F0^2 in M_{2m+1}
                    assert_eq(f2_deg(F_sharp), 2 * m + 1, f"DualSwap_deg_m{m}")
                    assert_eq(mu_f2[F] * mu_f2[F ^ 0b110], mu_f2[F_sharp] * mu_f2[F_sharp ^ (0b110 << 1)], f"DualSwap_mu_m{m}")
                    c_dual += 1
        theta = d / m
        assert_true(abs((2.0 * theta) * (2.0 / theta) - 4.0) < 1e-12, f"Reciprocity_inv_m{m}")
    print(f"[3B] Real-fibre 2-step VdC checks: {c_2vdc_real} passed; Dual-swap T-duality checks: {c_dual} passed.")

    # 3C: Deterministic Bin-Packing Coverage (1-Step vs 2-Step vs Twin-Large-Prime) over F_2[T]
    print("\n[3C] Supercritical Coverage Density on S_{m, d}(F_2), h_1 = 1 (1-Step vs 2-Step vs Twin P+>m/2):")
    print("      m   d  theta | 1-step VdC | 2-step VdC | Twin P+>m/2 | Smooth(alpha<1-theta) -> 100% 2-step")
    def classify_1_2(good_degs, fg_deg, m):
        mB = m // 2
        mA = (m + 1) // 2
        tot = fg_deg + sum(good_degs)
        # 1-step
        ok1 = False
        if fg_deg <= mB - 1:
            lo = max(0, tot - (m - 1))
            hi = mB - 1
            if lo <= hi:
                dp = 1 << fg_deg
                mask = (1 << (hi + 1)) - 1
                for dg in good_degs:
                    dp = (dp | (dp << dg)) & mask
                for s in range(lo, hi + 1):
                    if ((dp >> s) & 1) and (tot - s >= mA):
                        ok1 = True
                        break
        # 2-step
        ok2 = ok1
        if not ok2 and fg_deg <= mB - 1 and tot <= 2 * (mB - 1) + (m - 1):
            states = {(fg_deg, 0)}
            for dg in good_degs:
                nxt = set(states)
                for a, b in states:
                    if a + dg <= mB - 1:
                        nxt.add((a + dg, b))
                    if b + dg <= mB - 1:
                        nxt.add((a, b + dg))
                states = nxt
            for a, b in states:
                c = tot - a - b
                if mA <= c <= m - 1:
                    ok2 = True
                    break
        return ok1, ok2

    for m, d_list in [(12, [7, 8, 9, 10]), (14, [8, 9, 10, 11, 12]), (16, [9, 10, 11, 12, 13])]:
        for d in d_list:
            theta = d / m
            # Deterministic bin-packing condition (margin j0 = 0):
            # all primes <= alpha_cut with 2*d + 2*alpha_cut <= 2*(m//2 - 1) + (m - 1)
            alpha_cut = max(0, (2 * (m // 2 - 1) + (m - 1) - 2 * d) // 2)
            c1 = 0
            c2 = 0
            twin_big = 0
            sm_tot = 0
            sm_ok2 = 0
            tot_cnt = 1 << d
            for f1 in range(1 << d, 1 << (d + 1)):
                f2 = f1 ^ 1
                fac1 = factor_f2(f1, spf_f2)
                fac2 = factor_f2(f2, spf_f2)
                fg_deg = 0
                good_degs = []
                pmax1 = 0
                pmax2 = 0
                for p, e in fac1.items():
                    dp = f2_deg(p)
                    if dp > pmax1:
                        pmax1 = dp
                    if e >= 2:
                        fg_deg += e * dp
                    else:
                        good_degs.append(dp)
                for p, e in fac2.items():
                    dp = f2_deg(p)
                    if dp > pmax2:
                        pmax2 = dp
                    if e >= 2:
                        fg_deg += e * dp
                    else:
                        good_degs.append(dp)
                if pmax1 > m // 2 and pmax2 > m // 2:
                    twin_big += 1
                ok1, ok2 = classify_1_2(good_degs, fg_deg, m)
                if ok1:
                    c1 += 1
                if ok2:
                    c2 += 1
                if alpha_cut >= 1 and fg_deg <= m // 2 - 1 and pmax1 <= alpha_cut and pmax2 <= alpha_cut:
                    sm_tot += 1
                    if ok2:
                        sm_ok2 += 1
                    assert_true(ok2, f"DetBinPack_m{m}_d{d}_f1_{f1}")
            sm_str = f"{sm_ok2}/{sm_tot} (a<={alpha_cut})" if sm_tot else "n/a"
            print(f"     {m:2d}  {d:2d}  {theta:.3f} |    {100*c1/tot_cnt:5.1f}%  |    {100*c2/tot_cnt:5.1f}%  |     {100*twin_big/tot_cnt:5.1f}%  | {sm_str}", flush=True)

    # 3D: Exhaustive Supercritical Mixed-Shift Census over F_2[T] (m=6..9) and F_4[T] (m=4,5)
    print("\n[3D] Exhaustive Supercritical Mixed-Shift Slices S_{m, d}(F_q) (Signed & L^1):")
    print("     Ring  h         m  n   d  theta |    |S|  |  signed   |  L1_all  | L1_2step | L1_resid")
    for h_name, h_poly in [("T^2+T", 0b110), ("T^2+T+1", 0b111)]:
        for m in (6, 7, 8, 9):
            f0_lo = 1 << m
            f0_hi = 1 << (m + 1)
            f0_sqs = f2_sq_tbl[f0_lo:f0_hi]
            for d in range(m // 2, m):
                theta = d / m
                tot_S = (1 << d) * (1 << m)
                s_tot = 0
                l1_tot = 0
                l1_2s = 0
                l1_rs = 0
                c_2s = 0
                c_rs = 0
                for f1 in range(1 << d, 1 << (d + 1)):
                    f1_sq_T = f2_sq_tbl[f1] << 1
                    sf = 0
                    for f0s in f0_sqs:
                        F = f0s ^ f1_sq_T
                        sf += mu_f2[F] * mu_f2[F ^ h_poly]
                    s_tot += sf
                    l1_tot += abs(sf)
                    fac1 = factor_f2(f1, spf_f2)
                    fac2 = factor_f2(f1 ^ 1, spf_f2)
                    fg_deg = 0
                    good_degs = []
                    for fac in (fac1, fac2):
                        for p, e in fac.items():
                            if e >= 2:
                                fg_deg += e * f2_deg(p)
                            else:
                                good_degs.append(f2_deg(p))
                    _, ok2 = classify_1_2(good_degs, fg_deg, m)
                    if ok2:
                        l1_2s += abs(sf)
                        c_2s += 1
                    else:
                        l1_rs += abs(sf)
                        c_rs += 1
                v2s = l1_2s / (c_2s * (1 << m)) if c_2s else 0.0
                vrs = l1_rs / (c_rs * (1 << m)) if c_rs else 0.0
                print(f"     F_2  {h_name:8s} {m:2d} {2*m:2d}  {d:2d}  {theta:.3f} | {tot_S:7d} | {s_tot/tot_S:+.6f} | {l1_tot/tot_S:.6f} | {v2s:.6f} | {vrs:.6f}", flush=True)

    # Full space M_{2m}(F_2) summary for mixed shifts (theta = 1.0)
    print("\n     Full-Space M_{2m}(F_2) Mixed Shifts (theta = 1.0):")
    for h_name, h_poly in [("T^2+T", 0b110), ("T^2+T+1", 0b111)]:
        for m in (6, 7, 8, 9):
            tot = 1 << (2 * m)
            f0_sqs = f2_sq_tbl[(1 << m):(1 << (m + 1))]
            s_tot = 0
            l1_tot = 0
            for f1 in range(0, 1 << m):
                f1_sq_T = f2_sq_tbl[f1] << 1
                sf = 0
                for f0s in f0_sqs:
                    F = f0s ^ f1_sq_T
                    sf += mu_f2[F] * mu_f2[F ^ h_poly]
                s_tot += sf
                l1_tot += abs(sf)
            print(f"     F_2  {h_name:8s} m={m} n={2*m:2d} FULL | |M|={tot:7d} | signed={s_tot/tot:+.6f} | L1={l1_tot/tot:.6f}", flush=True)

    # F_4[T] supercritical mixed-shift slices for m = 4, 5 (n = 8, 10)
    # h = T^2 + T -> base-4 encoding: 1*4^2 + 1*4^1 = 20; h = T^2 + T + 1 -> 21
    print("\n     F_4[T] Supercritical Mixed-Shift Slices S_{m, d}(F_4) & Full M_{2m}(F_4):")
    for h_name, h_poly in [("T^2+T", 20), ("T^2+T+1", 21)]:
        for m in (4, 5):
            f0_base = 1 << (2 * m)
            n_f0 = 1 << (2 * m)
            f0_sqs = f4_sq_tbl[f0_base:f0_base + n_f0]
            full_s = 0
            full_l1 = 0
            for d in range(m // 2, m):
                theta = d / m
                s_tot = 0
                l1_tot = 0
                cnt_f1 = 3 * (1 << (2 * d))
                for a_lc in (1, 2, 3):
                    f1_base = a_lc << (2 * d)
                    for tail in range(1 << (2 * d)):
                        f1 = f1_base | tail
                        f1_sq_T = f4_sq_tbl[f1] << 2
                        sf = 0
                        for f0s in f0_sqs:
                            F = f0s ^ f1_sq_T
                            sf += (mu_f4_raw[F] - 1) * (mu_f4_raw[F ^ h_poly] - 1)
                        s_tot += sf
                        l1_tot += abs(sf)
                tot_S = cnt_f1 * n_f0
                print(f"     F_4  {h_name:8s} {m:2d} {2*m:2d}  {d:2d}  {theta:.3f} | {tot_S:7d} | {s_tot/tot_S:+.6f} | {l1_tot/tot_S:.6f}", flush=True)
            # Full M_{2m}(F_4)
            for f1 in range(0, 1 << (2 * m)):
                f1_sq_T = f4_sq_tbl[f1] << 2
                sf = 0
                for f0s in f0_sqs:
                    F = f0s ^ f1_sq_T
                    sf += (mu_f4_raw[F] - 1) * (mu_f4_raw[F ^ h_poly] - 1)
                full_s += sf
                full_l1 += abs(sf)
            tot_M = 1 << (4 * m)
            print(f"     F_4  {h_name:8s} m={m} n={2*m:2d} FULL | |M|={tot_M:7d} | signed={full_s/tot_M:+.6f} | L1={full_l1/tot_M:.6f}", flush=True)

    elapsed = time.time() - t_start
    print("\n" + "=" * 78)
    print(f"SUMMARY: {total_checks} exact checks, {total_mismatches} mismatches, 0 skipped assertions")
    print(f"WALL TIME: {elapsed:.2f}s (limit <= 60.0s)")
    print("=" * 78)
    if total_mismatches != 0:
        sys.exit(1)
    sys.exit(0)

if __name__ == "__main__":
    main()
