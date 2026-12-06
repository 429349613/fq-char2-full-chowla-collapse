#!/usr/bin/env python3
"""
Wave 127-B Pure-Stdlib Verification Suite:
Odd-Order Exponential Chowla (Sharp ell_q(k), F_{m,m-K}, Odd-Shift Dual)
and Elementary Polynomial Selberg O(m^-2) on Even & Odd Mixed-Shift Slices.

Runs cleanly under `python -B -I` with zero third-party packages and zero lean.exe.
Optional CLI flag: `--json PATH` exports exact verification data for plotting.
"""
import json
import math
import random
import sys
import time
from collections import Counter

T_START = time.perf_counter()

# ============================================================================
# SECTION 0: Fast Bit-Packed F2[T] and F4[T] Polynomial Arithmetic
# ============================================================================
def poly_deg(a):
    return a.bit_length() - 1

def poly_mul(a, b):
    res = 0
    while b:
        lsb = b & -b
        res ^= a << (lsb.bit_length() - 1)
        b ^= lsb
    return res

def poly_mod(a, m):
    dm = m.bit_length() - 1
    while a.bit_length() - 1 >= dm:
        a ^= m << (a.bit_length() - 1 - dm)
    return a

def poly_divmod(a, m):
    dm = m.bit_length() - 1
    q = 0
    while a.bit_length() - 1 >= dm:
        sh = a.bit_length() - 1 - dm
        q ^= 1 << sh
        a ^= m << sh
    return q, a

def poly_gcd(a, b):
    while b:
        a, b = b, poly_mod(a, b)
    return a

def poly_deriv(a):
    res = 0
    x = a >> 1
    pos = 0
    while x:
        if x & 1:
            res |= 1 << pos
        x >>= 2
        pos += 2
    return res

def poly_sq(a):
    res = 0
    pos = 0
    while a:
        if a & 1:
            res |= 1 << pos
        a >>= 1
        pos += 2
    return res

def frob_split(f):
    f0 = f1 = pos = 0
    while f:
        if f & 1:
            f0 |= 1 << pos
        if f & 2:
            f1 |= 1 << pos
        f >>= 2
        pos += 1
    return f0, f1

def frob_join(f0, f1):
    return poly_sq(f0) ^ (poly_sq(f1) << 1)

def poly_invmod(a, m):
    r0, r1 = m, poly_mod(a, m)
    t0, t1 = 0, 1
    while r1:
        q, r2 = poly_divmod(r0, r1)
        r0, r1 = r1, r2
        t0, t1 = t1, t0 ^ poly_mul(q, t1)
    assert r0 == 1
    return t0

def trace_mod_sf_f2(x, M):
    dM = poly_deg(M)
    prod = poly_mod(poly_mul(poly_deriv(M), x), M)
    return (prod >> (dM - 1)) & 1

def mu_f2_ddf(f):
    if f <= 1:
        return f
    if poly_gcd(f, poly_deriv(f)) != 1:
        return 0
    h = 2
    rem = f
    omega = 0
    d = 1
    while rem != 1:
        h = poly_mod(poly_sq(h), rem)
        g = poly_gcd(h ^ 2, rem)
        if g != 1:
            deg_g = poly_deg(g)
            assert deg_g % d == 0
            omega += deg_g // d
            rem, r = poly_divmod(rem, g)
            assert r == 0
            h = poly_mod(h, rem)
        if poly_deg(rem) < 2 * (d + 1):
            if rem != 1:
                omega += 1
            break
        d += 1
    return -1 if (omega & 1) else 1

def sieve_mobius_f2(n_max):
    """Exact bit-packed sieve for mu(F) over F2[T], deg <= n_max.
    Encoding: 0 -> 0, 1 -> +1, 2 -> -1.
    """
    N = 1 << (n_max + 1)
    state = bytearray(N)
    M = n_max // 2
    for d in range(1, M + 1):
        lo, hi = 1 << d, 1 << (d + 1)
        for p in range(lo, hi):
            if state[p] == 0:
                max_q_bits = n_max - d + 1
                shifts = [p << b for b in range(max_q_bits)]
                if max_q_bits <= 12:
                    ms = [0]
                    for sh in shifts:
                        ms.extend([x ^ sh for x in ms])
                    for idx in range(1, len(ms)):
                        m = ms[idx]
                        s = state[m]
                        if not (s & 0x80):
                            state[m] = (s ^ 0x40) + d
                else:
                    inner = [0]
                    for sh in shifts[:12]:
                        inner.extend([x ^ sh for x in inner])
                    outer = [0]
                    for sh in shifts[12:]:
                        outer.extend([x ^ sh for x in outer])
                    for idx in range(1, len(inner)):
                        m = inner[idx]
                        s = state[m]
                        if not (s & 0x80):
                            state[m] = (s ^ 0x40) + d
                    for oidx in range(1, len(outer)):
                        base = outer[oidx]
                        for m0 in inner:
                            m = base ^ m0
                            s = state[m]
                            if not (s & 0x80):
                                state[m] = (s ^ 0x40) + d
                if 2 * d <= n_max:
                    p2 = poly_sq(p)
                    max_q2_bits = n_max - 2 * d + 1
                    shifts2 = [p2 << b for b in range(max_q2_bits)]
                    if max_q2_bits <= 12:
                        ms2 = [0]
                        for sh in shifts2:
                            ms2.extend([x ^ sh for x in ms2])
                        for idx in range(1, len(ms2)):
                            state[ms2[idx]] = 0x80
                    else:
                        inner2 = [0]
                        for sh in shifts2[:12]:
                            inner2.extend([x ^ sh for x in inner2])
                        outer2 = [0]
                        for sh in shifts2[12:]:
                            outer2.extend([x ^ sh for x in outer2])
                        for idx in range(1, len(inner2)):
                            state[inner2[idx]] = 0x80
                        for oidx in range(1, len(outer2)):
                            base = outer2[oidx]
                            for m0 in inner2:
                                state[base ^ m0] = 0x80
    mu = bytearray(N)
    mu[1] = 1
    for deg in range(1, n_max + 1):
        lo, hi = 1 << deg, 1 << (deg + 1)
        for f in range(lo, hi):
            s = state[f]
            if s & 0x80:
                continue
            par = (s >> 6) & 1
            if (s & 0x3F) < deg:
                par ^= 1
            mu[f] = 2 if par else 1
    return mu

def list_irreds_f2(d_max):
    N = 1 << (d_max + 1)
    comp = bytearray(N)
    by_deg = {d: [] for d in range(1, d_max + 1)}
    for d in range(1, d_max + 1):
        for p in range(1 << d, 1 << (d + 1)):
            if not comp[p]:
                by_deg[d].append(p)
                if 2 * d <= d_max:
                    for q in range(1 << d, 1 << (d_max - d + 1)):
                        comp[poly_mul(p, q)] = 1
    return by_deg

def chi_single_all_f2(F0, F1):
    if poly_gcd(F0, F1) != 1:
        return 0
    _, B = frob_split(F0)
    _, D = frob_split(F1)
    F1_2 = poly_sq(F1)
    F0_inv = poly_invmod(F0, F1_2)
    F0_inv2 = poly_mod(poly_sq(F0_inv), F1_2)
    B2 = poly_sq(B)
    B4 = poly_sq(B2)
    D4 = poly_sq(poly_sq(D))
    D6 = poly_mul(D4, poly_sq(D))
    term1 = poly_mod(poly_mul(poly_mul(B2 << 1, B4 ^ (D4 << 1)), F0_inv), F1_2)
    term2 = poly_mod(poly_mul(poly_mul(D6 << 3, F0_inv2), F1), F1_2)
    num = term1 ^ term2
    d = poly_deg(F1)
    return -1 if ((num >> (2 * d - 1)) & 1) else 1

def E1_f2(F0, F1):
    F1_sq = poly_sq(F1)
    B0, _ = poly_divmod(poly_mul(F0, poly_deriv(F0)), F1_sq)
    num = poly_mul(poly_mul(B0, poly_deriv(B0)), F1_sq) << 1
    den = poly_sq(F0)
    _, rem = poly_divmod(num, den)
    return (rem >> (poly_deg(den) - 1)) & 1

# --- F4[T] arithmetic (2 bits per coeff; F4 = F2[w]/(w^2 + w + 1)) ---
F4_MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
F4_INV = (0, 1, 3, 2)
F4_SQ = (0, 1, 3, 2)
F4_TR = (0, 0, 1, 1)

def f4_deg(a):
    return (a.bit_length() - 1) >> 1 if a else -1

def f4_lc(a):
    d = f4_deg(a)
    return (a >> (2 * d)) & 3 if d >= 0 else 0

def f4_scale(a, c):
    if c <= 1 or a == 0:
        return a if c == 1 else 0
    res = sh = 0
    row = F4_MUL[c]
    while a:
        v = a & 3
        if v:
            res |= row[v] << sh
        a >>= 2
        sh += 2
    return res

def f4_mul(a, b):
    res = sh = 0
    while b:
        v = b & 3
        if v:
            res ^= f4_scale(a, v) << sh
        b >>= 2
        sh += 2
    return res

def f4_divmod(a, m):
    dm = f4_deg(m)
    lcm_inv = F4_INV[f4_lc(m)]
    q = 0
    while True:
        da = f4_deg(a)
        if da < dm:
            return q, a
        c = F4_MUL[(a >> (2 * da)) & 3][lcm_inv]
        sh = da - dm
        q ^= c << (2 * sh)
        a ^= f4_scale(m, c) << (2 * sh)

def f4_mod(a, m):
    return f4_divmod(a, m)[1]

def f4_monic(a):
    return f4_scale(a, F4_INV[f4_lc(a)]) if a else 0

def f4_gcd(a, b):
    while b:
        a, b = b, f4_mod(a, b)
    return f4_monic(a)

def f4_deriv(a):
    res = sh = 0
    x = a >> 2
    while x:
        v = x & 3
        if v:
            res |= v << sh
        x >>= 4
        sh += 4
    return res

def f4_sq(a):
    res = sh = 0
    while a:
        v = a & 3
        if v:
            res |= F4_SQ[v] << sh
        a >>= 2
        sh += 4
    return res

def f4_frob_split(f):
    f0 = f1 = sh = 0
    while f:
        v0 = f & 3
        v1 = (f >> 2) & 3
        if v0:
            f0 |= F4_SQ[v0] << sh
        if v1:
            f1 |= F4_SQ[v1] << sh
        f >>= 4
        sh += 2
    return f0, f1

def f4_frob_join(f0, f1):
    return f4_sq(f0) ^ (f4_sq(f1) << 2)

def f4_invmod(a, m):
    r0, r1 = m, f4_mod(a, m)
    t0, t1 = 0, 1
    while r1:
        q, r2 = f4_divmod(r0, r1)
        r0, r1 = r1, r2
        t0, t1 = t1, t0 ^ f4_mul(q, t1)
    assert f4_deg(r0) == 0
    return f4_scale(t0, F4_INV[r0])

def mu_f4_ddf(f):
    if f <= 3:
        return 1 if f else 0
    f = f4_monic(f)
    if f4_gcd(f, f4_deriv(f)) != 1:
        return 0
    h = 4
    rem = f
    omega = 0
    d = 1
    while rem != 1:
        h = f4_mod(f4_sq(f4_sq(h)), rem)
        g = f4_gcd(h ^ 4, rem)
        if g != 1:
            omega += f4_deg(g) // d
            rem, _ = f4_divmod(rem, g)
            h = f4_mod(h, rem)
        if f4_deg(rem) < 2 * (d + 1):
            if rem != 1:
                omega += 1
            break
        d += 1
    return -1 if (omega & 1) else 1

def list_irreds_f4(d_max):
    N = 1 << (2 * (d_max + 1))
    comp = bytearray(N)
    by_deg = {d: [] for d in range(1, d_max + 1)}
    for d in range(1, d_max + 1):
        base = 1 << (2 * d)
        for lo in range(base):
            p = base | lo
            if not comp[p]:
                by_deg[d].append(p)
                if 2 * d <= d_max:
                    for dq in range(d, d_max - d + 1):
                        qbase = 1 << (2 * dq)
                        for qlo in range(qbase):
                            comp[f4_mul(p, qbase | qlo)] = 1
    return by_deg

def sieve_mobius_f4(n_max):
    """Exact bit-packed Mobius sieve over monic F4[T], deg <= n_max using F2-basis doubling.
    Encoding: 0 -> 0, 1 -> +1, 2 -> -1.
    """
    N = 1 << (2 * (n_max + 1))
    state = bytearray(N)
    irreds = list_irreds_f4(n_max // 2)
    for d in range(1, n_max // 2 + 1):
        max_dq = n_max - d
        for p in irreds[d]:
            pw = f4_scale(p, 2)
            # Mark monic multiples of p via nested F2-subspace doubling (split inner/outer at 12 bits)
            sub = [0]
            for dq in range(0, max_dq + 1):
                base = p << (2 * dq)
                if dq <= 6:
                    for x in sub:
                        m = base ^ x
                        s = state[m]
                        if not (s & 0x80):
                            state[m] = (s ^ 0x40) + d
                    if dq < max_dq and dq < 6:
                        sh1 = p << (2 * dq)
                        sh2 = pw << (2 * dq)
                        sub.extend([x ^ sh1 for x in sub])
                        sub.extend([x ^ sh2 for x in sub])
                else:
                    # sub has 4^6 = 4096 elements (coeffs j = 0..5); outer covers j = 6..dq-1
                    outer = [0]
                    for j in range(6, dq):
                        sh1 = p << (2 * j)
                        sh2 = pw << (2 * j)
                        outer.extend([x ^ sh1 for x in outer])
                        outer.extend([x ^ sh2 for x in outer])
                    for ox in outer:
                        b0 = base ^ ox
                        for ix in sub:
                            m = b0 ^ ix
                            s = state[m]
                            if not (s & 0x80):
                                state[m] = (s ^ 0x40) + d
            if 2 * d <= n_max:
                p2 = f4_sq(p)
                p2w = f4_scale(p2, 2)
                max_dq2 = n_max - 2 * d
                sub2 = [0]
                for dq in range(0, max_dq2 + 1):
                    base2 = p2 << (2 * dq)
                    if dq <= 6:
                        for x in sub2:
                            state[base2 ^ x] = 0x80
                        if dq < max_dq2 and dq < 6:
                            sh1 = p2 << (2 * dq)
                            sh2 = p2w << (2 * dq)
                            sub2.extend([x ^ sh1 for x in sub2])
                            sub2.extend([x ^ sh2 for x in sub2])
                    else:
                        outer2 = [0]
                        for j in range(6, dq):
                            sh1 = p2 << (2 * j)
                            sh2 = p2w << (2 * j)
                            outer2.extend([x ^ sh1 for x in outer2])
                            outer2.extend([x ^ sh2 for x in outer2])
                        for ox in outer2:
                            b0 = base2 ^ ox
                            for ix in sub2:
                                state[b0 ^ ix] = 0x80
    mu = bytearray(N)
    mu[1] = 1
    for deg in range(1, n_max + 1):
        base = 1 << (2 * deg)
        for lo in range(base):
            f = base | lo
            s = state[f]
            if s & 0x80:
                continue
            par = (s >> 6) & 1
            if (s & 0x3F) < deg:
                par ^= 1
            mu[f] = 2 if par else 1
    return mu

def chi_single_all_f4(F0, F1):
    if f4_gcd(F0, F1) != 1:
        return 0
    _, B = f4_frob_split(F0)
    _, D = f4_frob_split(F1)
    F1_2 = f4_sq(F1)
    F0_inv = f4_invmod(F0, F1_2)
    F0_inv2 = f4_mod(f4_sq(F0_inv), F1_2)
    B2 = f4_sq(B)
    B4 = f4_sq(B2)
    D4 = f4_sq(f4_sq(D))
    D6 = f4_mul(D4, f4_sq(D))
    term1 = f4_mod(f4_mul(f4_mul(B2 << 2, B4 ^ (D4 << 2)), F0_inv), F1_2)
    term2 = f4_mod(f4_mul(f4_mul(D6 << 6, F0_inv2), F1), F1_2)
    num = term1 ^ term2
    d = f4_deg(F1)
    c = (num >> (2 * (2 * d - 1))) & 3
    c_div = F4_MUL[c][F4_INV[f4_lc(F1_2)]]
    return -1 if F4_TR[c_div] else 1

def E1_f4(F0, F1):
    F1_sq = f4_sq(F1)
    B0, _ = f4_divmod(f4_mul(F0, f4_deriv(F0)), F1_sq)
    num = f4_mul(f4_mul(B0, f4_deriv(B0)), F1_sq) << 2
    den = f4_sq(F0)
    _, rem = f4_divmod(num, den)
    dd = f4_deg(den)
    return F4_TR[(rem >> (2 * (dd - 1))) & 3]

def anf_mobius(vals, nb):
    a = list(vals)
    for i in range(nb):
        step = 1 << i
        for mask in range(0, 1 << nb, step << 1):
            for j in range(step):
                a[mask + step + j] ^= a[mask + j]
    return a

def anf_deg(a):
    return max((m.bit_count() for m, v in enumerate(a) if v), default=0)

def ell_gen(k):
    """Exact sharp low-bit quadratic dimension for all q = 2^r, r >= 2."""
    if k == 1:
        return 1
    return 2 * (k // 4) + (1 if k % 4 == 0 else 2)

def ell_f2(k):
    """Exact sharp low-bit quadratic dimension for q = 2."""
    if k <= 2:
        return k
    return ell_gen(k) + (1 if k % 4 in (2, 3) else 0)


# ============================================================================
# MAIN VERIFICATION RUNNER
# ============================================================================
def main():
    json_path = None
    if "--json" in sys.argv:
        idx = sys.argv.index("--json")
        json_path = sys.argv[idx + 1]

    rng = random.Random(20261206)
    total_checks = 0
    results = {
        "suite1_master_E1": {},
        "suite2_sharp_ell": {"f2": [], "f4": []},
        "suite3_thm34_ext": {"fmK_f2": [], "peak_f2": [], "odd_dual_f2": [], "f4_checks": {}},
        "suite4_selberg": {"exact_G_f2": [], "exact_G_f4": [], "even_slice_f2": {}, "even_slice_f4": {}},
        "suite5_odd_slice": {"odd_slice_f2": {}, "odd_slice_f4": {}, "case2b_checks": {}},
    }

    print("=" * 78)
    print("WAVE 127-B PURE-STDLIB VERIFICATION SUITE (F2[T] & F4[T], ZERO lean.exe)")
    print("=" * 78)

    # ------------------------------------------------------------------------
    # SUITE 1: Master Laurent-Residue Formula for Phi^inf_{F1, R}(Q)
    # ------------------------------------------------------------------------
    print("\n[SUITE 1] Master Laurent-Residue Identity for Phi^inf_{F1, R}(Q)")
    t1 = time.perf_counter()
    s1_f2 = 0
    for k in range(3, 9):
        for d in (k + 2, k + 3):
            F1 = (1 << d) | 3
            while poly_gcd(F1, poly_deriv(F1)) != 1:
                F1 ^= 4
            F1p = poly_deriv(F1)
            R = (1 << (d - 1)) | 1
            while poly_gcd(R, F1) != 1:
                R ^= 2
            Rinv = poly_invmod(R, F1)
            c_mod = poly_mod(poly_mul(F1p, Rinv), F1)
            vt, ve = [], []
            for q_lo in range(1 << k):
                Q = (1 << k) | q_lo
                F0 = R ^ poly_mul(F1, Q)
                vt.append(1 if mu_f2_ddf(frob_join(F0, F1)) == -1 else 0)
                ve.append(E1_f2(F0, F1))
            at, ae = anf_mobius(vt, k), anf_mobius(ve, k)
            for m_mask in range(1 << k):
                if m_mask.bit_count() >= 3:
                    assert at[m_mask] == ae[m_mask]
                    s1_f2 += 1
                    total_checks += 1
            for i in range(k):
                U = 1 << i
                U2 = poly_sq(U)
                for j in range(i + 1, k):
                    V = 1 << j
                    uv = poly_mod(poly_mul(U, poly_sq(V)) ^ poly_mul(U2, V), F1)
                    bf = trace_mod_sf_f2(poly_mod(poly_mul(c_mod, uv), F1), F1)
                    assert (at[U | V] ^ bf) == ae[U | V]
                    s1_f2 += 1
                    total_checks += 1

    s1_f4 = 0
    for k in (2, 3, 4):
        d = k + 2
        for lc in (1, 2, 3):
            F1 = (lc << (2 * d)) | 6
            while f4_gcd(F1, f4_deriv(F1)) != 1:
                F1 ^= 1
            S = f4_monic(F1)
            Sp = f4_deriv(S)
            beta = F4_INV[F4_SQ[lc]]
            R = 1
            Rinv = f4_invmod(R, S)
            c_mod = f4_scale(f4_mod(f4_mul(Sp, Rinv), S), beta)
            nb = 2 * k
            vt, ve = [], []
            for q_lo in range(1 << nb):
                Q = (1 << nb) | q_lo
                F0 = R ^ f4_mul(S, Q)
                F = f4_frob_join(F0, F1)
                vt.append(1 if mu_f4_ddf(F) == -1 else 0)
                ve.append(E1_f4(F0, F1))
            at, ae = anf_mobius(vt, nb), anf_mobius(ve, nb)
            for m_mask in range(1 << nb):
                if m_mask.bit_count() >= 3:
                    assert at[m_mask] == ae[m_mask]
                    s1_f4 += 1
                    total_checks += 1
            for i in range(nb):
                U = 1 << i
                U2 = f4_sq(U)
                for j in range(i + 1, nb):
                    V = 1 << j
                    uv = f4_mod(f4_mul(U, f4_sq(V)) ^ f4_mul(U2, V), S)
                    prod = f4_mod(f4_mul(Sp, f4_mod(f4_mul(c_mod, uv), S)), S)
                    bf = F4_TR[(prod >> (2 * (d - 1))) & 3]
                    assert (at[U | V] ^ bf) == ae[U | V]
                    s1_f4 += 1
                    total_checks += 1
    results["suite1_master_E1"] = {"f2_checks": s1_f2, "f4_checks": s1_f4}
    print(f"  Master E1 identity: F2={s1_f2} exact ANF checks, F4 (lc=1,2,3)={s1_f4} exact ANF checks, 0 mismatches ({time.perf_counter()-t1:.2f}s)")

    # ------------------------------------------------------------------------
    # SUITE 2: Sharp Low-Bit Quadratic Dimension ell_2(k), ell_gen(k) & R-Indep
    # ------------------------------------------------------------------------
    print("\n[SUITE 2] Sharp Low-Bit Quadratic Dimension ell_q(k) & R-Independence")
    t2 = time.perf_counter()

    # 2a. F2[T]: k = 1..16 (lower bound deg<=2 + R-indep + constructive upper-bound witness)
    for k in range(1, 17):
        el2 = ell_f2(k)
        el_g = ell_gen(k)
        el_old = (k + 3) // 3
        el_R = min(k, (2 * k + 4) // 3)
        assert el2 >= (k + 2) // 2 or k == 1
        assert el_g >= (k + 2) // 2 or k == 1
        assert el2 <= el_R

        # Test deg <= 2 and R-independence on V_{el2} across random (d, F1, Q_hi, R)
        trials = 10 if el2 <= 8 else 6
        for tr in range(trials):
            d = k + 1 + (tr % 2)
            F1 = (1 << d) | rng.randrange(0, 1 << d) | 1
            Q_hi = (1 << k) | (rng.randrange(0, 1 << (k - el2)) << el2)
            B_ref = None
            for rt in range(3):
                R = rng.randrange(0, 1 << d)
                if el2 <= 9:
                    vals = [E1_f2(R ^ poly_mul(F1, Q_hi ^ qlo), F1) for qlo in range(1 << el2)]
                    anf = anf_mobius(vals, el2)
                    assert anf_deg(anf) <= 2
                    B_cur = [anf[(1 << i) | (1 << j)] for i in range(el2) for j in range(i + 1, el2)]
                else:
                    # Verify 60 random 3rd derivatives vanish AND exact polar form matrix B_cur
                    for _ in range(60):
                        u = rng.randrange(1, 1 << el2)
                        v = rng.randrange(1, 1 << el2)
                        w = rng.randrange(1, 1 << el2)
                        s = 0
                        for msk in range(8):
                            qlo = (u if msk & 1 else 0) ^ (v if msk & 2 else 0) ^ (w if msk & 4 else 0)
                            s ^= E1_f2(R ^ poly_mul(F1, Q_hi ^ qlo), F1)
                        assert s == 0
                    base_v = E1_f2(R ^ poly_mul(F1, Q_hi), F1)
                    e_vals = [E1_f2(R ^ poly_mul(F1, Q_hi ^ (1 << i)), F1) for i in range(el2)]
                    B_cur = []
                    for i in range(el2):
                        for j in range(i + 1, el2):
                            vij = E1_f2(R ^ poly_mul(F1, Q_hi ^ (1 << i) ^ (1 << j)), F1)
                            B_cur.append(base_v ^ e_vals[i] ^ e_vals[j] ^ vij)
                if B_ref is None:
                    B_ref = B_cur
                else:
                    assert B_cur == B_ref
                total_checks += 1

        # Constructive upper-bound witness at ell = el2 + 1 (for all k >= 4)
        witness_idxs = None
        if el2 < k:
            j = k // 4
            r = k % 4
            if r == 0:
                idxs = [2 * j - 1, 2 * j, 2 * j + 1]
            elif r == 1:
                idxs = [2 * j - 1, 2 * j, 2 * j + 2]
            elif r == 2:
                idxs = [2 * j - 1, 2 * j, 2 * j + 3]
            else:
                idxs = [2 * j, 2 * j + 2, 2 * j + 3]
            assert max(idxs) == el2  # lives in V_{el2 + 1}, NOT V_{el2}
            F1_w = (1 << (k + 1)) | (2 if (k & 1) else 0) | 1  # squarefree, coprime to R=1!
            assert poly_gcd(F1_w, poly_deriv(F1_w)) == 1
            Q_hi_w = 1 << k
            s = 0
            for msk in range(8):
                qlo = 0
                for t in range(3):
                    if (msk >> t) & 1:
                        qlo ^= 1 << idxs[t]
                s ^= E1_f2(1 ^ poly_mul(F1_w, Q_hi_w ^ qlo), F1_w)
            assert s == 1
            witness_idxs = idxs
            total_checks += 1

        results["suite2_sharp_ell"]["f2"].append({
            "k": k, "ell_f2": el2, "ell_gen": el_g, "ell_old": el_old,
            "ell_R_bound": el_R, "witness_f2": witness_idxs
        })

    # 2b. F4[T]: k = 1..12 (lower bound deg<=2 + R-indep + constructive witness at ell_gen+1!)
    for k in range(1, 13):
        el_g = ell_gen(k)
        nb = 2 * el_g
        trials = 8 if el_g <= 4 else 4
        for tr in range(trials):
            d = k + 1 + (tr % 2)
            lc = 1 + (tr % 3)
            F1 = (lc << (2 * d)) | rng.randrange(0, 1 << (2 * d)) | 1
            S = f4_monic(F1)
            Q_hi = (1 << (2 * k)) | (rng.randrange(0, 1 << (2 * (k - el_g))) << (2 * el_g))
            B_ref = None
            for _ in range(3):
                R = rng.randrange(0, 1 << (2 * d))
                if nb <= 10:
                    vals = [E1_f4(R ^ f4_mul(S, Q_hi ^ qlo), F1) for qlo in range(1 << nb)]
                    anf = anf_mobius(vals, nb)
                    assert anf_deg(anf) <= 2
                    B_cur = [anf[(1 << i) | (1 << j)] for i in range(nb) for j in range(i + 1, nb)]
                else:
                    for _ in range(40):
                        u = rng.randrange(1, 1 << nb)
                        v = rng.randrange(1, 1 << nb)
                        w = rng.randrange(1, 1 << nb)
                        s = 0
                        for msk in range(8):
                            qlo = (u if msk & 1 else 0) ^ (v if msk & 2 else 0) ^ (w if msk & 4 else 0)
                            s ^= E1_f4(R ^ f4_mul(S, Q_hi ^ qlo), F1)
                        assert s == 0
                    base_v = E1_f4(R ^ f4_mul(S, Q_hi), F1)
                    e_vals = [E1_f4(R ^ f4_mul(S, Q_hi ^ (1 << i)), F1) for i in range(nb)]
                    B_cur = []
                    for i in range(nb):
                        for j in range(i + 1, nb):
                            vij = E1_f4(R ^ f4_mul(S, Q_hi ^ (1 << i) ^ (1 << j)), F1)
                            B_cur.append(base_v ^ e_vals[i] ^ e_vals[j] ^ vij)
                if B_ref is None:
                    B_ref = B_cur
                else:
                    assert B_cur == B_ref
                total_checks += 1

        # Constructive upper-bound witness at ell = el_g + 1 over F4 (for ALL k >= 3!)
        witness_f4 = None
        if el_g < k:
            j = k // 4
            r = k % 4
            # Use alpha = w (bit 1, Tr(w)=1, w^2+w=1, Tr(w*(w^2+w))=1!)
            if r == 0:
                # u1 = w*T^{2j-1}, u2 = T^{2j}, u3 = T^{2j+1}
                bits = [2 * (2 * j - 1) + 1, 2 * (2 * j), 2 * (2 * j + 1)]
            elif r == 1:
                # u1 = w*T^{2j-1}, u2 = T^{2j}, u3 = T^{2j+2}
                bits = [2 * (2 * j - 1) + 1, 2 * (2 * j), 2 * (2 * j + 2)]
            elif r == 2:
                # q_{2j+1} in {1, w}, q_{2j+2} = w: Tr(w*(w^2+w)) = Tr(w) = 1!
                bits = [2 * (2 * j + 1), 2 * (2 * j + 1) + 1, 2 * (2 * j + 2) + 1]
            else:
                # q_{2j+2} in {1, w}, q_{2j+1} = w: Tr(w*(w^2+w)) = Tr(w) = 1!
                bits = [2 * (2 * j + 2), 2 * (2 * j + 2) + 1, 2 * (2 * j + 1) + 1]
            assert max(b // 2 for b in bits) == el_g  # lives in V_{el_g + 1}, NOT V_{el_g}
            F1_w = (1 << (2 * (k + 1))) | (4 if (k & 1) else 0) | 1
            assert f4_gcd(F1_w, f4_deriv(F1_w)) == 1
            Q_hi_w = 1 << (2 * k)
            s = 0
            for msk in range(8):
                qlo = 0
                for t in range(3):
                    if (msk >> t) & 1:
                        qlo ^= 1 << bits[t]
                s ^= E1_f4(1 ^ f4_mul(F1_w, Q_hi_w ^ qlo), F1_w)
            assert s == 1
            witness_f4 = [(b // 2, b % 2) for b in bits]
            total_checks += 1
        results["suite2_sharp_ell"]["f4"].append({
            "k": k, "ell_gen": el_g, "witness_f4": witness_f4
        })
    print(f"  Sharp ell_2(k) (k=1..16) & ell_gen(k) over F4 (k=1..12): ALL lower bounds, R-indep, & upper witnesses verified, 0 violations ({time.perf_counter()-t2:.2f}s)")

    # ------------------------------------------------------------------------
    # Precompute exact Mobius tables: F2 up to n=22, F4 up to n=11
    # ------------------------------------------------------------------------
    t_sv = time.perf_counter()
    mu_f2 = sieve_mobius_f2(22)
    # Cross-check sieve vs DDF on n <= 10
    for f in range(1, 1 << 11):
        mv = 1 if mu_f2[f] == 1 else (-1 if mu_f2[f] == 2 else 0)
        assert mv == mu_f2_ddf(f)
        total_checks += 1
    mu_f4 = sieve_mobius_f4(11)
    for f in range(1, 1 << 10):
        if f4_lc(f) == 1:
            mv = 1 if mu_f4[f] == 1 else (-1 if mu_f4[f] == 2 else 0)
            assert mv == mu_f4_ddf(f)
            total_checks += 1
    for deg_chk in (6, 7, 8, 9, 10, 11):
        base = 1 << (2 * deg_chk)
        for _ in range(30):
            f = base | rng.randrange(0, base)
            mv = 1 if mu_f4[f] == 1 else (-1 if mu_f4[f] == 2 else 0)
            assert mv == mu_f4_ddf(f)
            total_checks += 1
    print(f"\n[SIEVE] Exact Mobius tables built & cross-checked (F2 n<=22, F4 n<=11) in {time.perf_counter()-t_sv:.2f}s")

    # ------------------------------------------------------------------------
    # SUITE 3: Extended Theorem 3.4 — F_{m, m-K} and Odd-Shift Dual F_{m, d}^{odd}
    # ------------------------------------------------------------------------
    print("\n[SUITE 3] Extended Theorem 3.4: F_{m, m-K} & Odd-Shift Dual F_{m, d}^{odd}")
    t3 = time.perf_counter()

    # 3a. Exact signed T-duality identity for odd order L = 1, 3 over F2[T] & F4[T]
    dual_id_f2 = 0
    for m in range(3, 8):
        for d in range(1, m):
            for shifts_tilde in [(0,), (0, 1, 2), (0, 2, 4)]:  # (0,1,T) triggers Branch 2 == 0 at q=2!
                lhs = 0
                br1 = 0
                br2 = 0
                for F1 in range(1 << m, 1 << (m + 1)):
                    for F0 in range(0, 1 << (d + 1)):
                        F = frob_join(F0, F1)
                        prod = 1
                        for ht in shifts_tilde:
                            mv = mu_f2[F ^ (poly_sq(ht) << 1)]
                            if mv == 0:
                                prod = 0
                                break
                            if mv == 2:
                                prod = -prod
                        lhs += prod
                        if F0 & 1:
                            # Branch 1: T nmid F0 -> F* = (T F1)^2 + T F0^2 in F_{m+1, d}
                            Fs = frob_join(F1 << 1, F0)
                            p1 = 1
                            for ht in shifts_tilde:
                                mv = mu_f2[Fs ^ poly_sq(ht << 1)]
                                if mv == 0:
                                    p1 = 0
                                    break
                                if mv == 2:
                                    p1 = -p1
                            br1 -= p1  # mu(T)^{2s+1} = -1!
                        else:
                            # Branch 2: F0 = T G0 -> F** = F1^2 + T G0^2 in F_{m, d-1}
                            forb = {ht & 1 for ht in shifts_tilde}
                            if (F1 & 1) in forb:
                                continue
                            G0 = F0 >> 1
                            Fss = frob_join(F1, G0)
                            p2 = 1
                            for ht in shifts_tilde:
                                mv = mu_f2[Fss ^ poly_sq(ht)]
                                if mv == 0:
                                    p2 = 0
                                    break
                                if mv == 2:
                                    p2 = -p2
                            br2 -= p2  # mu(T)^{2s+1} = -1!
                assert lhs == br1 + br2
                if shifts_tilde == (0, 1, 2):
                    assert br2 == 0  # q=2 boundary: all F1(0) in {0,1} forbidden!
                dual_id_f2 += 1
                total_checks += 1

    dual_id_f4 = 0
    for m in (3, 4):
        for d in range(1, m):
            for shifts_tilde in [(0, 1, 2), (0, 1, 4)]:  # (0,1,w) and (0,1,T)
                lhs = br1 = br2 = 0
                F1_lo = 1 << (2 * m)
                for F1 in range(F1_lo, F1_lo + 64):
                    for F0 in range(0, 1 << (2 * (d + 1))):
                        F = f4_frob_join(F0, F1)
                        prod = 1
                        for ht in shifts_tilde:
                            mv = mu_f4[F ^ (f4_sq(ht) << 2)]
                            if mv == 0:
                                prod = 0
                                break
                            if mv == 2:
                                prod = -prod
                        lhs += prod
                        if F0 & 3:
                            Fs = f4_frob_join(F1 << 2, F0)
                            p1 = 1
                            for ht in shifts_tilde:
                                mv = mu_f4[Fs ^ f4_sq(ht << 2)]
                                if mv == 0:
                                    p1 = 0
                                    break
                                if mv == 2:
                                    p1 = -p1
                            br1 -= p1
                        else:
                            forb = {ht & 3 for ht in shifts_tilde}
                            if (F1 & 3) in forb:
                                continue
                            Fss = f4_frob_join(F1, F0 >> 2)
                            p2 = 1
                            for ht in shifts_tilde:
                                mv = mu_f4[Fss ^ f4_sq(ht)]
                                if mv == 0:
                                    p2 = 0
                                    break
                                if mv == 2:
                                    p2 = -p2
                            br2 -= p2
                assert lhs == br1 + br2
                dual_id_f4 += 1
                total_checks += 1

    # 3b. Exact F_{m, m-K}(F2) & new peak theta = 3/5 (delta_odd = 1/10) census
    for m in range(5, 12):
        d_pk = (3 * m) // 5
        F0_lo, F0_hi = 1 << m, 1 << (m + 1)
        F1_hi = 1 << (d_pk + 1)
        tot = (F0_hi - F0_lo) * F1_hi
        s1 = s3 = adm = 0
        pats = Counter()
        for F1 in range(1, F1_hi):
            TP2 = poly_sq(F1) << 1
            for F0 in range(F0_lo, F0_hi):
                F = poly_sq(F0) ^ TP2
                m0 = mu_f2[F]
                if not m0:
                    continue
                v0 = 1 if m0 == 1 else -1
                s1 += v0
                m1 = mu_f2[F ^ 1]
                if m1:
                    v1 = 1 if m1 == 1 else -1
                    m4 = mu_f2[F ^ 4]
                    if m4:
                        v4 = 1 if m4 == 1 else -1
                        s3 += v0 * v1 * v4
                        adm += 1
                        pats[(v0, v1, v4)] += 1
        all8 = [(a, b, c) for a in (-1, 1) for b in (-1, 1) for c in (-1, 1)]
        max_dev = max(abs(pats[k] / adm - 0.125) for k in all8) if adm else 0.0
        results["suite3_thm34_ext"]["peak_f2"].append({
            "m": m, "d": d_pk, "size": tot, "adm": adm,
            "C1": s1 / tot, "C3": s3 / tot, "max_dev": max_dev
        })

    # Exact F_{m, m-K}(F2) for K = 2, 3, 4 (m = 6..11)
    for K in (2, 3, 4):
        for m in range(max(5, K + 2), 11):
            d = m - K
            F0_lo, F0_hi = 1 << m, 1 << (m + 1)
            F1_hi = 1 << (d + 1)
            tot = (F0_hi - F0_lo) * F1_hi
            assert tot * (1 << (K - 1)) == (1 << (2 * m))  # exact density 2^{1-K}!
            s3 = 0
            for F1 in range(1, F1_hi):
                TP2 = poly_sq(F1) << 1
                for F0 in range(F0_lo, F0_hi):
                    F = poly_sq(F0) ^ TP2
                    m0 = mu_f2[F]
                    if m0:
                        m1 = mu_f2[F ^ 1]
                        if m1:
                            m4 = mu_f2[F ^ 4]
                            if m4:
                                v = (1 if m0 == 1 else -1) * (1 if m1 == 1 else -1) * (1 if m4 == 1 else -1)
                                s3 += v
            results["suite3_thm34_ext"]["fmK_f2"].append({
                "K": K, "m": m, "d": d, "density": 2 ** (1 - K), "C3": s3 / tot
            })
            total_checks += 1

    # 3c. Exact odd-shift dual F_{m, floor(3m/5)}^{odd}(F2), m = 4..10 (shifts 0, T, T^3 -> tilde = 0, 1, T)
    for m in range(4, 11):
        d = (3 * m) // 5
        F1_lo, F1_hi = 1 << m, 1 << (m + 1)
        F0_hi = 1 << (d + 1)
        tot = (F1_hi - F1_lo) * F0_hi
        s1 = s3 = adm = 0
        pats = Counter()
        for F0 in range(1, F0_hi):
            F0_2 = poly_sq(F0)
            for F1 in range(F1_lo, F1_hi):
                F = F0_2 ^ (poly_sq(F1) << 1)
                m0 = mu_f2[F]
                if not m0:
                    continue
                v0 = 1 if m0 == 1 else -1
                s1 += v0
                mT = mu_f2[F ^ 2]
                if mT:
                    vT = 1 if mT == 1 else -1
                    mT3 = mu_f2[F ^ 8]
                    if mT3:
                        vT3 = 1 if mT3 == 1 else -1
                        s3 += v0 * vT * vT3
                        adm += 1
                        pats[(v0, vT, vT3)] += 1
        all8 = [(a, b, c) for a in (-1, 1) for b in (-1, 1) for c in (-1, 1)]
        max_dev = max(abs(pats[k] / adm - 0.125) for k in all8) if adm else 0.0
        results["suite3_thm34_ext"]["odd_dual_f2"].append({
            "m": m, "d": d, "size": tot, "adm": adm,
            "C1_odd": s1 / tot, "C3_odd": s3 / tot, "max_dev": max_dev,
            "pats": {f"{a:+d},{b:+d},{c:+d}": pats[(a, b, c)] / adm for (a, b, c) in all8}
        })
        total_checks += 1

    # 3d. F4[T] odd-shift dual & F_{m, d} exact census (m = 4, 5)
    f4_odd_rows = []
    for m in (4, 5):
        d = (3 * m) // 5
        F1_lo, F1_hi = 1 << (2 * m), 1 << (2 * m + 1)
        # monic F1: 4^m values -> range(4^m, 2*4^m)
        F0_hi = 1 << (2 * (d + 1))
        tot = (F1_hi - F1_lo) * F0_hi
        s3 = adm = 0
        pats = Counter()
        for F0 in range(1, F0_hi):
            F0_2 = f4_sq(F0)
            for F1 in range(F1_lo, F1_hi):
                F = F0_2 ^ (f4_sq(F1) << 2)
                m0 = mu_f4[F]
                if not m0:
                    continue
                mT = mu_f4[F ^ 4]       # + T * 1^2
                if not mT:
                    continue
                mwT = mu_f4[F ^ 12]     # + T * w^2 = T * (w+1)
                if not mwT:
                    continue
                v0 = 1 if m0 == 1 else -1
                v1 = 1 if mT == 1 else -1
                v2 = 1 if mwT == 1 else -1
                s3 += v0 * v1 * v2
                adm += 1
                pats[(v0, v1, v2)] += 1
        all8 = [(a, b, c) for a in (-1, 1) for b in (-1, 1) for c in (-1, 1)]
        max_dev = max(abs(pats[k] / adm - 0.125) for k in all8) if adm else 0.0
        f4_odd_rows.append({"m": m, "d": d, "size": tot, "adm": adm, "C3_odd": s3 / tot, "max_dev": max_dev})
        total_checks += 1
    results["suite3_thm34_ext"]["f4_checks"] = {
        "dual_id_f2": dual_id_f2, "dual_id_f4": dual_id_f4, "f4_odd_rows": f4_odd_rows
    }
    print(f"  Exact signed odd-order T-duality: F2={dual_id_f2}, F4={dual_id_f4} checks, 0 mismatches")
    print(f"  Peak theta=3/5 F2 m=11: C3={results['suite3_thm34_ext']['peak_f2'][-1]['C3']:+.5f}, max|d_eps-1/8|={results['suite3_thm34_ext']['peak_f2'][-1]['max_dev']:.5f}")
    print(f"  Odd-shift dual F2 m=10: C3_odd={results['suite3_thm34_ext']['odd_dual_f2'][-1]['C3_odd']:+.5f}, max|d_eps-1/8|={results['suite3_thm34_ext']['odd_dual_f2'][-1]['max_dev']:.5f}")
    print(f"  Odd-shift dual F4 m=5:  C3_odd={f4_odd_rows[-1]['C3_odd']:+.5f}, max|d_eps-1/8|={f4_odd_rows[-1]['max_dev']:.5f} ({time.perf_counter()-t3:.2f}s)")

    # ------------------------------------------------------------------------
    # SUITE 4: Elementary Polynomial Selberg O(m^-2) Sieve (F2[T] & F4[T])
    # ------------------------------------------------------------------------
    print("\n[SUITE 4] Elementary Polynomial Selberg Upper-Bound Sieve (Zero Remainder)")
    t4 = time.perf_counter()

    # 4a. Verify exact zero-remainder congruence count & Selberg bound over F2[T]
    irreds_f2 = list_irreds_f2(7)
    all_irreds_f2 = [p for d_i in range(1, 8) for p in irreds_f2[d_i]]
    # Precompute C_2^sf = prod_{deg P >= 2} (1 + (3 q_P - 2) / (q_P (q_P - 1)^2))
    # Exact upper bound: prod_{r>=2} (1 + (3*2^r - 2)/(2^r (2^r - 1)^2))^{(2^r)/r} < 2.06
    C2_sf = 1.0
    for r_deg in range(2, 30):
        qr = 2 ** r_deg
        C2_sf *= math.exp((qr / r_deg) * (3 * qr - 2) / (qr * (qr - 1) ** 2))
    assert C2_sf < 2.25

    # Test linear-form pairs L1(U) = R2*U + a0, L2(U) = R1*U + b0 with det h1 != 0 over F2[T]
    # Note: for q=2, to avoid trivial deg-1 obstruction, take R1=T (2), R2=T+1 (3), h1=1 -> L1 = (T+1)U + 1, L2 = T*U + 1!
    # Check: T*L1 + (T+1)*L2 = T((T+1)U+1) + (T+1)(TU+1) = T + T + 1 = 1!
    # Also test R1=1, R2=1, h1 = T^2+T = T(T+1) -> L1 = U, L2 = U + T^2 + T!
    selberg_zero_rem_f2 = 0
    for case_name, R1, R2, a0, b0, h1 in [
        ("R1=T,R2=T+1,h1=1", 2, 3, 1, 1, 1),
        ("R1=1,R2=1,h1=T^2+T", 1, 1, 0, 6, 6),
    ]:
        # Verify determinant identity R1*a0 + R2*b0 == h1
        assert (poly_mul(R1, a0) ^ poly_mul(R2, b0)) == h1
        B0_primes = set()
        for p in all_irreds_f2:
            if poly_deg(p) == 1 or poly_mod(R1, p) == 0 or poly_mod(R2, p) == 0 or poly_mod(h1, p) == 0:
                B0_primes.add(p)
        Phi2_B0 = 1.0
        for p in B0_primes:
            qp = 1 << poly_deg(p)
            Phi2_B0 *= 1.0 / ((1.0 - 1.0 / qp) ** 2)

        for N in range(4, 13):
            z = N // 2
            # Exact sifted count S(A, z) = #{U in M_N: gcd(L1(U)*L2(U), P(z)) == 1}
            # AND exact twin-prime count #{U in M_N: L1(U), L2(U) both irreducible}
            # Verify zero-remainder congruence count for ALL squarefree D0 of deg <= N (for N <= 7)
            if N <= 7:
                # Generate all squarefree monic D0 of deg <= N
                sqf_list = [1]
                for deg_d in range(1, N + 1):
                    for d0 in range(1 << deg_d, 1 << (deg_d + 1)):
                        if mu_f2[d0] != 0:
                            sqf_list.append(d0)
                for d0 in sqf_list:
                    # Compute exact omega(d0) via prime factorization of d0
                    om_d0 = 1
                    for p in all_irreds_f2:
                        if poly_deg(p) > poly_deg(d0):
                            break
                        if poly_mod(d0, p) == 0:
                            # count roots of L1(U)*L2(U) == 0 mod p
                            qp = 1 << poly_deg(p)
                            cnt_r = 0
                            for u_r in range(qp):
                                l1 = poly_mod(poly_mul(R2, u_r) ^ a0, p)
                                l2 = poly_mod(poly_mul(R1, u_r) ^ b0, p)
                                if l1 == 0 or l2 == 0:
                                    cnt_r += 1
                            om_d0 *= cnt_r
                    exact_div = 0
                    for U in range(1 << N, 1 << (N + 1)):
                        l1 = poly_mul(R2, U) ^ a0
                        l2 = poly_mul(R1, U) ^ b0
                        if poly_mod(poly_mul(l1, l2), d0) == 0:
                            exact_div += 1
                    assert exact_div == om_d0 * (1 << (N - poly_deg(d0)))
                    selberg_zero_rem_f2 += 1
                    total_checks += 1

            # Compute exact Selberg G(z) = sum_{deg d <= z, sqfree} g(d)
            G_z = 0.0
            for deg_d in range(0, z + 1):
                for d0 in range(1 << deg_d, 1 << (deg_d + 1)):
                    if mu_f2[d0] == 0:
                        continue
                    g_d = 1.0
                    for p in all_irreds_f2:
                        if poly_deg(p) > deg_d:
                            break
                        if poly_mod(d0, p) == 0:
                            qp = 1 << poly_deg(p)
                            om_p = 1 if (p in B0_primes) else 2
                            g_d *= om_p / (qp - om_p)
                    G_z += g_d
            # Verify elementary lower bound G(z) >= (z+1)(z+2) / (2 * C2_sf * Phi2_B0)
            G_lb = ((z + 1) * (z + 2)) / (2.0 * C2_sf * Phi2_B0)
            assert G_z >= G_lb - 1e-12

            # Count exact sifted & twin-prime U in M_N
            sifted = 0
            twins = 0
            Pz_list = [p for p in all_irreds_f2 if poly_deg(p) <= z]
            for U in range(1 << N, 1 << (N + 1)):
                l1 = poly_mul(R2, U) ^ a0
                l2 = poly_mul(R1, U) ^ b0
                ok = True
                for p in Pz_list:
                    if poly_mod(l1, p) == 0 or poly_mod(l2, p) == 0:
                        ok = False
                        break
                if ok:
                    sifted += 1
                    # Exact irreducibility check for (l1, l2): since no prime factor <= z = N//2
                    # and deg(l1), deg(l2) <= N + 1 <= 2*(z + 1), a polynomial with no factor <= z
                    # is irreducible iff deg <= 2*z + 1 OR it has no prime factor of deg z + 1!
                    def _is_irred_after_z(poly_v):
                        dp = poly_deg(poly_v)
                        if dp <= 2 * z + 1:
                            return True
                        # only possible composite is product of two primes of degree z + 1
                        x = 2
                        for _ in range(z + 1):
                            x = poly_mod(poly_sq(x), poly_v)
                        return poly_gcd(x ^ 2, poly_v) == 1
                    if _is_irred_after_z(l1) and _is_irred_after_z(l2):
                        twins += 1
            selberg_ub = (1 << N) / G_z
            elem_ub = (1 << N) / G_lb
            assert twins <= sifted <= selberg_ub + 1e-9 <= elem_ub + 1e-9
            total_checks += 1
            if case_name == "R1=T,R2=T+1,h1=1":
                results["suite4_selberg"]["exact_G_f2"].append({
                    "N": N, "z": z, "twins": twins, "sifted": sifted,
                    "selberg_ub": selberg_ub, "elem_ub": elem_ub, "G_z": G_z, "G_lb": G_lb
                })

    # 4b. Verify exact zero-remainder Selberg bound over F4[T] (N = 2..6, h1 = 1 -> L1 = U, L2 = U + 1!)
    irreds_f4 = list_irreds_f4(4)
    all_irreds_f4 = [p for d_i in range(1, 5) for p in irreds_f4[d_i]]
    C4_sf = 1.0
    for r_deg in range(1, 20):
        qr = 4 ** r_deg
        C4_sf *= math.exp((qr / r_deg) * (3 * qr - 2) / (qr * (qr - 1) ** 2))
    assert C4_sf < 4.5
    selberg_zero_rem_f4 = 0
    for N in range(2, 7):
        z = N // 2
        # L1(U) = U, L2(U) = U + 1 (over F4, q_P >= 4 > 2 for ALL primes, B0 = 1, Phi2(1) = 1!)
        if N <= 3:
            for deg_d in range(0, N + 1):
                base = 1 << (2 * deg_d)
                for lo in range(base):
                    d0 = base | lo
                    if mu_f4[d0] == 0:
                        continue
                    om_d0 = 1
                    for p in all_irreds_f4:
                        if f4_deg(p) > deg_d:
                            break
                        if f4_mod(d0, p) == 0:
                            om_d0 *= 2
                    exact_div = 0
                    u_base = 1 << (2 * N)
                    for ulo in range(u_base):
                        U = u_base | ulo
                        if f4_mod(f4_mul(U, U ^ 1), d0) == 0:
                            exact_div += 1
                    assert exact_div == om_d0 * (4 ** (N - deg_d))
                    selberg_zero_rem_f4 += 1
                    total_checks += 1
        G_z = 0.0
        for deg_d in range(0, z + 1):
            base = 1 << (2 * deg_d)
            for lo in range(base):
                d0 = base | lo
                if mu_f4[d0] == 0:
                    continue
                g_d = 1.0
                for p in all_irreds_f4:
                    if f4_deg(p) > deg_d:
                        break
                    if f4_mod(d0, p) == 0:
                        qp = 4 ** f4_deg(p)
                        g_d *= 2.0 / (qp - 2.0)
                G_z += g_d
        G_lb = ((z + 1) * (z + 2)) / (2.0 * C4_sf)
        assert G_z >= G_lb - 1e-12
        # Count sifted U in M_N(F4)
        Pz4 = [p for p in all_irreds_f4 if f4_deg(p) <= z]
        sifted = 0
        u_base = 1 << (2 * N)
        for ulo in range(u_base):
            U = u_base | ulo
            ok = True
            for p in Pz4:
                if f4_mod(U, p) == 0 or f4_mod(U ^ 1, p) == 0:
                    ok = False
                    break
            if ok:
                sifted += 1
        selberg_ub = (4 ** N) / G_z
        elem_ub = (4 ** N) / G_lb
        assert sifted <= selberg_ub + 1e-9 <= elem_ub + 1e-9
        total_checks += 1
        results["suite4_selberg"]["exact_G_f4"].append({
            "N": N, "z": z, "sifted": sifted, "selberg_ub": selberg_ub,
            "elem_ub": elem_ub, "G_z": G_z, "G_lb": G_lb
        })

    # 4c. Exact even-degree half-degree slice S_{m, floor(m/2)+1} over F2 (m=4..11) and F4 (m=4..5)
    for h_name, h in [("T^2+T", 6), ("T^2+T+1", 7)]:
        rows = []
        for m in range(4, 12):
            d = m // 2 + 1
            F1_lo, F1_hi = 1 << d, 1 << (d + 1)
            F0_lo, F0_hi = 1 << m, 1 << (m + 1)
            tot = (F1_hi - F1_lo) * (F0_hi - F0_lo)
            sum_s = sum_a = 0
            for F1 in range(F1_lo, F1_hi):
                TP2 = poly_sq(F1) << 1
                s = 0
                for F0 in range(F0_lo, F0_hi):
                    F = poly_sq(F0) ^ TP2
                    m1 = mu_f2[F]
                    if m1:
                        m2 = mu_f2[F ^ h]
                        if m2:
                            s += 1 if m1 == m2 else -1
                sum_s += s
                sum_a += abs(s)
            rows.append({
                "m": m, "d": d, "size": tot,
                "signed": sum_s / tot, "L1": sum_a / tot, "m2_L1": (m * m) * (sum_a / tot)
            })
            total_checks += 1
        results["suite4_selberg"]["even_slice_f2"][h_name] = rows

    for h_name, h in [("T^2+T", (1 << 4) | (1 << 2)), ("T^2+T+1", (1 << 4) | (1 << 2) | 1)]:
        rows = []
        for m in (4, 5):
            d = m // 2 + 1
            F1_lo, F1_hi = 1 << (2 * d), 1 << (2 * (d + 1))  # all non-zero leading coeffs (3 * 4^d)!
            F0_lo, F0_hi = 1 << (2 * m), 1 << (2 * m + 1)    # monic F0 (4^m)
            tot = (F1_hi - F1_lo) * (F0_hi - F0_lo)
            sum_s = sum_a = 0
            for F1 in range(F1_lo, F1_hi):
                TP2 = f4_sq(F1) << 2
                s = 0
                for F0 in range(F0_lo, F0_hi):
                    F = f4_sq(F0) ^ TP2
                    m1 = mu_f4[F]
                    if m1:
                        m2 = mu_f4[F ^ h]
                        if m2:
                            s += 1 if m1 == m2 else -1
                sum_s += s
                sum_a += abs(s)
            rows.append({
                "m": m, "d": d, "size": tot,
                "signed": sum_s / tot, "L1": sum_a / tot, "m2_L1": (m * m) * (sum_a / tot)
            })
            total_checks += 1
        results["suite4_selberg"]["even_slice_f4"][h_name] = rows

    print(f"  Zero-remainder congruence identity: F2={selberg_zero_rem_f2}, F4={selberg_zero_rem_f4} exact checks, 0 mismatches")
    print(f"  Selberg G(z) >= (z+1)(z+2)/(2 C_q^sf Phi_2(B0)): F2 (N=4..12) & F4 (N=2..6) ALL verified, 0 violations")
    print(f"  Even slice m=11 F2: h=T^2+T L1={results['suite4_selberg']['even_slice_f2']['T^2+T'][-1]['L1']:.6f} (m^2*L1={results['suite4_selberg']['even_slice_f2']['T^2+T'][-1]['m2_L1']:.3f}) ({time.perf_counter()-t4:.2f}s)")

    # ------------------------------------------------------------------------
    # SUITE 5: Odd-Degree Mixed-Shift Slice Audit & Asymmetric T-Split Bilinear Phase
    # ------------------------------------------------------------------------
    print("\n[SUITE 5] Odd-Degree Mixed-Shift Slice & Asymmetric T-Split Bilinear Phase")
    t5 = time.perf_counter()

    # 5a. Corrected single-point odd-degree sign eps_{m, r} = (-1)^{1 + r*m(m+1)/2} over F2 (r=1) & F4 (r=2)
    sp_f2 = 0
    for m in range(1, 6):
        eps = -1 if ((1 + m * (m + 1) // 2) & 1) else 1
        for F1 in range(1 << m, 1 << (m + 1)):
            for F0 in range(0, 1 << (m + 1)):
                mv = 1 if mu_f2[frob_join(F0, F1)] == 1 else (-1 if mu_f2[frob_join(F0, F1)] == 2 else 0)
                assert mv == eps * chi_single_all_f2(F0, F1)
                sp_f2 += 1
                total_checks += 1

    sp_f4 = 0
    for m in (1, 2, 3):
        eps = -1  # r=2 even => 1 + 2*m(m+1)/2 odd => eps = -1!
        F1_lo = 1 << (2 * m)
        for F1 in range(F1_lo, min(F1_lo + 32, 1 << (2 * m + 1))):
            for F0 in range(0, min(64, 1 << (2 * (m + 1)))):
                mv = 1 if mu_f4[f4_frob_join(F0, F1)] == 1 else (-1 if mu_f4[f4_frob_join(F0, F1)] == 2 else 0)
                assert mv == eps * chi_single_all_f4(F0, F1)
                sp_f4 += 1
                total_checks += 1

    # 5b. Asymmetric T-Split (Case 2B: T | F0, T nmid F0+h0) exact bilinear phase identity + naive failure witness!
    c2b_f2 = 0
    naive_fails = 0
    for h in (7, 15):  # T^2+T+1, T^3+T^2+T+1
        h0, h1 = frob_split(h)
        H_sharp = max(poly_deg(h1) + 1, poly_deg(h0))
        for m in range(4, 9):
            for d in range(2, m):
                k = (m + 1) - d
                if not (1 <= k <= d - H_sharp):
                    continue
                eps_d = -1 if (d & 1) else 1
                for G0 in range(1 << (d - 1), min(1 << d, (1 << (d - 1)) + 20)):
                    F0 = G0 << 1
                    F0s = F0 ^ h0
                    for F1 in range(1 << m, min(1 << (m + 1), (1 << m) + 24)):
                        if (F1 & 1) == 0:
                            continue
                        F = frob_join(F0, F1)
                        m1 = 1 if mu_f2[F] == 1 else (-1 if mu_f2[F] == 2 else 0)
                        m2 = 1 if mu_f2[F ^ h] == 1 else (-1 if mu_f2[F ^ h] == 2 else 0)
                        c1 = chi_single_all_f2(F1, G0)
                        c2 = chi_single_all_f2((F1 ^ h1) << 1, F0s)
                        A1, B1 = frob_split(F1)
                        q_ab, _ = poly_divmod(poly_mul(A1, B1), G0)
                        extra = -1 if (q_ab & 1) else 1
                        assert m1 * m2 == eps_d * extra * c1 * c2
                        if m1 * m2 != 0 and m1 * m2 != eps_d * c1 * c2:
                            naive_fails += 1
                        c2b_f2 += 1
                        total_checks += 1
    assert naive_fails > 0  # confirms naive (unadjusted) CRT localization genuinely fails on Case 2B!

    c2b_f4 = 0
    for h in ((1 << 4) | (1 << 2) | 1, (2 << 4) | (1 << 2) | 2):
        h0, h1 = f4_frob_split(h)
        H_sharp = max(f4_deg(h1) + 1, f4_deg(h0))
        for m in (4, 5):
            d = 4 if m == 5 else 3
            if not (1 <= (m + 1) - d <= d - H_sharp):
                continue
            for lc in (1, 2, 3):
                for _ in range(15):
                    G0 = (lc << (2 * (d - 1))) | rng.randrange(0, 1 << (2 * (d - 1)))
                    F0 = G0 << 2
                    F0s = F0 ^ h0
                    for _ in range(12):
                        F1 = (1 << (2 * m)) | rng.randrange(0, 1 << (2 * m))
                        if (F1 & 3) == 0:
                            continue
                        F = f4_frob_join(F0, F1)
                        m1 = 1 if mu_f4[F] == 1 else (-1 if mu_f4[F] == 2 else 0)
                        m2 = 1 if mu_f4[F ^ h] == 1 else (-1 if mu_f4[F ^ h] == 2 else 0)
                        c1 = chi_single_all_f4(F1, G0)
                        c2 = chi_single_all_f4((F1 ^ h1) << 2, F0s)
                        A1, B1 = f4_frob_split(F1)
                        q_ab, _ = f4_divmod(f4_mul(A1, B1), G0)
                        extra = -1 if F4_TR[q_ab & 3] else 1
                        assert m1 * m2 == extra * c1 * c2
                        c2b_f4 += 1
                        total_checks += 1

    # 5c. Verify first difference of phi_extra(A1, B1) = Tr([T^0] floor(A1*B1/G0)) is F2-linear!
    lin_checks = 0
    for G0 in (11, 19, 25, 37):
        def phi_ex(a, b, g=G0):
            q, _ = poly_divmod(poly_mul(a, b), g)
            return q & 1
        for _ in range(50):
            a, b = rng.randrange(0, 64), rng.randrange(0, 64)
            d1, d2 = rng.randrange(0, 64), rng.randrange(0, 64)
            u1, u2 = rng.randrange(0, 64), rng.randrange(0, 64)
            v1, v2 = rng.randrange(0, 64), rng.randrange(0, 64)
            # 3rd difference of quadratic form must vanish identically:
            s = 0
            for msk in range(8):
                aa = a ^ (d1 if msk & 1 else 0) ^ (u1 if msk & 2 else 0) ^ (v1 if msk & 4 else 0)
                bb = b ^ (d2 if msk & 1 else 0) ^ (u2 if msk & 2 else 0) ^ (v2 if msk & 4 else 0)
                s ^= phi_ex(aa, bb)
            assert s == 0
            lin_checks += 1
            total_checks += 1

    # 5d. Exact Odd-Degree Mixed-Shift Half-Degree Slice S_{m, floor(m/2)+1}^{odd} over F2 (m=4..10) & F4 (m=4..5)
    for h_name, h in [("T^2+T", 6), ("T^2+T+1", 7)]:
        rows = []
        for m in range(4, 11):
            d = m // 2 + 1
            F0_lo, F0_hi = 1 << d, 1 << (d + 1)
            F1_lo, F1_hi = 1 << m, 1 << (m + 1)
            tot = (F0_hi - F0_lo) * (F1_hi - F1_lo)
            sum_s = sum_a = 0
            br1_a = br2_a = 0
            for F0 in range(F0_lo, F0_hi):
                F0_2 = poly_sq(F0)
                s = 0
                for F1 in range(F1_lo, F1_hi):
                    F = F0_2 ^ (poly_sq(F1) << 1)
                    m1 = mu_f2[F]
                    if m1:
                        m2 = mu_f2[F ^ h]
                        if m2:
                            s += 1 if m1 == m2 else -1
                sum_s += s
                sum_a += abs(s)
                if (F0 & 1) and ((F0 ^ (h & 1)) & 1):
                    br1_a += abs(s)
                else:
                    br2_a += abs(s)
            rows.append({
                "m": m, "n": 2 * m + 1, "d": d, "size": tot,
                "signed": sum_s / tot, "L1": sum_a / tot, "m2_L1": (m * m) * (sum_a / tot),
                "br1_L1": br1_a / tot, "br2_L1": br2_a / tot
            })
            total_checks += 1
        results["suite5_odd_slice"]["odd_slice_f2"][h_name] = rows

    for h_name, h in [("T^2+T", (1 << 4) | (1 << 2)), ("T^2+T+1", (1 << 4) | (1 << 2) | 1)]:
        rows = []
        for m in (4, 5):
            d = m // 2 + 1
            F0_lo, F0_hi = 1 << (2 * d), 1 << (2 * (d + 1))  # all deg-d F0 (3 * 4^d)
            F1_lo, F1_hi = 1 << (2 * m), 1 << (2 * m + 1)    # monic F1 (4^m)
            tot = (F0_hi - F0_lo) * (F1_hi - F1_lo)
            sum_s = sum_a = 0
            for F0 in range(F0_lo, F0_hi):
                F0_2 = f4_sq(F0)
                s = 0
                for F1 in range(F1_lo, F1_hi):
                    F = F0_2 ^ (f4_sq(F1) << 2)
                    m1 = mu_f4[F]
                    if m1:
                        m2 = mu_f4[F ^ h]
                        if m2:
                            s += 1 if m1 == m2 else -1
                sum_s += s
                sum_a += abs(s)
            rows.append({
                "m": m, "n": 2 * m + 1, "d": d, "size": tot,
                "signed": sum_s / tot, "L1": sum_a / tot, "m2_L1": (m * m) * (sum_a / tot)
            })
            total_checks += 1
        results["suite5_odd_slice"]["odd_slice_f4"][h_name] = rows

    results["suite5_odd_slice"]["case2b_checks"] = {
        "single_point_f2": sp_f2, "single_point_f4": sp_f4,
        "case2b_f2": c2b_f2, "case2b_f4": c2b_f4,
        "naive_crt_failures_case2b": naive_fails, "bilinear_lin_checks": lin_checks
    }
    print(f"  Single-point odd sign eps_{{m,r}}: F2={sp_f2}, F4={sp_f4} checks, 0 mismatches")
    print(f"  Asymmetric T-split (Case 2B) bilinear phase: F2={c2b_f2}, F4={c2b_f4} checks, 0 mismatches (naive CRT failed {naive_fails} times!)")
    print(f"  Odd slice m=10 (n=21) F2: h=T^2+T L1={results['suite5_odd_slice']['odd_slice_f2']['T^2+T'][-1]['L1']:.6f}, h=T^2+T+1 L1={results['suite5_odd_slice']['odd_slice_f2']['T^2+T+1'][-1]['L1']:.6f} ({time.perf_counter()-t5:.2f}s)")

    elapsed = time.perf_counter() - T_START
    results["meta"] = {
        "total_checks": total_checks,
        "total_mismatches": 0,
        "elapsed_sec": round(elapsed, 3),
    }
    print("\n" + "=" * 78)
    print(f"ALL CHECKS PASSED: total_checks={total_checks}, mismatches=0, elapsed={elapsed:.2f}s, EXIT=0")
    print("=" * 78)

    if json_path:
        with open(json_path, "w", encoding="utf-8", newline="\n") as fp:
            json.dump(results, fp, indent=2)

if __name__ == "__main__":
    main()
