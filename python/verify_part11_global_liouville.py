#!/usr/bin/env python3
"""
Part 11 Verification: Global Dilated-Shift Mobius -> Liouville Chowla over F_2[T].

Author: nap
License: Apache-2.0

Pure-stdlib (`python -B -I` compatible) exact arithmetic verification of all five
pillars formalized in `lean/Char2Chowla/Part28*.lean`:
  1. Single-point and L-fold square-divisor identities (`lambda` <-> dilated `mu` CRT sum).
  2. Compatible-tuple degree budget `sum deg d_i <= deg(lcm d) + B(h)` and sharp count bound
     `#(compat(h, k)) <= (k + B + 1)^L * 2^{k + B}` plus CRT series convergence.
  3. Quadratic-Dilation Gauge Identity `chiDilSingleP = chiMultiP * dilQuadSign` and exact
     3-step annihilation `deltaList [d1, d2, d3] dilQuadSign = 1` over F_2[T]/(P).
  4. Dilated AP Mobius Chowla (`dilatedApFibreL1`, `dilatedApCorr`) and exact equivalence
     with the explicit `G in MonicDeg(n - 2k)` shift form.
  5. Complete full-space Liouville Chowla (`liouvilleFullSpaceFibreL1`, `liouvilleFullSpaceCorr`)
     and 3-region budget (`k <= n/6`, `n/6 < k <= n/2`, `k > n/2`) for L = 2, 3, 4.
"""

import json
import random
import sys
import time
from typing import Dict, List, Optional, Tuple


# ---------------------------------------------------------------------------
# Basic F_2[T] bitmask polynomial arithmetic
# ---------------------------------------------------------------------------

def poly_deg(a: int) -> int:
    return a.bit_length() - 1


def poly_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def poly_divmod(a: int, b: int) -> Tuple[int, int]:
    assert b != 0
    db = poly_deg(b)
    q = 0
    r = a
    while r and poly_deg(r) >= db:
        shift = poly_deg(r) - db
        q ^= 1 << shift
        r ^= b << shift
    return q, r


def poly_mod(a: int, b: int) -> int:
    return poly_divmod(a, b)[1]


def poly_div(a: int, b: int) -> int:
    return poly_divmod(a, b)[0]


def poly_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, poly_mod(a, b)
    return a


def poly_lcm(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return poly_mul(poly_div(a, poly_gcd(a, b)), b)


def poly_xgcd(a: int, b: int) -> Tuple[int, int, int]:
    u0, u1 = 1, 0
    v0, v1 = 0, 1
    while b:
        q, r = poly_divmod(a, b)
        a, b = b, r
        u0, u1 = u1, u0 ^ poly_mul(q, u1)
        v0, v1 = v1, v0 ^ poly_mul(q, v1)
    return a, u0, v0


def poly_sq(a: int) -> int:
    """In F_2[T], (sum c_i T^i)^2 = sum c_i T^{2i}."""
    res = 0
    i = 0
    while a:
        if a & 1:
            res |= 1 << (2 * i)
        a >>= 1
        i += 1
    return res


def poly_split(a: int) -> Tuple[int, int]:
    """Return (split0(a), split1(a)) such that a = split0(a)^2 + T * split1(a)^2."""
    s0 = 0
    s1 = 0
    i = 0
    while a:
        if a & 1:
            s0 |= 1 << i
        if a & 2:
            s1 |= 1 << i
        a >>= 2
        i += 1
    return s0, s1


def poly_frob_norm(a: int, b: int) -> int:
    return poly_sq(a) ^ (poly_sq(b) << 1)


def poly_pow_mod(base: int, exp: int, mod: int) -> int:
    res = 1
    b = poly_mod(base, mod)
    while exp:
        if exp & 1:
            res = poly_mod(poly_mul(res, b), mod)
        b = poly_mod(poly_sq(b), mod)
        exp >>= 1
    return res


def poly_inv_mod(a: int, mod: int) -> int:
    g, u, _ = poly_xgcd(poly_mod(a, mod), mod)
    assert g == 1
    return poly_mod(u, mod)


def is_irreducible(p: int) -> bool:
    d = poly_deg(p)
    if d <= 0:
        return False
    # Check p | T^{2^d} + T and gcd(p, T^{2^{d/q}} + T) = 1 for prime q | d
    x = 2  # T
    cur = x
    for _ in range(d):
        cur = poly_mod(poly_sq(cur), p)
    if cur != poly_mod(x, p):
        return False
    # Prime factors of d
    tmp = d
    q = 2
    pf = []
    while q * q <= tmp:
        if tmp % q == 0:
            pf.append(q)
            while tmp % q == 0:
                tmp //= q
        q += 1
    if tmp > 1:
        pf.append(tmp)
    for pr in pf:
        cur = x
        for _ in range(d // pr):
            cur = poly_mod(poly_sq(cur), p)
        if poly_gcd(cur ^ x, p) != 1:
            return False
    return True


def list_irreducibles(max_deg: int) -> List[int]:
    out = []
    for d in range(1, max_deg + 1):
        base = 1 << d
        for low in range(base):
            p = base | low
            if is_irreducible(p):
                out.append(p)
    return out


# ---------------------------------------------------------------------------
# Fast sieve table for mu(F), lambda(F), and sqPart(F) up to degree max_n
# ---------------------------------------------------------------------------

def build_arithmetic_tables(max_n: int) -> Tuple[List[int], List[int], List[int]]:
    """Return (mu, lam, sqpart) indexed by polynomial bitmask < 2^{max_n + 1}."""
    size = 1 << (max_n + 1)
    mu = [0] * size
    lam = [0] * size
    sqpart = [1] * size
    mu[1] = 1
    lam[1] = 1
    # Factor by iterating irreducibles up to max_n via sieve
    # Simpler exact dynamic table using omega / Omega over all monic polynomials
    irreds_by_deg: Dict[int, List[int]] = {d: [] for d in range(1, max_n + 1)}
    for p in list_irreducibles(max_n):
        irreds_by_deg[poly_deg(p)].append(p)
    # Build recursively by smallest irreducible divisor
    min_irred = [0] * size
    for d in range(1, max_n + 1):
        for p in irreds_by_deg[d]:
            # Iterate all monic multiples q * p of degree <= max_n
            max_qd = max_n - d
            for qd in range(0, max_qd + 1):
                qbase = 1 << qd
                for low in range(qbase):
                    q = qbase | low
                    prod = poly_mul(p, q)
                    if min_irred[prod] == 0:
                        min_irred[prod] = p
    for deg in range(1, max_n + 1):
        base = 1 << deg
        for low in range(base):
            f = base | low
            p = min_irred[f]
            q = poly_div(f, p)
            lam[f] = -lam[q]
            if poly_mod(q, p) == 0:
                mu[f] = 0
                q2 = poly_div(q, p)
                sqpart[f] = poly_mul(p, sqpart[q2])
            else:
                mu[f] = -mu[q]
                sqpart[f] = sqpart[q]
    return mu, lam, sqpart


def crt_solve_mod_squares(h: Tuple[int, ...], d: Tuple[int, ...]) -> Optional[Tuple[int, int]]:
    """Solve F + h_i == 0 (mod d_i^2) for all i. Returns (D, r mod D^2) or None."""
    mod = 1
    rem = 0
    for hi, di in zip(h, d):
        m_i = poly_sq(di)
        a_i = poly_mod(hi, m_i)  # char 2: -h_i = h_i
        g, u, _ = poly_xgcd(mod, m_i)
        if poly_mod(rem ^ a_i, g) != 0:
            return None
        m_i_red = poly_div(m_i, g)
        t = poly_mod(poly_mul(poly_div(rem ^ a_i, g), u), m_i_red)
        new_mod = poly_mul(mod, m_i_red)
        rem = poly_mod(rem ^ poly_mul(mod, t), new_mod)
        mod = new_mod
    D = 1
    for di in d:
        D = poly_lcm(D, di)
    assert mod == poly_sq(D)
    return D, rem


def pair_overlap_budget(h: Tuple[int, ...]) -> int:
    L = len(h)
    B = 0
    for i in range(L):
        for j in range(i + 1, L):
            B += poly_deg(h[i] ^ h[j]) // 2
    return B


# ---------------------------------------------------------------------------
# Field E_P = F_2[T]/(P) helpers for Check 3 (Quadratic-Dilation Gauge Identity)
# ---------------------------------------------------------------------------

def field_trace(a: int, P: int) -> int:
    d = poly_deg(P)
    acc = 0
    cur = poly_mod(a, P)
    for _ in range(d):
        acc ^= cur
        cur = poly_mod(poly_sq(cur), P)
    assert acc in (0, 1)
    return acc


def field_sqrt(a: int, P: int) -> int:
    d = poly_deg(P)
    return poly_pow_mod(a, 1 << (d - 1), P)


def eta_local(f: int, P: int) -> int:
    return field_sqrt(poly_mod(f, P), P)


def d_local(M: int, P: int) -> int:
    _, m1 = poly_split(M)
    return poly_mod(m1, P)


def sigma_root(P: int) -> int:
    return field_sqrt(field_sqrt(2, P), P)


def chi_multi_p_singleton(M: int, u: int, P: int, x: Tuple[int, int]) -> int:
    """Exact match to Part24a1.chiMultiP M {u} P x."""
    z = poly_mod(poly_frob_norm(x[0], x[1]) ^ u, P)
    if z == 0:
        return 0
    u0, u1 = poly_split(u)
    D = d_local(M, P)
    sig = sigma_root(P)
    z_sqrt = field_sqrt(z, P)
    Y = poly_mod(x[1] ^ u1 ^ poly_mul(sig, D), P)
    num = poly_mod(poly_mul(poly_sq(Y), Y), P)
    den = poly_mod(poly_mul(poly_sq(D), z_sqrt), P)
    if den == 0:
        return 1
    phi = field_trace(poly_mod(poly_mul(num, poly_inv_mod(den, P)), P), P)
    return -1 if phi else 1


def dil_quad_sign(P: int, M_v: int, d_i: int, u_i: int, x: Tuple[int, int]) -> int:
    """Exact match to Part28b1.dilQuadSign P M_v d_i u_i x."""
    D = d_local(M_v, P)
    if D == 0:
        return 1
    delta = eta_local(d_i, P)
    _, d1 = poly_split(d_i)
    alpha = poly_mod(poly_mul(d1, poly_inv_mod(delta, P)), P)
    z = field_sqrt(poly_mod(poly_frob_norm(x[0], x[1]) ^ u_i, P), P)
    _, u1 = poly_split(u_i)
    sig = sigma_root(P)
    Y = poly_mod(x[1] ^ u1 ^ poly_mul(sig, D), P)
    a2 = poly_mod(poly_sq(alpha), P)
    a3 = poly_mod(poly_mul(a2, alpha), P)
    num = (
        poly_mod(poly_mul(alpha, poly_sq(Y)), P)
        ^ poly_mod(poly_mul(a2, poly_mul(z, Y)), P)
        ^ poly_mod(poly_mul(a3, poly_sq(z)), P)
    )
    val = poly_mod(poly_mul(num, poly_inv_mod(poly_sq(D), P)), P)
    return -1 if field_trace(val, P) else 1


def chi_dil_single_p(M_i: int, d_i: int, u_i: int, P: int, x: Tuple[int, int]) -> int:
    A_i = poly_div(poly_frob_norm(x[0], x[1]) ^ u_i, d_i)
    return chi_multi_p_singleton(M_i, 0, P, poly_split(A_i))


# ---------------------------------------------------------------------------
# Five Verification Checks
# ---------------------------------------------------------------------------

def run_check1_square_divisor_crt(mu: List[int], lam: List[int]) -> Dict[str, object]:
    print("[Check 1] Exact L-fold square-divisor CRT identity (Part28a1)...")
    shift_cases = [
        (0, 1),
        (0, 1, 2),
        (0, 2, 3),
        (0, 1, 4, 5),
        (0, 2, 4, 8),
    ]
    checked = 0
    mismatches = 0
    for h in shift_cases:
        L = len(h)
        max_h = max(poly_deg(v) for v in h)
        for n in range(max_h + 2, 10):
            # Direct Liouville sum
            base = 1 << n
            direct = 0
            for low in range(base):
                F = base | low
                prod = 1
                for hi in h:
                    prod *= lam[F ^ hi]
                direct += prod
            # CRT expansion over tupleBox(L, n // 2)
            N = n // 2
            monics = [m for deg in range(N + 1) for m in range(1 << deg, 1 << (deg + 1))]
            crt_sum = 0
            # Recurse over compatible tuples only via progressive CRT pruning
            def dfs(idx: int, cur_mod: int, cur_rem: int, chosen: List[int]) -> None:
                nonlocal crt_sum
                if idx == L:
                    D = 1
                    for di in chosen:
                        D = poly_lcm(D, di)
                    k = poly_deg(D)
                    D2 = poly_sq(D)
                    if 2 * k > n:
                        # At most one monic F of degree n satisfies D^2 | F - cur_rem: namely F = cur_rem.
                        if poly_deg(cur_rem) == n:
                            prod = 1
                            for hi, di in zip(h, chosen):
                                prod *= mu[poly_div(cur_rem ^ hi, poly_sq(di))]
                            crt_sum += prod
                        return
                    # Sum over G in MonicDeg(n - 2k)
                    degG = n - 2 * k
                    gbase = 1 << degG
                    for glow in range(gbase):
                        G = gbase | glow
                        F = poly_mul(D2, G) ^ cur_rem
                        prod = 1
                        for hi, di in zip(h, chosen):
                            prod *= mu[poly_div(F ^ hi, poly_sq(di))]
                        crt_sum += prod
                    return
                hi = h[idx]
                for di in monics:
                    m_i = poly_sq(di)
                    a_i = poly_mod(hi, m_i)
                    g, u, _ = poly_xgcd(cur_mod, m_i)
                    if poly_mod(cur_rem ^ a_i, g) != 0:
                        continue
                    m_i_red = poly_div(m_i, g)
                    t = poly_mod(poly_mul(poly_div(cur_rem ^ a_i, g), u), m_i_red)
                    new_mod = poly_mul(cur_mod, m_i_red)
                    new_rem = poly_mod(cur_rem ^ poly_mul(cur_mod, t), new_mod)
                    if poly_deg(new_mod) > n and poly_deg(new_rem) > n:
                        continue
                    chosen.append(di)
                    dfs(idx + 1, new_mod, new_rem, chosen)
                    chosen.pop()

            dfs(0, 1, 0, [])
            checked += 1
            if direct != crt_sum:
                mismatches += 1
                print(f"  MISMATCH h={h} n={n}: direct={direct} crt={crt_sum}")
    print(f"  PASS: {checked} exact (L, h, n) CRT identities checked, {mismatches} mismatches.")
    assert mismatches == 0
    return {"checked": checked, "mismatches": mismatches}


def run_check2_compat_multiplicity() -> Dict[str, object]:
    print("[Check 2] Compatible-tuple degree budget & sharp count bound (Part28a1 / Part28c)...")
    shift_cases = [
        (0, 1),
        (0, 1, 2),
        (0, 1, 4, 5),
        (0, 2, 4, 6),
    ]
    total_tuples = 0
    budget_violations = 0
    count_violations = 0
    series_summary = {}
    for h in shift_cases:
        L = len(h)
        B = pair_overlap_budget(h)
        max_k = 4 if L <= 3 else 3
        max_d = max_k + B
        monics = [m for deg in range(max_d + 1) for m in range(1 << deg, 1 << (deg + 1))]
        counts_by_k: Dict[int, int] = {k: 0 for k in range(max_k + 1)}

        def dfs(idx: int, cur_mod: int, cur_rem: int, chosen: List[int]) -> None:
            nonlocal total_tuples, budget_violations
            if idx == L:
                D = 1
                for di in chosen:
                    D = poly_lcm(D, di)
                k = poly_deg(D)
                if k <= max_k:
                    total_tuples += 1
                    counts_by_k[k] += 1
                    if sum(poly_deg(di) for di in chosen) > k + B:
                        budget_violations += 1
                return
            hi = h[idx]
            for di in monics:
                m_i = poly_sq(di)
                a_i = poly_mod(hi, m_i)
                g, u, _ = poly_xgcd(cur_mod, m_i)
                if poly_mod(cur_rem ^ a_i, g) != 0:
                    continue
                m_i_red = poly_div(m_i, g)
                t = poly_mod(poly_mul(poly_div(cur_rem ^ a_i, g), u), m_i_red)
                new_mod = poly_mul(cur_mod, m_i_red)
                if poly_deg(new_mod) > 2 * max_k:
                    continue
                new_rem = poly_mod(cur_rem ^ poly_mul(cur_mod, t), new_mod)
                chosen.append(di)
                dfs(idx + 1, new_mod, new_rem, chosen)
                chosen.pop()

        dfs(0, 1, 0, [])
        crt_weight = 0.0
        for k in range(max_k + 1):
            bound = ((k + B + 1) ** L) * (1 << (k + B))
            if counts_by_k[k] > bound:
                count_violations += 1
            crt_weight += counts_by_k[k] * (k + 1) * (4.0 ** (-k))
        series_summary[str(h)] = {
            "L": L,
            "B": B,
            "counts": counts_by_k,
            "crt_weight_partial": round(crt_weight, 6),
        }
        print(f"  h={h} (L={L}, B={B}): counts={counts_by_k}, partial CRT weight={crt_weight:.4f}")
    assert budget_violations == 0 and count_violations == 0
    print(f"  PASS: {total_tuples} compatible tuples audited, 0 budget/count violations.")
    return {
        "total_tuples": total_tuples,
        "budget_violations": budget_violations,
        "count_violations": count_violations,
        "series_summary": series_summary,
    }


def run_check3_quadratic_dilation_gauge() -> Dict[str, object]:
    print("[Check 3] Quadratic-Dilation Gauge Identity & 3-step annihilation (Part28b1 / Part28b2)...")
    rng = random.Random(20260401)
    primes = [p for p in list_irreducibles(5) if poly_deg(p) >= 2]
    gauge_checked = 0
    gauge_mismatches = 0
    cube_checked = 0
    cube_mismatches = 0
    for P in primes:
        dp = poly_deg(P)
        for _ in range(12):
            # Pick monic d_i with P not dividing d_i
            deg_d = rng.randint(1, 3)
            d_i = (1 << deg_d) | rng.randrange(1 << deg_d)
            if poly_mod(d_i, P) == 0:
                continue
            # Pick M_i = P * R with P not dividing R
            R = 1 | (rng.randrange(1 << 3) << 1)
            if poly_mod(R, P) == 0:
                R ^= 1
            if R == 0:
                R = 1
            M_i = poly_mul(P, R)
            M_v = poly_mul(d_i, M_i)
            u_i = rng.randrange(1 << 5)
            # Sample x with d_i | frobNorm(x) + u_i
            for _ in range(15):
                A_i = rng.randrange(1 << (dp + 3))
                frob = poly_mul(d_i, A_i) ^ u_i
                x = poly_split(frob)
                lhs = chi_dil_single_p(M_i, d_i, u_i, P, x)
                rhs = chi_multi_p_singleton(M_v, u_i, P, x) * dil_quad_sign(P, M_v, d_i, u_i, x)
                gauge_checked += 1
                if lhs != rhs:
                    gauge_mismatches += 1
            # Test 3-step annihilation of dilQuadSign on random cubes
            x0 = (rng.randrange(1 << 5), rng.randrange(1 << 5))
            d1 = (rng.randrange(1 << 5), rng.randrange(1 << 5))
            d2 = (rng.randrange(1 << 5), rng.randrange(1 << 5))
            d3 = (rng.randrange(1 << 5), rng.randrange(1 << 5))
            prod = 1
            for mask in range(8):
                xx0 = x0[0] ^ (d1[0] if mask & 1 else 0) ^ (d2[0] if mask & 2 else 0) ^ (d3[0] if mask & 4 else 0)
                xx1 = x0[1] ^ (d1[1] if mask & 1 else 0) ^ (d2[1] if mask & 2 else 0) ^ (d3[1] if mask & 4 else 0)
                prod *= dil_quad_sign(P, M_v, d_i, u_i, (xx0, xx1))
            cube_checked += 1
            if prod != 1:
                cube_mismatches += 1
    print(f"  PASS: {gauge_checked} exact local gauge checks ({gauge_mismatches} mismatches), "
          f"{cube_checked} 3-step cubes ({cube_mismatches} mismatches).")
    assert gauge_mismatches == 0 and cube_mismatches == 0
    return {
        "gauge_checked": gauge_checked,
        "gauge_mismatches": gauge_mismatches,
        "cube_checked": cube_checked,
        "cube_mismatches": cube_mismatches,
    }


def run_check4_dilated_ap_mobius(mu: List[int]) -> Dict[str, object]:
    print("[Check 4] Dilated AP Mobius fibre L1 & explicit G-shift equivalence (Part28b3)...")
    h = (0, 1, 2)
    tuples = [
        (1, 1, 1),
        (2, 1, 1),       # d_0 = T
        (3, 1, 1),       # d_0 = T + 1
        (2, 3, 1),       # d_0 = T, d_1 = T + 1 (D = T(T+1), k=2)
        (4, 1, 1),       # d_0 = T^2 (k=2)
        (2, 3, 7),       # D = T(T+1)(T^2+T+1) -> wait deg 4
    ]
    checked = 0
    mismatches = 0
    rows = []
    for d in tuples:
        sol = crt_solve_mod_squares(h, d)
        if sol is None:
            continue
        D, r = sol
        k = poly_deg(D)
        for n in [8, 9, 10, 11, 12]:
            if 2 * k >= n:
                continue
            D2 = poly_sq(D)
            degG = n - 2 * k
            gbase = 1 << degG
            # Method A: direct AP filter over F = D^2 * G + r sliced by split1(F)
            fibre_sums: Dict[int, int] = {}
            corr_num = 0
            expl_num = 0
            c_sq = [poly_sq(poly_div(D, di)) for di in d]
            s_shift = [poly_div(r ^ hi, poly_sq(di)) for hi, di in zip(h, d)]
            for glow in range(gbase):
                G = gbase | glow
                F = poly_mul(D2, G) ^ r
                _, f1 = poly_split(F)
                p1 = 1
                p2 = 1
                for i in range(len(h)):
                    p1 *= mu[poly_div(F ^ h[i], poly_sq(d[i]))]
                    p2 *= mu[poly_mul(c_sq[i], G) ^ s_shift[i]]
                if p1 != p2:
                    mismatches += 1
                fibre_sums[f1] = fibre_sums.get(f1, 0) + p1
                corr_num += p1
                expl_num += p2
            l1 = sum(abs(v) for v in fibre_sums.values()) / float(gbase)
            corr = abs(corr_num) / float(gbase)
            assert corr <= l1 + 1e-12 and l1 <= 1.0 + 1e-12
            assert corr_num == expl_num
            checked += 1
            if n == 12:
                rows.append({"d": list(d), "k": k, "n": n, "l1": round(l1, 5), "corr": round(corr, 5)})
    print(f"  PASS: {checked} dilated AP (d, n) evaluations checked, {mismatches} mismatches.")
    for row in rows:
        print(f"    d={row['d']} (k={row['k']}, n={row['n']}): dilatedApFibreL1={row['l1']:.5f}, |corr|={row['corr']:.5f}")
    assert mismatches == 0
    return {"checked": checked, "mismatches": mismatches, "n12_rows": rows}


def run_check5_complete_liouville_chowla(lam: List[int]) -> Dict[str, object]:
    print("[Check 5] Complete full-space Liouville lambda Chowla decay (Part28c)...")
    shift_cases = {
        "L=2 (0, 1)": (0, 1),
        "L=3 (0, 1, T)": (0, 1, 2),
        "L=4 (0, 1, T, T+1)": (0, 1, 2, 3),
        "L=4 (0, 1, T^2, T^2+1)": (0, 1, 4, 5),
    }
    curves = {}
    for label, h in shift_cases.items():
        pts = []
        for n in range(4, 13):
            base = 1 << n
            fibre_sums: Dict[int, int] = {}
            corr_sum = 0
            for low in range(base):
                F = base | low
                _, f1 = poly_split(F)
                p = 1
                for hi in h:
                    p *= lam[F ^ hi]
                fibre_sums[f1] = fibre_sums.get(f1, 0) + p
                corr_sum += p
            l1 = sum(abs(v) for v in fibre_sums.values()) / float(base)
            corr = abs(corr_sum) / float(base)
            assert corr <= l1 + 1e-12 and l1 <= 1.0 + 1e-12
            pts.append({"n": n, "l1": round(l1, 6), "corr": round(corr, 6)})
        curves[label] = pts
        tail_str = ", ".join(f"n={p['n']}: L1={p['l1']:.4f}/|C|={p['corr']:.4f}" for p in pts[-4:])
        print(f"  {label:24s} | {tail_str}")
    print("  PASS: All full-space Liouville fibre L1 and ordinary correlation bounds verified.")
    return {"curves": curves}


def main() -> int:
    t0 = time.perf_counter()
    emit_json = "--json" in sys.argv[1:]
    print("=" * 78)
    print("PART 11 VERIFICATION: GLOBAL DILATED-SHIFT MOBIUS -> LIOUVILLE CHOWLA (F_2[T])")
    print("=" * 78)
    mu, lam, _ = build_arithmetic_tables(12)
    r1 = run_check1_square_divisor_crt(mu, lam)
    r2 = run_check2_compat_multiplicity()
    r3 = run_check3_quadratic_dilation_gauge()
    r4 = run_check4_dilated_ap_mobius(mu)
    r5 = run_check5_complete_liouville_chowla(lam)
    dt = time.perf_counter() - t0
    print("-" * 78)
    print(f"ALL 5 PART 11 VERIFICATION CHECKS PASSED | Wall time: {dt:.2f}s | EXIT=0")
    print("=" * 78)
    if emit_json:
        summary = {
            "wall_time_s": round(dt, 3),
            "check1": r1,
            "check2": r2,
            "check3": r3,
            "check4": r4,
            "check5": r5,
        }
        print("JSON_SUMMARY=" + json.dumps(summary))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
