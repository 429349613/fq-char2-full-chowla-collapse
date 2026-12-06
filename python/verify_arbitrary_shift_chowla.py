#!/usr/bin/env python3
"""Pure-stdlib verification of Subsections 7.7-7.8 (complete arbitrary-shift Char-2 Chowla).

Covers:
1. Suite 1A: Exact 3-step Frobenius-norm cubic phase annihilation (3! = 6 = 0 mod 2)
   across q_P = 8, 16, 32, 64 and |U| = 1, 2, 3; 2nd-difference non-vanishing
   witnesses; and generalized (k+1)-step FN local Walsh bound <= 2^{k+1} * ell * q_P
   for k = 1..4 (plus stabilizer degeneracy witness).
2. Suite 1B: Real twin-large-prime fibre Multi-Fibre VdC verification (p1 + p2 > box_dim)
   for (0, T), (0, 1, T), (0, 1, T, T^2+1) across odd n = 2m + 1 and even n = 2m
   (K = 1, 2, 3), checking Phi^inf constancy, Y0 invariance, 3-step indicator error,
   local Walsh bounds, and Theorem 7.8 analytic inequalities.
3. Suite 1C: Exact F_2[T] twin-large-prime density census (d = 10..16) and exhaustive
   fibrewise L^1 censuses (n = 11..16, odd & even) across (0, T), (0, 1, T),
   (0, 1, T, T+1) [exact mod-T^2 vanishing], (0, 1, T, T^2+1), and (0, T, T^3).
"""

from __future__ import annotations

import math
import time
from functools import lru_cache


def mobius_int(n: int) -> int:
    if n == 1:
        return 1
    d, cnt = 2, 0
    while d * d <= n:
        if n % d == 0:
            n //= d
            if n % d == 0:
                return 0
            cnt += 1
        d += 1
    if n > 1:
        cnt += 1
    return -1 if (cnt & 1) else 1


@lru_cache(maxsize=None)
def pi_q(q: int, d: int) -> int:
    s = sum(mobius_int(d // k) * (q ** k) for k in range(1, d + 1) if d % k == 0)
    assert s % d == 0
    return s // d


def p2_deg(a: int) -> int:
    return a.bit_length() - 1


def p2_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def p2_divmod(a: int, b: int):
    db = b.bit_length() - 1
    q = 0
    while a.bit_length() - 1 >= db:
        sh = a.bit_length() - 1 - db
        q ^= 1 << sh
        a ^= b << sh
    return q, a


def p2_mod(a: int, b: int) -> int:
    db = b.bit_length() - 1
    while a.bit_length() - 1 >= db:
        a ^= b << (a.bit_length() - 1 - db)
    return a


def p2_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, p2_mod(a, b)
    return a


def p2_sq(a: int) -> int:
    res = 0
    bit = 0
    while a:
        if a & 1:
            res |= 1 << (2 * bit)
        a >>= 1
        bit += 1
    return res


def p2_deriv(a: int) -> int:
    res = 0
    bit = 1
    a >>= 1
    while a:
        if a & 1:
            res |= 1 << (bit - 1)
        a >>= 2
        bit += 2
    return res


def is_irred_f2(p: int) -> bool:
    d = p2_deg(p)
    if d <= 0:
        return False
    if d == 1:
        return True
    x = 2
    for _ in range(1, d // 2 + 1):
        x = p2_mod(p2_sq(x), p)
        if p2_gcd(p, x ^ 2) != 1:
            return False
    return True


def mobius_f2(f: int) -> int:
    if f == 0:
        return 0
    if f == 1:
        return 1
    if p2_gcd(f, p2_deriv(f)) != 1:
        return 0
    rem = f
    omega = 0
    x = 2
    k = 1
    while rem > 1 and 2 * k <= p2_deg(rem):
        x = p2_mod(p2_sq(x), rem)
        h = p2_gcd(rem, x ^ 2)
        if h > 1:
            omega += p2_deg(h) // k
            rem, _ = p2_divmod(rem, h)
            x = p2_mod(x, rem)
        k += 1
    if rem > 1:
        omega += 1
    return -1 if (omega & 1) else 1


def split_ab(poly: int):
    a = b = bit = 0
    while poly:
        if poly & 1:
            a |= 1 << bit
        if poly & 2:
            b |= 1 << bit
        poly >>= 2
        bit += 1
    return a, b


def gf_mul(a: int, b: int, mod: int, deg: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & (1 << deg):
            a ^= mod
        b >>= 1
    return res


def gf_pow(a: int, e: int, mod: int, deg: int) -> int:
    res = 1
    base = a
    while e:
        if e & 1:
            res = gf_mul(res, base, mod, deg)
        base = gf_mul(base, base, mod, deg)
        e >>= 1
    return res


def gf_inv(a: int, mod: int, deg: int) -> int:
    return gf_pow(a, (1 << deg) - 2, mod, deg)


def gf_trace(a: int, mod: int, deg: int) -> int:
    t = 0
    cur = a
    for _ in range(deg):
        t ^= cur
        cur = gf_mul(cur, cur, mod, deg)
    return t & 1


def fwht_2d_max(table, q_p: int) -> int:
    rows = [list(r) for r in table]
    for r in rows:
        h = 1
        while h < q_p:
            for i in range(0, q_p, 2 * h):
                for j in range(i, i + h):
                    x, y = r[j], r[j + h]
                    r[j] = x + y
                    r[j + h] = x - y
            h <<= 1
    h = 1
    while h < q_p:
        for i in range(0, q_p, 2 * h):
            for j in range(i, i + h):
                r1, r2 = rows[j], rows[j + h]
                for c in range(q_p):
                    x, y = r1[c], r2[c]
                    r1[c] = x + y
                    r2[c] = x - y
        h <<= 1
    return max(abs(v) for r in rows for v in r)


IRRED_F2 = {
    3: 0b1011,
    4: 0b10011,
    5: 0b100101,
    6: 0b1000011,
}


def verify_suite_1a() -> tuple[int, int, float]:
    """Check 3-step FN cubic phase annihilation, 2nd-diff non-vanishing, and (k+1)-step Walsh bounds."""
    diff3_checks = 0
    diff2_witnesses = 0
    walsh_checks = 0
    stab_degen_witness = 0.0

    for deg in (3, 4, 5, 6):
        mod = IRRED_F2[deg]
        q_p = 1 << deg
        inv = [0] + [gf_inv(x, mod, deg) for x in range(1, q_p)]
        tr = [gf_trace(x, mod, deg) for x in range(q_p)]
        cube = [gf_mul(gf_mul(x, x, mod, deg), x, mod, deg) for x in range(q_p)]
        sig2 = gf_pow(2, 1 << (deg - 1), mod, deg)
        sig = gf_pow(sig2, 1 << (deg - 1), mod, deg)
        d_val = 3 % q_p
        d2_inv = gf_inv(gf_mul(d_val, d_val, mod, deg), mod, deg)
        sig_d = gf_mul(sig, d_val, mod, deg)

        for ell, shifts in [(1, [(0, 0)]), (2, [(0, 0), (1, 0)]), (3, [(0, 0), (1, 0), (sig2, 1)])]:
            pole_set = {e for e, _ in shifts}
            chi = [[0] * q_p for _ in range(q_p)]
            for a in range(q_p):
                for b in range(q_p):
                    u = a ^ gf_mul(sig2, b, mod, deg)
                    ok = True
                    ph = 0
                    for eta, sj in shifts:
                        ux = u ^ eta
                        if ux == 0:
                            ok = False
                            break
                        y = b ^ sig_d ^ sj
                        ph ^= tr[gf_mul(gf_mul(cube[y], d2_inv, mod, deg), inv[ux], mod, deg)]
                    if ok:
                        chi[a][b] = -1 if ph else 1

            neg2 = 0
            for s1, s2 in [(1, 2), (1, 3), (2, 3)]:
                d1a = gf_mul(sig2, s1, mod, deg)
                d2a = gf_mul(sig2, s2, mod, deg)
                for a in range(q_p):
                    for b in range(q_p):
                        u = a ^ gf_mul(sig2, b, mod, deg)
                        pr2 = (chi[a][b] * chi[a ^ d1a][b ^ s1]
                               * chi[a ^ d2a][b ^ s2] * chi[a ^ d1a ^ d2a][b ^ s1 ^ s2])
                        if u not in pole_set and pr2 == -1:
                            neg2 += 1
            assert neg2 > 0
            diff2_witnesses += neg2

            s_lim = 4 if deg <= 4 else (3 if deg == 5 else 2)
            for s1 in range(s_lim):
                for s2 in range(s_lim):
                    for s3 in range(s_lim):
                        d1a = gf_mul(sig2, s1, mod, deg)
                        d2a = gf_mul(sig2, s2, mod, deg)
                        d3a = gf_mul(sig2, s3, mod, deg)
                        for a in range(q_p):
                            for b in range(q_p):
                                u = a ^ gf_mul(sig2, b, mod, deg)
                                pr3 = (chi[a][b] * chi[a ^ d1a][b ^ s1]
                                       * chi[a ^ d2a][b ^ s2] * chi[a ^ d1a ^ d2a][b ^ s1 ^ s2]
                                       * chi[a ^ d3a][b ^ s3] * chi[a ^ d1a ^ d3a][b ^ s1 ^ s3]
                                       * chi[a ^ d2a ^ d3a][b ^ s2 ^ s3]
                                       * chi[a ^ d1a ^ d2a ^ d3a][b ^ s1 ^ s2 ^ s3])
                                assert pr3 == (0 if u in pole_set else 1)
                                diff3_checks += 1

            if ell in (1, 2):
                for k in (1, 2, 3, 4):
                    if deg == 6 and k > 3:
                        continue
                    n_trials = 24 if deg <= 4 else (12 if deg == 5 else 6)
                    for tr_i in range(n_trials):
                        outer = []
                        cur_s = set(pole_set)
                        for j in range(k):
                            da = ((tr_i + 1) * (13 * j + 5) + 3 * j) % q_p
                            db = ((tr_i + 2) * (19 * j + 7) + j) % q_p
                            if tr_i == 0 and deg == 4 and ell == 1 and k == 2 and j == 0:
                                da = gf_mul(sig2, 1, mod, deg)
                                db = 1
                            du = da ^ gf_mul(sig2, db, mod, deg)
                            outer.append((da, db))
                            cur_s = cur_s ^ {e ^ du for e in cur_s}
                        s0 = (tr_i % (q_p - 1)) + 1
                        dlast_a = gf_mul(sig2, s0, mod, deg)
                        g = [list(row) for row in chi]
                        for da, db in outer:
                            g = [[g[a][b] * g[a ^ da][b ^ db] for b in range(q_p)] for a in range(q_p)]
                        g = [[g[a][b] * g[a ^ dlast_a][b ^ s0] for b in range(q_p)] for a in range(q_p)]
                        mw = fwht_2d_max(g, q_p)
                        walsh_checks += 1
                        if cur_s:
                            assert mw <= 2 * len(cur_s) * q_p
                            assert mw <= (1 << (k + 1)) * ell * q_p
                        elif deg == 4 and ell == 1 and k == 2:
                            stab_degen_witness = max(stab_degen_witness, mw / q_p)

    assert stab_degen_witness > 0.0
    return diff3_checks, diff2_witnesses + walsh_checks, stab_degen_witness


def phi_inf_doublefrob_f2(f0: int, f1: int, m: int) -> int:
    a, b = split_ab(f0)
    q_ab, _ = p2_divmod(p2_mul(a, b), f1)
    n_poly = p2_mul(q_ab, p2_sq(b))
    _, rem = p2_divmod(n_poly, f0)
    return (rem >> (m - 1)) & 1


def build_local_chi_f2(m_poly: int, p_poly: int, u_list: list, base_f0: int, u_sz: int) -> list:
    p = p2_deg(p_poly)
    q_p = 1 << p
    d_sq = p2_mod(p2_deriv(m_poly), p_poly)
    d_val = gf_pow(d_sq, 1 << (p - 1), p_poly, p)
    sig2 = gf_pow(2, 1 << (p - 1), p_poly, p)
    sig = gf_pow(sig2, 1 << (p - 1), p_poly, p)
    sig_d = gf_mul(sig, d_val, p_poly, p)
    d_sq_inv = gf_inv(d_sq, p_poly, p)
    inv = [0] + [gf_inv(x, p_poly, p) for x in range(1, q_p)]
    tr = [gf_trace(x, p_poly, p) for x in range(q_p)]
    cube = [gf_mul(gf_mul(x, x, p_poly, p), x, p_poly, p) for x in range(q_p)]
    u_mod = []
    for u_poly in u_list:
        ua, ub = split_ab(u_poly)
        uam, ubm = p2_mod(ua, p_poly), p2_mod(ub, p_poly)
        u_mod.append((uam ^ gf_mul(sig2, ubm, p_poly, p), ubm))
    arr = [0] * u_sz
    for low in range(u_sz):
        f0 = base_f0 ^ low
        a, b = split_ab(f0)
        am, bm = p2_mod(a, p_poly), p2_mod(b, p_poly)
        u = am ^ gf_mul(sig2, bm, p_poly, p)
        ok = True
        ph = 0
        for eta, sj in u_mod:
            ux = u ^ eta
            if ux == 0:
                ok = False
                break
            y = bm ^ sig_d ^ sj
            ph ^= tr[gf_mul(gf_mul(cube[y], d_sq_inv, p_poly, p), inv[ux], p_poly, p)]
        arr[low] = (-1 if ph else 1) if ok else 0
    return arr


def verify_suite_1b() -> int:
    """Verify Multi-Fibre FN VdC on 18 real twin-large-prime fibres (odd & even)."""
    irreds = {d: [x for x in range(1 << d, 1 << (d + 1)) if is_irred_f2(x)] for d in range(1, 9)}

    def find_twin_fibre(d: int, p1_min: int, p2_min: int, p_max: int, max_i: int):
        for f1 in range(1 << d, 1 << (d + 1)):
            def large_fac(f):
                for dp in range(min(d - 1, p_max), min(p1_min, p2_min) - 1, -1):
                    if dp < 3 or dp >= d:
                        continue
                    for p_poly in irreds[dp]:
                        if p2_mod(f, p_poly) == 0:
                            q_rem, _ = p2_divmod(f, p_poly)
                            if p2_gcd(q_rem, p_poly) == 1 and p2_gcd(p_poly, 6) == 1:
                                return q_rem, p_poly, dp
                return None

            r1 = large_fac(f1)
            r2 = large_fac(f1 ^ 1)
            if r1 and r2:
                rem1, p1_poly, p1 = r1
                rem2, p2_poly, p2 = r2
                if p1 >= p1_min and p2 >= p2_min and p1 <= p_max and p2 <= p_max and p2_deg(p2_mul(rem1, rem2)) <= max_i:
                    assert p2_gcd(p1_poly, p2_poly) == 1
                    return f1, rem1, p1_poly, p1, rem2, p2_poly, p2
        raise RuntimeError("Twin fibre not found")

    tuple_specs = [
        ([(0, 0), (0, 1)], [0], [0]),
        ([(0, 0), (1, 0), (0, 1)], [0, 1], [0]),
        ([(0, 0), (1, 0), (3, 0), (0, 1)], [0, 1, 3], [0]),
    ]
    configs = [
        ("odd", 7, 0, 5, 5, 7, 3),
        ("odd", 8, 0, 6, 5, 8, 3),
        ("even", 8, 1, 5, 5, 7, 3),
        ("even", 9, 1, 6, 5, 7, 3),
        ("even", 10, 2, 5, 5, 8, 4),
        ("even", 10, 3, 4, 4, 6, 3),
    ]
    step_checks = 0

    for parity, m, cap_k, p1_min, p2_min, p_max, max_i in configs:
        d = m if parity == "odd" else (m - cap_k)
        f1, rem1, p1_poly, p1, rem2, p2_poly, p2 = find_twin_fibre(d, p1_min, p2_min, p_max, max_i)
        r_poly = p2_mul(rem1, rem2)
        i = p2_deg(r_poly)
        if parity == "odd":
            c = 0
            box_dim = m + 1
        else:
            c = (max(0, cap_k - 2) + max(0, cap_k - 1)) if (m % 2 == 0) else (cap_k + max(0, cap_k - 1))
            box_dim = m - c
        assert p1 <= box_dim - 1 and p2 <= box_dim - 1 and 2 * i <= box_dim - 1
        assert p1 + p2 > box_dim
        u_sz = 1 << box_dim
        y0 = [p2_mul(p2_sq(r_poly), w) for w in range(1 << (box_dim - 2 * i))]
        y_p2 = [p2_mul(p2_poly, w) for w in range(1 << (box_dim - p2))]
        y_p1 = [p2_mul(p1_poly, w) for w in range(1 << (box_dim - p1))]
        base_f0 = 0 if parity == "odd" else (1 << m)

        for uv_list, u1, u2 in tuple_specs:
            f_full = [0] * u_sz
            phi_set = set()
            for low in range(u_sz):
                f0 = base_f0 ^ low
                pr = 1
                p_inf_tot = 0
                for u_p, v_p in uv_list:
                    fval = p2_sq(f0 ^ u_p) ^ (p2_sq(f1 ^ v_p) << 1)
                    mv = mobius_f2(fval)
                    if mv == 0:
                        pr = 0
                        break
                    pr *= mv
                    if parity == "even":
                        p_inf_tot ^= phi_inf_doublefrob_f2(f0 ^ u_p, f1 ^ v_p, m)
                f_full[low] = pr
                if parity == "even":
                    phi_set.add(p_inf_tot)
            if parity == "even":
                assert len(phi_set) == 1

            fp1 = build_local_chi_f2(f1, p1_poly, u1, base_f0, u_sz)
            fp2 = build_local_chi_f2(f1 ^ 1, p2_poly, u2, base_f0, u_sz)

            for x in range(u_sz):
                if f_full[x] != 0:
                    fr0 = f_full[x] * fp1[x] * fp2[x]
                    for dy in y0:
                        if f_full[x ^ dy] != 0:
                            assert f_full[x ^ dy] * fp1[x ^ dy] * fp2[x ^ dy] == fr0
                            step_checks += 1

            max_ind_err = 0
            for d0 in y0[:min(len(y0), 4)]:
                for d1 in y_p2[:min(len(y_p2), 4)]:
                    for d2 in y_p2[:min(len(y_p2), 4)]:
                        for d3 in y_p2[:min(len(y_p2), 4)]:
                            bad = 0
                            for x in range(u_sz):
                                pr = 1
                                for e0 in (0, 1):
                                    x0 = x ^ (d0 if e0 else 0)
                                    for e1 in (0, 1):
                                        x1 = x0 ^ (d1 if e1 else 0)
                                        for e2 in (0, 1):
                                            x2 = x1 ^ (d2 if e2 else 0)
                                            pr *= fp2[x2] * fp2[x2 ^ d3]
                                assert pr in (0, 1)
                                if pr == 0:
                                    bad += 1
                            max_ind_err = max(max_ind_err, bad)
                            step_checks += 1
            assert max_ind_err <= 2 * len(u2) * (1 << (box_dim - p2))

            q_p1 = 1 << p1
            sig2_p1 = gf_pow(2, 1 << (p1 - 1), p1_poly, p1)
            s1_etas = set()
            for u_p in u1:
                ua, ub = split_ab(u_p)
                s1_etas.add(p2_mod(ua, p1_poly) ^ gf_mul(sig2_p1, p2_mod(ub, p1_poly), p1_poly, p1))
            y0_cands = y0[1:min(len(y0), 4)]
            if len(y_p2) >= 16:
                triples = [(y_p2[1], y_p2[2], y_p2[4]), (y_p2[1], y_p2[2], y_p2[8]),
                           (y_p2[1], y_p2[4], y_p2[8]), (y_p2[2], y_p2[4], y_p2[8])]
            elif len(y_p2) >= 8:
                triples = [(y_p2[1], y_p2[2], y_p2[4]), (y_p2[1], y_p2[2], None), (y_p2[2], y_p2[4], None)]
            elif len(y_p2) >= 4:
                triples = [(y_p2[1], y_p2[2], None), (y_p2[1], None, None), (y_p2[2], None, None)]
            else:
                triples = [(y_p2[1], None, None)]

            c32_checked = 0
            for d0 in y0_cands:
                for d1, d2, d3 in triples:
                    dvs = [v for v in (d0, d1, d2, d3) if v is not None]
                    cur_s = set(s1_etas)
                    for dv in dvs:
                        da, db = split_ab(dv)
                        du = p2_mod(da, p1_poly) ^ gf_mul(sig2_p1, p2_mod(db, p1_poly), p1_poly, p1)
                        cur_s = cur_s ^ {e ^ du for e in cur_s}
                    if not cur_s:
                        continue
                    g_prod = list(fp1)
                    for dv in dvs:
                        g_prod = [g_prod[x] * g_prod[x ^ dv] for x in range(u_sz)]
                    ub_local = (1 << (len(dvs) + 1)) * len(u1) * q_p1
                    for d4 in y_p1[1:]:
                        c32 = abs(sum(g_prod[x] * g_prod[x ^ d4] for x in range(u_sz)))
                        assert c32 <= ub_local
                        c32_checked += 1
                        step_checks += 1
            assert c32_checked > 0

            s_box = abs(sum(f_full))
            l1, l2 = len(u1), len(u2)
            rhs_ind = 2.0 * l2 * (2.0 ** (-p2))
            rhs_p1 = ((32 * l1 + 1) * (2.0 ** (-(box_dim - p1)))
                      + 16 * l1 * (2.0 ** (-p1) + 2.0 ** (-(box_dim - 2 * i)) + 2.0 ** (-(box_dim - p2))))
            assert (s_box / u_sz) ** 16 <= rhs_ind + math.sqrt(rhs_p1) + 1e-9

    return step_checks


def verify_suite_1c() -> tuple[list, dict, int]:
    """Exhaustive F_2[T] twin-large-prime density (d=10..16) and mixed-shift L^1 censuses (n=11..16)."""
    irreds_by_d = {d: [c for c in range(1 << d, 1 << (d + 1)) if is_irred_f2(c)] for d in range(1, 9)}
    twin_rows = []
    for d in (10, 12, 14, 16):
        n_sz = 1 << d
        rem = list(range(n_sz, 2 * n_sz))
        pmax = [0] * n_sz
        for deg in range(1, d // 2 + 1):
            base = 1 << (d - deg)
            for p in irreds_by_d[deg]:
                for v in range(base, 2 * base):
                    idx = p2_mul(p, v) - n_sz
                    while p2_mod(rem[idx], p) == 0:
                        rem[idx], _ = p2_divmod(rem[idx], p)
                        pmax[idx] = max(pmax[idx], deg)
        for idx in range(n_sz):
            if rem[idx] > 1:
                pmax[idx] = max(pmax[idx], p2_deg(rem[idx]))
        half = d // 2
        c_twin = sum(1 for idx in range(n_sz) if pmax[idx] > half and pmax[idx ^ 1] > half)
        assert all(pmax[idx] + pmax[idx ^ 1] > d for idx in range(n_sz) if pmax[idx] > half and pmax[idx ^ 1] > half)
        twin_rows.append((d, c_twin / n_sz))

    mu_tbl = {}
    sieve_checks = 0
    for n in range(11, 17):
        n_sz = 1 << n
        rem = list(range(n_sz, 2 * n_sz))
        om = bytearray(n_sz)
        sqf = bytearray([1] * n_sz)
        for deg in range(1, n // 2 + 1):
            base = 1 << (n - deg)
            for p in irreds_by_d[deg]:
                for v in range(base, 2 * base):
                    idx = p2_mul(p, v) - n_sz
                    if sqf[idx]:
                        q1, r1 = p2_divmod(rem[idx], p)
                        assert r1 == 0
                        if p2_mod(q1, p) == 0:
                            sqf[idx] = 0
                        else:
                            rem[idx] = q1
                            om[idx] += 1
        arr = [0] * n_sz
        for idx in range(n_sz):
            if sqf[idx]:
                o = om[idx] + (1 if rem[idx] > 1 else 0)
                arr[idx] = -1 if (o & 1) else 1
        mu_tbl[n] = arr
        for k in range(60):
            idx = (k * 997 + 17) % n_sz
            assert arr[idx] == mobius_f2(n_sz + idx)
            sieve_checks += 1

    sq_tbl = [p2_sq(x) for x in range(1 << 9)]
    mixed_tuples = [
        ("(0, T)", (0, 2)),
        ("(0, 1, T)", (0, 1, 2)),
        ("(0, 1, T, T+1)", (0, 1, 2, 3)),
        ("(0,1,T,T^2+1)", (0, 1, 2, 5)),
        ("(0, T, T^3)", (0, 2, 8)),
    ]
    census = {name: [] for name, _ in mixed_tuples}

    def sum_tuple(arr, f0_sqs, f1_range, offset, hs):
        l1 = 0
        cnt = 0
        nf0 = len(f0_sqs)
        if len(hs) == 2:
            h0, h1 = hs
            for f1 in f1_range:
                tf1 = (sq_tbl[f1] << 1) - offset
                s = sum(arr[f0s ^ tf1 ^ h0] * arr[f0s ^ tf1 ^ h1] for f0s in f0_sqs)
                l1 += abs(s)
                cnt += nf0
        elif len(hs) == 3:
            h0, h1, h2 = hs
            for f1 in f1_range:
                tf1 = (sq_tbl[f1] << 1) - offset
                s = sum(arr[f0s ^ tf1 ^ h0] * arr[f0s ^ tf1 ^ h1] * arr[f0s ^ tf1 ^ h2] for f0s in f0_sqs)
                l1 += abs(s)
                cnt += nf0
        else:
            h0, h1, h2, h3 = hs
            for f1 in f1_range:
                tf1 = (sq_tbl[f1] << 1) - offset
                s = sum(
                    arr[f0s ^ tf1 ^ h0] * arr[f0s ^ tf1 ^ h1] * arr[f0s ^ tf1 ^ h2] * arr[f0s ^ tf1 ^ h3]
                    for f0s in f0_sqs
                )
                l1 += abs(s)
                cnt += nf0
        return l1 / cnt

    for n in range(11, 17):
        n_sz = 1 << n
        m = n // 2
        if n % 2 == 1:
            f0_sqs = [sq_tbl[x] for x in range(1 << (m + 1))]
            f1_range = range(1 << m, 1 << (m + 1))
            offset = n_sz
        else:
            f0_sqs = [sq_tbl[x] for x in range(1 << m)]
            f1_range = range(0, 1 << m)
            offset = 0
        for name, hs in mixed_tuples:
            val = sum_tuple(mu_tbl[n], f0_sqs, f1_range, offset, hs)
            if name == "(0, 1, T, T+1)":
                assert val == 0.0
            census[name].append((n, val))

    return twin_rows, census, sieve_checks


def main() -> int:
    t0 = time.perf_counter()
    c1a, c1a_extra, degen = verify_suite_1a()
    c1b = verify_suite_1b()
    twin_rows, census, c1c = verify_suite_1c()
    wall = time.perf_counter() - t0
    total = c1a + c1a_extra + c1b + c1c
    print(f"Arbitrary-shift Char-2 Chowla Suite PASS: {total:,} exact checks (0 mismatches, "
          f"stab_degen={degen:.2f}*q_P, d16_twin={twin_rows[-1][1]*100:.2f}%, wall={wall:.2f}s)")
    assert wall <= 30.0
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
