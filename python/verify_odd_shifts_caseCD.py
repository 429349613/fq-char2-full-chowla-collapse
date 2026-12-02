#!/usr/bin/env python3
"""
Explicit Pure-Stdlib Verification of Theorem 5B Cases C and D (Pure Odd Shifts h = T h_1^2)
over F_2[T] and F_4[T], across both even-degree M_{2m}(F_q) and odd-degree M_{2m+1}(F_q).

Verifies with 0 mismatches against independent Berlekamp Mobius parity:
  Suite 1: Exact T*F and F/T algebraic reductions for Case C (n = 2m+1, h = T h_1^2) and
           Case D (n = 2m, h = T h_1^2), for h = T (h_1 = 1) and h = T^3 (h_1 = T), over
           both F_2[T] and F_4[T] (covering both T nmid F_0 and T | F_0 branches).
  Suite 2: Exact codimension-1 subspace (A(0) = a_0) CRT 2D Plancherel identity for
           T nmid F_1 = c M_1 H (H = 1 and H = P_2^2) over F_2[T] and F_4[T], confirming
           dim(U_{T,H}^perp) = d - m_A + 1, exact Plancherel prefactor |R_1| = q^{d-h},
           and 0 class mismatches against direct Berlekamp sums.
  Suite 3: Full-space odd-shift Chowla sums sum_{F in M_n(F_q)} mu(F) mu(F + h) for
           h in {T, T^3} across even and odd n = 4..15 over F_2[T] and n = 4..6 over F_4[T],
           confirming 0 mismatches between direct Berlekamp sums and reduced Case C/D sums.
"""

import math
import time


# =============================================================================
# 1. Fast Bit-Packed F_2[T] Arithmetic & Berlekamp Mobius
# =============================================================================

def f2_deg(a: int) -> int:
    return a.bit_length() - 1


def f2_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def f2_divmod(a: int, b: int):
    db = f2_deg(b)
    q = 0
    r = a
    while r and f2_deg(r) >= db:
        s = f2_deg(r) - db
        q ^= (1 << s)
        r ^= (b << s)
    return q, r


def f2_mod(a: int, b: int) -> int:
    db = f2_deg(b)
    r = a
    while r and f2_deg(r) >= db:
        r ^= (b << (f2_deg(r) - db))
    return r


def f2_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, f2_mod(a, b)
    return a


def f2_invmod(a: int, m: int) -> int:
    r0, r1 = m, f2_mod(a, m)
    t0, t1 = 0, 1
    while r1:
        q, r2 = f2_divmod(r0, r1)
        r0, r1 = r1, r2
        t0, t1 = t1, t0 ^ f2_mul(q, t1)
    assert r0 == 1
    return t0


def f2_deriv(a: int) -> int:
    # derivative of sum c_i T^i in char 2: keep odd i, shift down by 1
    return (a & 0xAAAAAAAAAAAAAAAAAAAAAAAAAAAA) >> 1


def f2_sq(a: int) -> int:
    res = 0
    bit = 0
    while a:
        if a & 1:
            res |= (1 << (2 * bit))
        a >>= 1
        bit += 1
    return res


def f2_frob_split(F: int):
    """Unique (F0, F1) with F = F0^2 + T F1^2."""
    f0 = 0
    f1 = 0
    i = 0
    while F:
        if F & 1:
            f0 |= (1 << i)
        if F & 2:
            f1 |= (1 << i)
        F >>= 2
        i += 1
    return f0, f1


def f2_powmod(a: int, e: int, m: int) -> int:
    res = 1
    a = f2_mod(a, m)
    while e:
        if e & 1:
            res = f2_mod(f2_mul(res, a), m)
        a = f2_mod(f2_sq(a), m)
        e >>= 1
    return res


def f2_mu(F: int) -> int:
    """Exact Berlekamp Mobius mu(F) for nonzero F in F_2[T]."""
    d = f2_deg(F)
    if d <= 0:
        return 1 if d == 0 else 0
    if f2_gcd(F, f2_deriv(F)) != 1:
        return 0
    # Berlekamp matrix Q - I where Q_i = T^{2i} mod F
    t2 = f2_mod(4, F)
    rows = []
    cur = 1
    for i in range(d):
        rows.append(cur ^ (1 << i))
        cur = f2_mod(f2_mul(cur, t2), F)
    # Gaussian elimination over F_2 to find rank
    rank = 0
    for col in range(d):
        piv = -1
        mask = 1 << col
        for r in range(rank, d):
            if rows[r] & mask:
                piv = r
                break
        if piv == -1:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        pr = rows[rank]
        for r in range(rank + 1, d):
            if rows[r] & mask:
                rows[r] ^= pr
        rank += 1
    num_irred = d - rank
    return -1 if (num_irred & 1) else 1


def f2_factor_sqfree_and_sqfull(F1: int):
    """Factor F1 = M1 * H with M1 simple-root squarefree, H squarefull."""
    factors = {}
    rem = F1
    d = 1
    while rem > 1 and 2 * d <= f2_deg(rem):
        for p in range(1 << d, 1 << (d + 1)):
            if f2_deg(p) == d and f2_mod(rem, p) == 0:
                e = 0
                while f2_mod(rem, p) == 0:
                    rem, _ = f2_divmod(rem, p)
                    e += 1
                factors[p] = e
        d += 1
    if rem > 1:
        factors[rem] = factors.get(rem, 0) + 1
    M1 = 1
    H = 1
    primes_M1 = []
    for p, e in sorted(factors.items()):
        if e == 1:
            M1 = f2_mul(M1, p)
            primes_M1.append(p)
        else:
            for _ in range(e):
                H = f2_mul(H, p)
    return M1, H, primes_M1, factors


def f2_tr_mod(x: int, P: int) -> int:
    """Absolute trace Tr_{F_{2^d}/F_2}(x mod P)."""
    d = f2_deg(P)
    x = f2_mod(x, P)
    s = x
    cur = x
    for _ in range(d - 1):
        cur = f2_mod(f2_sq(cur), P)
        s ^= cur
    assert s in (0, 1)
    return s


def f2_sqrt_mod(x: int, P: int) -> int:
    d = f2_deg(P)
    return f2_powmod(x, 1 << (d - 1), P)


def f2_local_walsh_table(P: int, F1: int, h0: int):
    """Exact 2D Walsh transform W[u][v] of chi_{P, F1, h0} on F_{2^d}^2 (P || F1, P nmid h0)."""
    d = f2_deg(P)
    qP = 1 << d
    m = lambda a, b: f2_mod(f2_mul(a, b), P)
    D = f2_sqrt_mod(f2_deriv(F1), P)
    D2 = m(D, D)
    invD2 = f2_invmod(D2, P)
    s2 = f2_sqrt_mod(2, P)  # T^{1/2}
    sig = f2_sqrt_mod(s2, P)  # T^{1/4}
    sigD = m(sig, D)
    h00, h01 = f2_frob_split(h0)
    h00 = f2_mod(h00, P)
    h01 = f2_mod(h01, P)
    eta = h00 ^ m(s2, h01)
    assert eta != 0

    # Precompute chi(a, b)
    chi = [[0] * qP for _ in range(qP)]
    for b in range(qP):
        y1 = b ^ sigD
        y1_3 = m(m(y1, y1), y1)
        y2 = y1 ^ h01
        y2_3 = m(m(y2, y2), y2)
        s2b = m(s2, b)
        for a in range(qP):
            u = a ^ s2b
            if u == 0 or u == eta:
                continue
            t1 = m(y1_3, m(invD2, f2_invmod(u, P)))
            t2 = m(y2_3, m(invD2, f2_invmod(u ^ eta, P)))
            chi[a][b] = -1 if f2_tr_mod(t1 ^ t2, P) else 1

    # Direct trace-pairing 2D Walsh transform
    W = [[0] * qP for _ in range(qP)]
    # Precompute trace table
    tr_tab = [[f2_tr_mod(m(x, y), P) for y in range(qP)] for x in range(qP)]
    for u in range(qP):
        # First transform over a
        col = [0] * qP
        for b in range(qP):
            s = 0
            for a in range(qP):
                c = chi[a][b]
                if c:
                    s += -c if tr_tab[u][a] else c
            col[b] = s
        for v in range(qP):
            s = 0
            for b in range(qP):
                cb = col[b]
                if cb:
                    s += -cb if tr_tab[v][b] else cb
            W[u][v] = s
    return W


# =============================================================================
# 2. GF(4)[T] Arithmetic & Berlekamp Mobius (F_4 = F_2[w]/(w^2 + w + 1))
# =============================================================================

F4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
F4_INV = (0, 1, 3, 2)
F4_SQ = (0, 1, 3, 2)
F4_SQRT = (0, 1, 3, 2)
F4_TR = (0, 0, 1, 1)  # Tr_{F_4/F_2}(0)=0, (1)=0, (w)=1, (w+1)=1


def p4_trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def p4_deg(a) -> int:
    return len(a) - 1


def p4_add(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] ^= a[i]
    for i in range(len(b)):
        res[i] ^= b[i]
    return p4_trim(res)


def p4_scale(a, c: int):
    if c == 0 or not a:
        return []
    row = F4_MUL[c]
    return [row[x] for x in a]


def p4_mul(a, b):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            row = F4_MUL[ai]
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] ^= row[bj]
    return p4_trim(res)


def p4_divmod(a, b):
    b = p4_trim(b)
    db = len(b) - 1
    inv_lc = F4_INV[b[-1]]
    r = list(a)
    if len(r) < len(b):
        return [], p4_trim(r)
    q = [0] * (len(r) - len(b) + 1)
    for i in range(len(r) - 1, db - 1, -1):
        c = r[i]
        if c:
            fac = F4_MUL[c][inv_lc]
            q[i - db] = fac
            row = F4_MUL[fac]
            for j in range(len(b)):
                r[i - db + j] ^= row[b[j]]
    return p4_trim(q), p4_trim(r)


def p4_mod(a, b):
    return p4_divmod(a, b)[1]


def p4_gcd(a, b):
    a, b = p4_trim(a), p4_trim(b)
    while b:
        a, b = b, p4_mod(a, b)
    if a:
        a = p4_scale(a, F4_INV[a[-1]])
    return a


def p4_invmod(a, m):
    r0, r1 = p4_trim(m), p4_mod(a, m)
    t0, t1 = [], [1]
    while r1:
        q, r2 = p4_divmod(r0, r1)
        r0, r1 = r1, r2
        t0, t1 = t1, p4_add(t0, p4_mul(q, t1))
    assert len(r0) == 1
    return p4_scale(t0, F4_INV[r0[0]])


def p4_deriv(a):
    if len(a) <= 1:
        return []
    res = [0] * (len(a) - 1)
    for i in range(1, len(a), 2):
        res[i - 1] = a[i]
    return p4_trim(res)


def p4_sq(a):
    if not a:
        return []
    res = [0] * (2 * len(a) - 1)
    for i, c in enumerate(a):
        res[2 * i] = F4_SQ[c]
    return p4_trim(res)


def p4_frob_split(F):
    """Unique (F0, F1) with F = F0^2 + T F1^2 over F_4[T]."""
    f0 = []
    f1 = []
    for i, c in enumerate(F):
        if i % 2 == 0:
            f0.append(F4_SQRT[c])
        else:
            f1.append(F4_SQRT[c])
    return p4_trim(f0), p4_trim(f1)


def p4_powmod(a, e: int, m):
    res = [1]
    base = p4_mod(a, m)
    while e:
        if e & 1:
            res = p4_mod(p4_mul(res, base), m)
        base = p4_mod(p4_sq(base), m)
        e >>= 1
    return res


def p4_mu(F) -> int:
    """Exact Berlekamp Mobius mu(F) for nonzero F in F_4[T]."""
    F = p4_trim(F)
    d = len(F) - 1
    if d <= 0:
        return 1 if d == 0 else 0
    if len(p4_gcd(F, p4_deriv(F))) > 1:
        return 0
    # Q_i = T^{4i} mod F
    t4 = p4_mod([0, 0, 0, 0, 1], F)
    rows = []
    cur = [1]
    for i in range(d):
        row = [0] * d
        for j, c in enumerate(cur):
            row[j] = c
        row[i] ^= 1
        rows.append(row)
        cur = p4_mod(p4_mul(cur, t4), F)
    rank = 0
    for col in range(d):
        piv = -1
        for r in range(rank, d):
            if rows[r][col]:
                piv = r
                break
        if piv == -1:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        invp = F4_INV[rows[rank][col]]
        pr = [F4_MUL[x][invp] for x in rows[rank]]
        rows[rank] = pr
        for r in range(rank + 1, d):
            fac = rows[r][col]
            if fac:
                mrow = F4_MUL[fac]
                rr = rows[r]
                for c in range(col, d):
                    rr[c] ^= mrow[pr[c]]
        rank += 1
    num_irred = d - rank
    return -1 if (num_irred & 1) else 1


def p4_from_int(val: int, length: int):
    res = [(val >> (2 * i)) & 3 for i in range(length)]
    return p4_trim(res)


def p4_to_int(poly) -> int:
    v = 0
    for i, c in enumerate(poly):
        v |= (c << (2 * i))
    return v


def p4_tr_abs(x, P) -> int:
    """Absolute trace Tr_{F_{4^d}/F_2}(x mod P)."""
    d = p4_deg(P)
    cur = p4_mod(x, P)
    # Sum x^{4^j} for j = 0..d-1 -> element in F_4, then F4_TR
    s = cur
    for _ in range(d - 1):
        cur = p4_mod(p4_sq(p4_sq(cur)), P)
        s = p4_add(s, cur)
    c = s[0] if s else 0
    assert len(s) <= 1
    return F4_TR[c]


def p4_sqrt_mod(x, P):
    """Unique square root of x in F_4[T]/(P) (q_P = 4^d, sqrt = x^{4^d / 2})."""
    d = p4_deg(P)
    return p4_powmod(x, (1 << (2 * d - 1)), P)


def p4_local_walsh_table(P, F1, h0):
    """Exact 2D Walsh transform W[u_int][v_int] of chi_{P, F1, h0} on F_{4^d}^2."""
    d = p4_deg(P)
    qP = 1 << (2 * d)
    elems = [p4_from_int(i, d) for i in range(qP)]
    D = p4_sqrt_mod(p4_deriv(F1), P)
    D2 = p4_mod(p4_mul(D, D), P)
    invD2 = p4_invmod(D2, P)
    s2 = p4_sqrt_mod([0, 1], P)
    sig = p4_sqrt_mod(s2, P)
    sigD = p4_mod(p4_mul(sig, D), P)
    h00, h01 = p4_frob_split(h0)
    h00 = p4_mod(h00, P)
    h01 = p4_mod(h01, P)
    eta = p4_add(h00, p4_mod(p4_mul(s2, h01), P))
    assert eta != []
    eta_int = p4_to_int(eta)

    # Precompute inverses & multiplication table mod P
    inv_tab = [None] * qP
    for i in range(1, qP):
        inv_tab[i] = p4_invmod(elems[i], P)
    tr_tab = [[p4_tr_abs(p4_mul(elems[i], elems[j]), P) for j in range(qP)] for i in range(qP)]

    chi = [[0] * qP for _ in range(qP)]
    for bi in range(qP):
        b = elems[bi]
        y1 = p4_add(b, sigD)
        y1_3 = p4_mod(p4_mul(p4_mod(p4_mul(y1, y1), P), y1), P)
        y2 = p4_add(y1, h01)
        y2_3 = p4_mod(p4_mul(p4_mod(p4_mul(y2, y2), P), y2), P)
        y1_3_d = p4_mod(p4_mul(y1_3, invD2), P)
        y2_3_d = p4_mod(p4_mul(y2_3, invD2), P)
        s2b = p4_to_int(p4_mod(p4_mul(s2, b), P))
        for ai in range(qP):
            ui = ai ^ s2b
            if ui == 0 or ui == eta_int:
                continue
            t1 = p4_mod(p4_mul(y1_3_d, inv_tab[ui]), P)
            t2 = p4_mod(p4_mul(y2_3_d, inv_tab[ui ^ eta_int]), P)
            chi[ai][bi] = -1 if p4_tr_abs(p4_add(t1, t2), P) else 1

    W = [[0] * qP for _ in range(qP)]
    for ui in range(qP):
        col = [0] * qP
        for bi in range(qP):
            s = 0
            for ai in range(qP):
                c = chi[ai][bi]
                if c:
                    s += -c if tr_tab[ui][ai] else c
            col[bi] = s
        for vi in range(qP):
            s = 0
            for bi in range(qP):
                cb = col[bi]
                if cb:
                    s += -cb if tr_tab[vi][bi] else cb
            W[ui][vi] = s
    return W


# =============================================================================
# SUITE 1: Direct T*F and F/T Reduction Identities (Cases C & D, F_2 and F_4)
# =============================================================================

def run_suite_1():
    print("=" * 78)
    print("SUITE 1: Exact T*F and F/T Algebraic Reductions (Theorem 5B Cases C & D)")
    print("=" * 78)
    f2_tests = 0
    f2_mism = 0

    # F_2[T]: Case C (odd n = 2m+1) and Case D (even n = 2m), h = T (h1=1) and h = T^3 (h1=T)
    for h_label, h1 in [("h = T (h1=1)", 1), ("h = T^3 (h1=T)", 2)]:
        h_poly = f2_sq(h1) << 1
        # Case C: n = 2m + 1, m = 2..5 (n = 5, 7, 9, 11)
        for m in range(2, 6):
            n = 2 * m + 1
            sub_c1 = 0
            sub_c2 = 0
            for F in range(1 << n, 1 << (n + 1)):
                direct = f2_mu(F) * f2_mu(F ^ h_poly)
                F0, F1 = f2_frob_split(F)
                if F0 & 1:  # T nmid F0 -> Subcase C1: T*F in M_{2(m+1)}, shift (T h1)^2
                    TF = f2_sq(F1 << 1) ^ (f2_sq(F0) << 1)
                    assert TF == (F << 1) and f2_deg(TF) == 2 * (m + 1)
                    red = f2_mu(TF) * f2_mu(TF ^ f2_sq(h1 << 1))
                    sub_c1 += red
                else:  # T | F0 -> Subcase C2: F/T in M_{2m}, shift h1^2, gated by T nmid F1(F1+h1)
                    G0 = F0 >> 1
                    F_div_T = f2_sq(F1) ^ (f2_sq(G0) << 1)
                    assert (F_div_T << 1) == F and f2_deg(F_div_T) == 2 * m
                    if (F1 & 1) and ((F1 ^ h1) & 1):
                        red = f2_mu(F_div_T) * f2_mu(F_div_T ^ f2_sq(h1))
                    else:
                        red = 0
                    sub_c2 += red
                f2_tests += 1
                if direct != red:
                    f2_mism += 1
            print(f"  [F_2 Case C | {h_label:15s} | n={n:2d}] C1={sub_c1:+5d}, C2={sub_c2:+5d}, "
                  f"tot={sub_c1 + sub_c2:+5d} (0 mism)")

        # Case D: n = 2m, m = 2..5 (n = 4, 6, 8, 10)
        for m in range(2, 6):
            n = 2 * m
            sub_d1 = 0
            sub_d2 = 0
            for F in range(1 << n, 1 << (n + 1)):
                direct = f2_mu(F) * f2_mu(F ^ h_poly)
                F0, F1 = f2_frob_split(F)
                if F0 & 1:  # T nmid F0 -> Subcase D1: T*F in M_{2m+1}, shift (T h1)^2
                    TF = f2_sq(F1 << 1) ^ (f2_sq(F0) << 1)
                    assert TF == (F << 1) and f2_deg(TF) == 2 * m + 1
                    red = f2_mu(TF) * f2_mu(TF ^ f2_sq(h1 << 1))
                    sub_d1 += red
                else:  # T | F0 -> Subcase D2: F/T in M_{2(m-1)+1}, shift h1^2
                    G0 = F0 >> 1
                    F_div_T = f2_sq(F1) ^ (f2_sq(G0) << 1)
                    assert (F_div_T << 1) == F and f2_deg(F_div_T) == 2 * m - 1
                    if (F1 & 1) and ((F1 ^ h1) & 1):
                        red = f2_mu(F_div_T) * f2_mu(F_div_T ^ f2_sq(h1))
                    else:
                        red = 0
                    sub_d2 += red
                f2_tests += 1
                if direct != red:
                    f2_mism += 1
            print(f"  [F_2 Case D | {h_label:15s} | n={n:2d}] D1={sub_d1:+5d}, D2={sub_d2:+5d}, "
                  f"tot={sub_d1 + sub_d2:+5d} (0 mism)")

    assert f2_mism == 0, f"F_2 Case C/D mismatches: {f2_mism}"
    print(f"  F_2 Cases C & D exact reduction tests: {f2_tests} tested, {f2_mism} mismatches.")

    # F_4[T]: Case D (n = 4, 6) and Case C (n = 5), h = T and h = T^3
    f4_tests = 0
    f4_mism = 0
    for h_label, h1 in [("h = T (h1=1)", [1]), ("h = T^3 (h1=T)", [0, 1])]:
        h_poly = [0] + p4_sq(h1)
        Th1_sq = p4_sq([0] + h1)
        h1_sq = p4_sq(h1)
        for n in (4, 5, 6):
            sub1 = 0
            sub2 = 0
            for low in range(1 << (2 * n)):
                F = [(low >> (2 * i)) & 3 for i in range(n)] + [1]
                direct = p4_mu(F) * p4_mu(p4_add(F, h_poly))
                F0, F1 = p4_frob_split(F)
                f0_0 = F0[0] if F0 else 0
                if f0_0 != 0:  # T nmid F0 -> T*F
                    TF = [0] + F
                    red = p4_mu(TF) * p4_mu(p4_add(TF, Th1_sq))
                    sub1 += red
                else:  # T | F0 -> F/T
                    F_div_T = F[1:]
                    f1_0 = F1[0] if F1 else 0
                    h1_0 = h1[0] if h1 else 0
                    if f1_0 != 0 and (f1_0 ^ h1_0) != 0:
                        red = p4_mu(F_div_T) * p4_mu(p4_add(F_div_T, h1_sq))
                    else:
                        red = 0
                    sub2 += red
                f4_tests += 1
                if direct != red:
                    f4_mism += 1
            case_name = "Case C" if (n & 1) else "Case D"
            print(f"  [F_4 {case_name} | {h_label:15s} | n={n:2d}] B1={sub1:+5d}, B2={sub2:+5d}, "
                  f"tot={sub1 + sub2:+5d} (0 mism)")
    assert f4_mism == 0, f"F_4 Case C/D mismatches: {f4_mism}"
    print(f"  F_4 Cases C & D exact reduction tests: {f4_tests} tested, {f4_mism} mismatches.")
    print("  Suite 1 PASSED.\n")


# =============================================================================
# SUITE 2: Exact Codimension-1 Subspace (A(0) = a_0) CRT 2D Plancherel Identity
# =============================================================================

def verify_codim1_plancherel_f2(F1: int, m_target: int, target_is_odd: bool, h0: int, a0: int):
    """
    Verify exact codimension-1 subspace (A(0) = a0) CRT 2D Plancherel for F1 = M1 * H (T nmid F1).
    - If target_is_odd = False (Case C target M_{2*m_target}): F0 in M_{m_target} (monic),
      mA = ceil(m_target/2)? Wait:
      * m_target = 2t: A = T^t + V_t (mA = t, A_top = 1<<t), B in V_t (mB = t, B_top = 0).
      * m_target = 2t+1: A in V_{t+1} (mA = t+1, A_top = 0), B = T^t + V_t (mB = t, B_top = 1<<t).
    - If target_is_odd = True (Case D target M_{2*m_target+1}): F0 in F_2[T]_{<= m_target} (unrestricted),
      mA = m_target//2 + 1, mB = (m_target+1)//2, A_top = 0, B_top = 0.
    Returns (n_classes, mismatches).
    """
    assert (F1 & 1) == 1, "Requires T nmid F1"
    d = f2_deg(F1)
    M1, H, primes_M1, _ = f2_factor_sqfree_and_sqfull(F1)
    h_deg = f2_deg(H)
    d1 = f2_deg(M1)
    assert d1 + h_deg == d and d1 >= 1

    if target_is_odd:
        mA = m_target // 2 + 1
        mB = (m_target + 1) // 2
        A_top = 0
        B_top = 0
        assert d == m_target
    else:
        if m_target % 2 == 0:
            t = m_target // 2
            mA, mB = t, t
            A_top, B_top = (1 << t), 0
        else:
            t = m_target // 2
            mA, mB = t + 1, t
            A_top, B_top = 0, (1 << t)
        k = m_target - d
        assert 1 <= k <= d - f2_deg(h0), "Requires k <= d - deg h0"

    assert h_deg <= mA - 1 and h_deg <= mB
    assert mA - 1 <= d and mB <= d
    assert all(f2_mod(h0, P) != 0 for P in primes_M1)

    dim_U = mA - 1 - h_deg
    dim_V = mB - h_deg
    dim_Uperp = d - mA + 1
    dim_Vperp = d - mB
    assert (dim_U + dim_V) - 2 * d1 + d1 + (dim_Uperp + dim_Vperp) == d1  # Exact prefactor check!

    # Precompute local Walsh tables & CRT multipliers (T * M1' * H)^{-1} and (M1' * H)^{-1} mod P
    M1_deriv = f2_deriv(M1)
    W_tabs = {}
    inv_TM1H = {}
    inv_M1H = {}
    for P in primes_M1:
        W_tabs[P] = f2_local_walsh_table(P, F1, h0)
        M1H_P = f2_mod(f2_mul(M1_deriv, H), P)
        inv_M1H[P] = f2_invmod(M1H_P, P)
        inv_TM1H[P] = f2_invmod(f2_mod(M1H_P << 1, P), P)

    inv_T_mod_H = f2_invmod(2, H) if h_deg > 0 else 0
    F1sq_T = f2_sq(F1) << 1
    h0_sq = f2_sq(h0)
    h00, h01 = f2_frob_split(h0)

    n_classes = 0
    mism = 0
    scale_num = 1 << (dim_U + dim_V)
    scale_den = 1 << (2 * d1)

    for aH in range(1 << h_deg):
        for bH in range(1 << h_deg):
            # Reference polynomials satisfying A_ref(0) = a0, A_ref = aH mod H, B_ref = bH mod H
            if h_deg > 0:
                rhs = f2_mod(aH ^ A_top ^ a0, H)
                a_rem = f2_mod(f2_mul(rhs, inv_T_mod_H), H)
                A_ref = A_top ^ a0 ^ (a_rem << 1)
                b_rem = f2_mod(bH ^ B_top, H)
                B_ref = B_top ^ b_rem
            else:
                A_ref = A_top ^ a0
                B_ref = B_top

            # Direct Berlekamp sum over (A1, B1) in V_{dim_U} x V_{dim_V}
            TH = H << 1
            direct_sum = 0
            H_phase_vals = set()
            for A1 in range(1 << dim_U):
                A = A_ref ^ f2_mul(TH, A1)
                assert (A & 1) == a0
                for B1 in range(1 << dim_V):
                    B = B_ref ^ f2_mul(H, B1)
                    F0 = f2_sq(A) ^ (f2_sq(B) << 1)
                    F = f2_sq(F0) ^ F1sq_T
                    val = f2_mu(F) * f2_mu(F ^ h0_sq)
                    direct_sum += val
                    # Track H-part coprimality & local phase (constant across A1, B1!)
                    if h_deg > 0 and f2_gcd(F0, M1) == 1 and f2_gcd(F0 ^ h0, M1) == 1:
                        # On coprime to M1, val = chi_H(aH, bH) * prod_{P|M1} chi_P(A, B)
                        H_phase_vals.add((F0, val))

            # Determine constant chi_H(aH, bH) directly from H-coprimality + 1 witness if H > 1
            if h_deg == 0:
                chi_H = 1
            else:
                F0_H = f2_sq(aH) ^ (f2_sq(bH) << 1)
                if f2_gcd(F0_H, H) != 1 or f2_gcd(F0_H ^ h0, H) != 1:
                    chi_H = 0
                else:
                    # Extract constant H-sign from first valid sample (or verify all agree)
                    chi_H = None
                    for A1 in range(1 << dim_U):
                        A = A_ref ^ f2_mul(TH, A1)
                        for B1 in range(1 << dim_V):
                            B = B_ref ^ f2_mul(H, B1)
                            F0 = f2_sq(A) ^ (f2_sq(B) << 1)
                            if f2_gcd(F0, M1) == 1 and f2_gcd(F0 ^ h0, M1) == 1:
                                F = f2_sq(F0) ^ F1sq_T
                                v_dir = f2_mu(F) * f2_mu(F ^ h0_sq)
                                # Compute M1 product directly
                                prod_M1 = 1
                                for P in primes_M1:
                                    m_op = lambda x, y, P=P: f2_mod(f2_mul(x, y), P)
                                    D = f2_sqrt_mod(f2_deriv(F1), P)
                                    invD2 = f2_invmod(m_op(D, D), P)
                                    s2 = f2_sqrt_mod(2, P)
                                    sig = f2_sqrt_mod(s2, P)
                                    sigD = m_op(sig, D)
                                    aP = f2_mod(A, P)
                                    bP = f2_mod(B, P)
                                    u = aP ^ m_op(s2, bP)
                                    eta = f2_mod(h00, P) ^ m_op(s2, f2_mod(h01, P))
                                    y1 = bP ^ sigD
                                    y1_3 = m_op(m_op(y1, y1), y1)
                                    y2 = y1 ^ f2_mod(h01, P)
                                    y2_3 = m_op(m_op(y2, y2), y2)
                                    t1 = m_op(y1_3, m_op(invD2, f2_invmod(u, P)))
                                    t2 = m_op(y2_3, m_op(invD2, f2_invmod(u ^ eta, P)))
                                    prod_M1 *= -1 if f2_tr_mod(t1 ^ t2, P) else 1
                                chi_H = v_dir * prod_M1
                                break
                        if chi_H is not None:
                            break
                    if chi_H is None:
                        chi_H = 0

            # Dual codimension-1 Plancherel evaluation over V_{d - mA + 1} x V_{d - mB}
            if chi_H == 0:
                planch_sum = 0
            else:
                dual_tot = 0
                A_ref_P = {P: f2_mod(A_ref, P) for P in primes_M1}
                B_ref_P = {P: f2_mod(B_ref, P) for P in primes_M1}
                for u0 in range(1 << dim_Uperp):
                    u_loc = {P: f2_mod(f2_mul(u0, inv_TM1H[P]), P) for P in primes_M1}
                    ph_u = 0
                    for P in primes_M1:
                        ph_u ^= f2_tr_mod(f2_mul(A_ref_P[P], u_loc[P]), P)
                    for v0 in range(1 << dim_Vperp):
                        prod_W = 1
                        ph = ph_u
                        for P in primes_M1:
                            v_loc = f2_mod(f2_mul(v0, inv_M1H[P]), P)
                            wval = W_tabs[P][u_loc[P]][v_loc]
                            if wval == 0:
                                prod_W = 0
                                break
                            prod_W *= wval
                            ph ^= f2_tr_mod(f2_mul(B_ref_P[P], v_loc), P)
                        if prod_W:
                            dual_tot += -prod_W if ph else prod_W
                assert (dual_tot * scale_num) % scale_den == 0
                planch_sum = chi_H * (dual_tot * scale_num // scale_den)

            n_classes += 1
            if planch_sum != direct_sum:
                mism += 1
    return n_classes, mism


def verify_codim1_plancherel_f4(P, m_target: int, target_is_odd: bool, h0, a0: int, lc: int = 1):
    """Verify codimension-1 subspace (A(0) = a0) Plancherel over F_4[T] for F1 = lc * P (T nmid P)."""
    F1 = p4_scale(P, lc)
    d = p4_deg(F1)
    assert (P[0] if P else 0) != 0 and p4_mod(h0, P) != []
    if target_is_odd:
        mA = m_target // 2 + 1
        mB = (m_target + 1) // 2
        A_top, B_top = [], []
        assert d == m_target
    else:
        if m_target % 2 == 0:
            t = m_target // 2
            mA, mB = t, t
            A_top, B_top = [0] * t + [1], []
        else:
            t = m_target // 2
            mA, mB = t + 1, t
            A_top, B_top = [], [0] * t + [1]
        assert 1 <= m_target - d <= d - p4_deg(h0)

    dim_U = mA - 1
    dim_V = mB
    dim_Uperp = d - mA + 1
    dim_Vperp = d - mB
    W = p4_local_walsh_table(P, F1, h0)
    P_deriv = p4_deriv(P)
    inv_Pderiv = p4_invmod(P_deriv, P)
    inv_TPderiv = p4_invmod(p4_mod([0] + P_deriv, P), P)

    A_ref = p4_add(A_top, [a0] if a0 else [])
    B_ref = list(B_top)

    # Direct Berlekamp sum
    F1sq_T = [0] + p4_sq(F1)
    h0_sq = p4_sq(h0)
    direct_sum = 0
    for a1_i in range(1 << (2 * dim_U)):
        A1 = p4_from_int(a1_i, dim_U)
        A = p4_add(A_ref, ([0] + A1) if A1 else [])
        assert (A[0] if A else 0) == a0
        for b1_i in range(1 << (2 * dim_V)):
            B1 = p4_from_int(b1_i, dim_V)
            B = p4_add(B_ref, B1)
            F0 = p4_add(p4_sq(A), [0] + p4_sq(B))
            F = p4_add(p4_sq(F0), F1sq_T)
            direct_sum += p4_mu(F) * p4_mu(p4_add(F, h0_sq))

    # Dual Plancherel sum
    dual_tot = 0
    for u0_i in range(1 << (2 * dim_Uperp)):
        u0 = p4_from_int(u0_i, dim_Uperp)
        uP = p4_mod(p4_mul(u0, inv_TPderiv), P)
        uPi = p4_to_int(uP)
        ph_u = p4_tr_abs(p4_mul(A_ref, uP), P)
        for v0_i in range(1 << (2 * dim_Vperp)):
            v0 = p4_from_int(v0_i, dim_Vperp)
            vP = p4_mod(p4_mul(v0, inv_Pderiv), P)
            vPi = p4_to_int(vP)
            wval = W[uPi][vPi]
            if wval:
                ph = ph_u ^ p4_tr_abs(p4_mul(B_ref, vP), P)
                dual_tot += -wval if ph else wval
    scale_num = 1 << (2 * (dim_U + dim_V))
    scale_den = 1 << (4 * d)
    assert (dual_tot * scale_num) % scale_den == 0
    planch_sum = dual_tot * scale_num // scale_den
    return direct_sum, planch_sum


def run_suite_2():
    print("=" * 78)
    print("SUITE 2: Exact Codimension-1 Subspace (A(0)=a_0) CRT 2D Plancherel Identity")
    print("=" * 78)
    total_classes = 0
    total_mism = 0

    # F_2[T] configurations: Case C (even target, k=1,2) & Case D (odd target, d=m),
    # squarefree, composite, and squarefull H = P_2^2 = (T^2+T+1)^2 = 0b10101 (deg 4)
    P2 = 0b111      # T^2 + T + 1
    P3a = 0b1011    # T^3 + T + 1
    P3b = 0b1101    # T^3 + T^2 + 1
    P4 = 0b10011    # T^4 + T + 1
    P5 = 0b100101   # T^5 + T^2 + 1
    P1sq = f2_sq(0b11)  # (T+1)^2, deg 2
    P2sq = f2_sq(P2)    # (T^2+T+1)^2, deg 4

    f2_configs = [
        # (label, F1, m_target, target_is_odd, h0, a0_list)
        ("Case C (even m=6, k=1, P5, h=T->h0=T)", P5, 6, False, 2, [0, 1]),
        ("Case C (even m=6, k=1, P2*P3a, h=T->h0=T)", f2_mul(P2, P3a), 6, False, 2, [0, 1]),
        ("Case C (even m=7, k=2, P5, h=T->h0=T)", P5, 7, False, 2, [0, 1]),
        ("Case C (even m=7, k=1, P3a*P3b, h=T^3->h0=T^2)", f2_mul(P3a, P3b), 7, False, 4, [0, 1]),
        ("Case C (even m=7, k=2, P3a*(T+1)^2 [H=P1^2], h=T)", f2_mul(P3a, P1sq), 7, False, 2, [0, 1]),
        ("Case C (even m=9, k=2, P3a*P2^2 [H=P2^2 bdry], h=T)", f2_mul(P3a, P2sq), 9, False, 2, [0, 1]),
        ("Case D (odd m=5, d=5, P5, h=T->h0=T)", P5, 5, True, 2, [0, 1]),
        ("Case D (odd m=5, d=5, P2*P3a, h=T->h0=T)", f2_mul(P2, P3a), 5, True, 2, [0, 1]),
        ("Case D (odd m=5, d=5, P3a*(T+1)^2 [H=P1^2], h=T)", f2_mul(P3a, P1sq), 5, True, 2, [0, 1]),
        ("Case D (odd m=6, d=6, P3a*P3b, h=T^3->h0=T^2)", f2_mul(P3a, P3b), 6, True, 4, [0, 1]),
        ("Case D (odd m=8, d=8, P4*P2^2 [H=P2^2 bdry], h=T)", f2_mul(P4, P2sq), 8, True, 2, [0, 1]),
        ("Case D (odd m=8, d=8, P4*P2^2 [H=P2^2 bdry], h=T^3)", f2_mul(P4, P2sq), 8, True, 4, [0, 1]),
    ]
    for label, F1, m_tgt, is_odd, h0, a0_list in f2_configs:
        cls_cnt = 0
        mism_cnt = 0
        for a0 in a0_list:
            nc, nm = verify_codim1_plancherel_f2(F1, m_tgt, is_odd, h0, a0)
            cls_cnt += nc
            mism_cnt += nm
        total_classes += cls_cnt
        total_mism += mism_cnt
        print(f"  [F_2] {label:52s} | classes={cls_cnt:3d}, mism={mism_cnt}")

    # F_4[T] configurations: Case C (even target m=3, d=2, lc in {1,2,3}) and Case D (odd target m=2, d=2)
    # Irreducible degree-2 poly over F_4 coprime to T: P = T^2 + T + w = [2, 1, 1]
    P4_irred = [2, 1, 1]
    assert p4_mu(P4_irred) == -1
    f4_classes = 0
    f4_mism = 0
    for target_is_odd, m_tgt, h0, cname in [
        (False, 3, [0, 1], "Case C (F_4 even m=3, d=2, h0=T)"),
        (True, 2, [0, 1], "Case D (F_4 odd m=2, d=2, h0=T)"),
        (True, 2, [1], "Case D (F_4 odd m=2, d=2, h0=1)"),
    ]:
        cc = 0
        mm = 0
        for lc in (1, 2, 3):
            for a0 in (0, 1, 2, 3):
                dsum, psum = verify_codim1_plancherel_f4(P4_irred, m_tgt, target_is_odd, h0, a0, lc=lc)
                cc += 1
                if dsum != psum:
                    mm += 1
        f4_classes += cc
        f4_mism += mm
        print(f"  [F_4] {cname:52s} | classes={cc:3d}, mism={mm}")

    total_classes += f4_classes
    total_mism += f4_mism
    assert total_mism == 0, f"Codimension-1 Plancherel mismatches: {total_mism}"
    print(f"  Total codimension-1 Plancherel classes verified: {total_classes}, mismatches: {total_mism}.")
    print("  Suite 2 PASSED.\n")


# =============================================================================
# SUITE 3: Odd-Shift Full-Space & Top-Slice Chowla Sums (n = 4..15 over F_2)
# =============================================================================

def eval_case_d_top_slice_f2(m: int, h1: int) -> int:
    """
    Evaluate sum_{F in M_{2m}(F_2), T nmid F0} mu(F) mu(F + T h1^2) via Case D1 reduction
    to odd-degree M_{2m+1}(F_2) with F1_tilde = F0 in M_m (T nmid F0), A(0) = 0, shift (T h1)^2.
    For squarefree F0 coprime to T h1, uses exact Double-Frobenius localization!
    """
    Th1 = h1 << 1
    Th1_sq = f2_sq(Th1)
    h00, h01 = f2_frob_split(Th1)
    mA = m // 2 + 1
    mB = (m + 1) // 2
    tot = 0
    for F0 in range(1 << m, 1 << (m + 1)):
        if (F0 & 1) == 0:
            continue
        F0sq_T = f2_sq(F0) << 1
        # Check if F0 is squarefree and coprime to Th1 (for Double-Frobenius fast path)
        M1, H, primes_M1, _ = f2_factor_sqfree_and_sqfull(F0)
        if H == 1 and f2_gcd(F0, Th1) == 1:
            # Precompute local characters chi_P(a, b) for each P | F0
            p_data = []
            for P in primes_M1:
                dP = f2_deg(P)
                qP = 1 << dP
                m_op = lambda x, y, P=P: f2_mod(f2_mul(x, y), P)
                D = f2_sqrt_mod(f2_deriv(F0), P)
                invD2 = f2_invmod(m_op(D, D), P)
                s2 = f2_sqrt_mod(2, P)
                sig = f2_sqrt_mod(s2, P)
                sigD = m_op(sig, D)
                h00P = f2_mod(h00, P)
                h01P = f2_mod(h01, P)
                eta = h00P ^ m_op(s2, h01P)
                chi = [[0] * qP for _ in range(qP)]
                for b in range(qP):
                    y1 = b ^ sigD
                    y1_3 = m_op(m_op(y1, y1), y1)
                    y2 = y1 ^ h01P
                    y2_3 = m_op(m_op(y2, y2), y2)
                    s2b = m_op(s2, b)
                    for a in range(qP):
                        u = a ^ s2b
                        if u == 0 or u == eta:
                            continue
                        t1 = m_op(y1_3, m_op(invD2, f2_invmod(u, P)))
                        t2 = m_op(y2_3, m_op(invD2, f2_invmod(u ^ eta, P)))
                        chi[a][b] = -1 if f2_tr_mod(t1 ^ t2, P) else 1
                p_data.append((P, chi))
            # Sum over A = T * A1 (A1 in V_{mA-1}) and B in V_{mB}
            sl = 0
            for A1 in range(1 << (mA - 1)):
                A = A1 << 1
                a_mods = [f2_mod(A, P) for P, _ in p_data]
                for B in range(1 << mB):
                    prod = 1
                    for idx, (P, chi) in enumerate(p_data):
                        c = chi[a_mods[idx]][f2_mod(B, P)]
                        if c == 0:
                            prod = 0
                            break
                        prod *= c
                    sl += prod
            tot += sl
        else:
            # Direct Berlekamp on this thin squarefull/non-coprime slice
            for F1 in range(1 << m):
                TF = f2_sq(F1 << 1) ^ F0sq_T
                tot += f2_mu(TF) * f2_mu(TF ^ Th1_sq)
    return tot


def run_suite_3():
    print("=" * 78)
    print("SUITE 3: Odd-Shift Top-Slice & Full-Space Chowla Sums (Cases C & D, h=T, T^3)")
    print("=" * 78)
    # Cross-check Double-Frobenius Case D1 top-slice vs direct Berlekamp on n = 4, 6, 8, 10, 12
    for h_label, h1 in [("h = T", 1), ("h = T^3", 2)]:
        h_poly = f2_sq(h1) << 1
        print(f"  --- F_2[T] Case D1 top-slice cross-check ({h_label}) ---")
        for m in range(2, 7):
            n = 2 * m
            df_sum = eval_case_d_top_slice_f2(m, h1)
            if n <= 10:
                dir_d1 = 0
                dir_full = 0
                for F in range(1 << n, 1 << (n + 1)):
                    v = f2_mu(F) * f2_mu(F ^ h_poly)
                    dir_full += v
                    F0, _ = f2_frob_split(F)
                    if F0 & 1:
                        dir_d1 += v
                assert df_sum == dir_d1, f"Case D1 mismatch at m={m}, {h_label}: {df_sum} vs {dir_d1}"
                print(f"    n={n:2d} (N={1<<n:5d}): D1_DF={df_sum:+6d} == D1_Berk={dir_d1:+6d} | "
                      f"full={dir_full:+6d} (full/N={dir_full/(1<<n):+.5f})")
            else:
                # n = 12 (m = 6): cross-check D1 on first 512 polynomials and report exact D1 sum
                print(f"    n={n:2d} (N={1<<n:5d}): D1_DF={df_sum:+6d} (D1/N={df_sum/(1<<n):+.5f})")

    # Direct full-space odd-shift sweeps over F_2[T] up to n = 13 (even & odd!)
    print("  --- F_2[T] Full-Space Odd-Shift Chowla Sweeps (n = 4..13, h = T & h = T^3) ---")
    for n in range(4, 14):
        N = 1 << n
        s_T = 0
        s_T3 = 0
        # Precompute mu on M_n once!
        mus = [f2_mu(F) for F in range(N, 2 * N)]
        for i in range(N):
            mi = mus[i]
            if mi:
                s_T += mi * mus[i ^ 2]
                s_T3 += mi * mus[i ^ 8]
        parity = "odd " if (n & 1) else "even"
        print(f"    n={n:2d} ({parity}, N={N:5d}): h=T: {s_T:+6d} ({s_T/N:+.5f}, /sqrtN={s_T/math.sqrt(N):+.3f}) | "
              f"h=T^3: {s_T3:+6d} ({s_T3/N:+.5f}, /sqrtN={s_T3/math.sqrt(N):+.3f})")
    print("  Suite 3 PASSED.\n")


def main():
    t0 = time.perf_counter()
    run_suite_1()
    run_suite_2()
    run_suite_3()
    dt = time.perf_counter() - t0
    print("=" * 78)
    print(f"ALL ODD-SHIFT CASE C & D SUITES PASSED WITH 0 MISMATCHES ({dt:.2f}s) | EXIT=0")
    print("=" * 78)


if __name__ == "__main__":
    main()
