#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Part 1B -- Char-2 Frobenius-split symplectic rank landscape census probe.

Pure stdlib, `python -B -I`.  ZERO external/memory citations: every statement below is
either (a) a computation performed by this file, or (b) an algebraic identity proved
inline in the accompanying report.

Coset family (the object of study):
    F_Q = F_0^2 + T F_1^2 ,   F_0 = R + F_1 Q ,   deg F_1 = d ,  Q monic of degree k .
Because d/dT (F_0^2 + T F_1^2) = F_1^2 , we have
    gcd(F_Q, F_Q') = gcd(F_0,F_1)^2 = gcd(R,F_1)^2 ,
so F_Q is squarefree  <=>  gcd(R,F_1) = 1  (verified numerically below), and
    F_Q + h_0^2 = (F_0+h_0)^2 + T F_1^2   is squarefree  <=>  gcd(R+h_0, F_1) = 1 .

Sections (see --list):
    selftest      exact cross-checks of the arithmetic (always run first)
    f2_census     exhaustive (F_1,R,Q) census over F_2[T]
    f4_census     exhaustive (F_1,R,Q) census over F_4[T]
    f2_odd_dual   odd-exponent shift dual (swap F_0 <-> F_1) over F_2[T]
    f4_odd_dual   same over F_4[T]
    goldbach      char-2 binary Goldbach slice tests over F_2[T], F_4[T], F_8[T]
    summary       re-read the JSON shards and print the final tables
"""
import sys, os, json, time
from fractions import Fraction

# =====================================================================================
# 1.  F_2[T] bitmask arithmetic
# =====================================================================================
MASK_EVEN = 0
for _i in range(0, 1024, 2):
    MASK_EVEN |= 1 << _i


def gf2_mul(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def gf2_mod(a, m):
    dm = m.bit_length() - 1
    while a.bit_length() - 1 >= dm:
        a ^= m << ((a.bit_length() - 1) - dm)
    return a


def gf2_divmod(a, b):
    db = b.bit_length() - 1
    q = 0
    while a.bit_length() - 1 >= db:
        sh = (a.bit_length() - 1) - db
        q |= 1 << sh
        a ^= b << sh
    return q, a


def gf2_gcd(a, b):
    while b:
        a, b = b, gf2_mod(a, b)
    return a


def gf2_sq(f):
    res, bit = 0, 0
    while f:
        if f & 1:
            res |= 1 << (2 * bit)
        f >>= 1
        bit += 1
    return res


def gf2_deriv(f):
    return (f >> 1) & MASK_EVEN


def mu2_ref(F):
    """Reference Mobius over F_2[T] (verbatim logic of the pre-tested starter)."""
    n = F.bit_length() - 1
    if n <= 0:
        return 1
    Fp = (F >> 1) & MASK_EVEN
    if gf2_gcd(F, Fp) != 1:
        return 0
    rows, t2 = [], 1
    for i in range(n):
        rows.append(t2 ^ (1 << i))
        t2 = gf2_mod(t2 << 2, F)
    rank = 0
    for col in range(n):
        piv = next((r for r in range(rank, n) if (rows[r] >> col) & 1), -1)
        if piv < 0:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for r in range(n):
            if r != rank and ((rows[r] >> col) & 1):
                rows[r] ^= rows[rank]
        rank += 1
    return -1 if ((n - rank) & 1) else 1


def omega2(F):
    """(squarefree?, number of distinct irreducible factors) over F_2[T]."""
    n = F.bit_length() - 1
    if n <= 0:
        return (True, 0)
    if gf2_gcd(F, gf2_deriv(F)) != 1:
        return (False, 0)
    basis = {}
    rank = 0
    P = 1
    for j in range(2 * n - 1):
        if not (j & 1):
            row = P ^ (1 << (j >> 1))
            while row:
                b = row.bit_length() - 1
                p = basis.get(b)
                if p is None:
                    basis[b] = row
                    rank += 1
                    break
                row ^= p
        P <<= 1
        if P.bit_length() - 1 >= n:
            P ^= F
    return (True, n - rank)


def mu2(F):
    """Mobius over F_2[T]; same value as mu2_ref but ~5x faster.

    Frobenius rows Phi(T^i)-T^i = T^{2i} mod F - T^i are produced from the incremental
    table P_j = T^j mod F (P_{j+1} = T*P_j mod F), then ranked with a linear basis.
    """
    if F == 0:
        return 0
    n = F.bit_length() - 1
    if n <= 0:
        return 1
    if gf2_gcd(F, gf2_deriv(F)) != 1:
        return 0
    basis = {}
    rank = 0
    P = 1
    for j in range(2 * n - 1):
        if not (j & 1):
            row = P ^ (1 << (j >> 1))
            while row:
                b = row.bit_length() - 1
                p = basis.get(b)
                if p is None:
                    basis[b] = row
                    rank += 1
                    break
                row ^= p
        P <<= 1
        if P.bit_length() - 1 >= n:
            P ^= F
    return -1 if ((n - rank) & 1) else 1


# =====================================================================================
# 2.  Generic F_{2^r}[T] packed arithmetic  (r bits per coefficient)
# =====================================================================================
_MODULUS = {1: 0b10, 2: 0b111, 3: 0b1011}


class Fq:
    """F_{2^r} with elements 0..q-1; polys packed with r bits per coefficient."""

    def __init__(self, r):
        self.r = r
        self.q = 1 << r
        q = self.q
        mod = _MODULUS[r]
        self.mod_poly = mod

        def cmul(a, b):
            res = 0
            while b:
                if b & 1:
                    res ^= a
                a <<= 1
                b >>= 1
            while res.bit_length() - 1 >= r:
                res ^= mod << ((res.bit_length() - 1) - r)
            return res

        self.cmul = cmul
        # log / antilog tables
        self.ANT = [0] * q
        self.LOG = [0] * q
        for g in range(1, q):
            x, seen, ok = 1, set(), True
            for _ in range(q - 1):
                x = cmul(x, g)
                if x in seen:
                    ok = False
                    break
                seen.add(x)
            if ok and len(seen) == q - 1 and x == 1:
                x = 1
                for e in range(q - 1):
                    self.ANT[e] = x
                    self.LOG[x] = e
                    x = cmul(x, g)
                break
        assert self.ANT[q - 2] != 0, "no generator found"
        self.FROB = [self.mul(a, a) for a in range(q)]
        self.INV = [0] * q
        for a in range(1, q):
            self.INV[a] = self.ANT[(q - 1 - self.LOG[a]) % (q - 1)]
        # chunked scalar-multiply tables
        self.chunk_bits = {1: 16, 2: 16, 3: 12}[r]
        self.scal = []
        for f in range(q):
            tab = [0]
            for j in range(self.chunk_bits // r):
                new = []
                # index must be  c = sum_j v_j << (r*j) : v_j outermost, t (=low j coeffs) innermost
                for v in range(q):
                    for t in tab:
                        new.append(t | (self.mul(f, v) << (r * j)))
                tab = new
            self.scal.append(tab)
        self.scal_mask = (1 << self.chunk_bits) - 1
        # sanity: chunk table agrees with coefficientwise scalar multiplication
        for f in range(q):
            for c in (1, 2, 3, 5, 17, 255, 4095):
                ref = 0
                for j in range(self.chunk_bits // r):
                    v = (c >> (r * j)) & (q - 1)
                    ref |= self.mul(f, v) << (r * j)
                assert self.scal[f][c] == ref, (r, f, c)

    # --- field ops
    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        return self.ANT[(self.LOG[a] + self.LOG[b]) % (self.q - 1)]

    def inv(self, a):
        return self.INV[a]

    # --- poly ops
    def deg(self, P):
        return (P.bit_length() - 1) // self.r if P else -1

    def lead(self, P):
        return P >> (self.r * self.deg(P))

    def scal_mul(self, f, P, nbits):
        if f == 1:
            return P
        if f == 0:
            return 0
        tab = self.scal[f]
        m = self.scal_mask
        cb = self.chunk_bits
        res = 0
        sh = 0
        while sh < nbits:
            res |= tab[(P >> sh) & m] << sh
            sh += cb
        return res

    def monic(self, P):
        if P == 0:
            return 0
        return self.scal_mul(self.inv(self.lead(P)), P, self.r * (self.deg(P) + 1))

    def mod(self, A, B):
        r = self.r
        dB = self.deg(B)
        iB = self.inv(self.lead(B))
        nb = r * (dB + 1)
        guard = 0
        while A:
            dA = self.deg(A)
            if dA < dB:
                break
            v = self.mul(self.lead(A), iB)
            A ^= self.scal_mul(v, B, nb) << (r * (dA - dB))
            guard += 1
            if guard > 4096:
                raise RuntimeError("Fq.mod did not terminate")
        return A

    def divmod(self, A, B):
        r = self.r
        dB = self.deg(B)
        iB = self.inv(self.lead(B))
        nb = r * (dB + 1)
        Qq = 0
        while A:
            dA = self.deg(A)
            if dA < dB:
                break
            v = self.mul(self.lead(A), iB)
            sh = dA - dB
            Qq |= v << (r * sh)
            A ^= self.scal_mul(v, B, nb) << (r * sh)
        return Qq, A

    def gcd(self, A, B):
        while B:
            A, B = B, self.mod(A, B)
        return A

    def deriv(self, P):
        r = self.r
        res = 0
        i = 0
        while P:
            c = P & (self.q - 1)
            if (i & 1) and c:
                res |= c << (r * (i - 1))
            P >>= r
            i += 1
        return res

    def sq(self, P):
        r = self.r
        res = 0
        i = 0
        while P:
            c = P & (self.q - 1)
            if c:
                res |= self.FROB[c] << (r * 2 * i)
            P >>= r
            i += 1
        return res

    def mulpoly(self, A, B):
        r = self.r
        res = 0
        i = 0
        while A:
            c = A & (self.q - 1)
            if c:
                res ^= self.scal_mul(c, B, r * (self.deg(B) + 1)) << (r * i)
            A >>= r
            i += 1
        return res

    def omega(self, F):
        """(squarefree?, number of distinct irreducible factors) over F_q[T]."""
        if F == 0:
            return (False, 0)
        n = self.deg(F)
        if n <= 0:
            return (True, 0)
        F = self.monic(F)
        D = self.deriv(F)
        if self.deg(self.gcd(F, D)) > 0:
            return (False, 0)
        r = self.r
        nbF = r * (n + 1)
        nbR = r * n
        piv = {}
        rank = 0
        P = 1
        step = self.q
        for j in range(step * (n - 1) + 1):
            if j % step == 0:
                i = j // step
                row = P ^ (1 << (r * i))
                while row:
                    c = (row.bit_length() - 1) // r
                    p = piv.get(c)
                    v = (row >> (r * c)) & (self.q - 1)
                    if p is None:
                        piv[c] = self.scal_mul(self.inv(v), row, nbR)
                        rank += 1
                        break
                    row ^= self.scal_mul(v, p, nbR)
            P <<= r
            while P:
                dA = self.deg(P)
                if dA < n:
                    break
                P ^= self.scal_mul(self.lead(P), F, nbF) << (r * (dA - n))
        return (True, n - rank)

    def mu(self, F):
        """Mobius over F_q[T]: 0 if not squarefree, else (-1)^{#irreducible factors}."""
        if F == 0:
            return 0
        n = self.deg(F)
        if n <= 0:
            return 1
        F = self.monic(F)
        D = self.deriv(F)
        if self.deg(self.gcd(F, D)) > 0:      # gcd is only defined up to units
            return 0
        r = self.r
        nbF = r * (n + 1)      # F has n+1 coefficients
        nbR = r * n            # a row vector has n coefficients
        # Frobenius rows: P_j = T^j mod F for j = 0 .. q*(n-1)
        piv = {}
        rank = 0
        P = 1
        step = self.q
        for j in range(step * (n - 1) + 1):
            if j % step == 0:
                i = j // step
                row = P ^ (1 << (r * i))
                while row:
                    c = (row.bit_length() - 1) // r
                    p = piv.get(c)
                    v = (row >> (r * c)) & (self.q - 1)
                    if p is None:
                        piv[c] = self.scal_mul(self.inv(v), row, nbR)
                        rank += 1
                        break
                    row ^= self.scal_mul(v, p, nbR)
            # P <- T*P mod F  (F monic; leading coefficient of P need not be 1)
            P <<= r
            while P:
                dA = self.deg(P)
                if dA < n:
                    break
                P ^= self.scal_mul(self.lead(P), F, nbF) << (r * (dA - n))
        return -1 if ((n - rank) & 1) else 1


# =====================================================================================
# 3.  Boolean ANF + alternating-form rank
# =====================================================================================
def anf_and_symp_rank(bits, nvars):
    """Return (max_anf_deg, {deg:count}, rank_{F2}(B), signed_sum) on F_2^{nvars}.

    B is the alternating matrix of the degree-2 part of the ANF (valid when max_deg<=2).
    signed_sum = sum_x (-1)^{bit(x)}.
    """
    N = 1 << nvars
    a = list(bits)
    for b in range(nvars):
        step = 1 << b
        for i in range(0, N, 2 * step):
            for j in range(step):
                a[i + j + step] ^= a[i + j]
    max_d = max((i.bit_count() for i, v in enumerate(a) if v), default=0)
    cnts = {}
    for i, v in enumerate(a):
        if v:
            d = i.bit_count()
            cnts[d] = cnts.get(d, 0) + 1
    brows = [0] * nvars
    for i in range(nvars):
        for j in range(i + 1, nvars):
            if a[(1 << i) | (1 << j)]:
                brows[i] |= 1 << j
                brows[j] |= 1 << i
    basis = {}
    rank = 0
    for row in brows:
        while row:
            b = row.bit_length() - 1
            p = basis.get(b)
            if p is None:
                basis[b] = row
                rank += 1
                break
            row ^= p
    tot = sum(-1 if x else 1 for x in bits)
    return max_d, cnts, rank, tot


# =====================================================================================
# 4.  Contexts (uniform interface for q = 2, 4, 8)
# =====================================================================================
class Ctx2:
    q = 2
    r = 1
    tag = "F_2[T]"
    T = 2
    ONE = 1
    h0 = (1, 2, 3)            # h_0 in {1, T, T+1}
    h0sq = (1, 4, 5)          # h_0^2 in {1, T^2, T^2+1}

    def monic(self, d):
        return [(1 << d) | x for x in range(1 << d)]

    def resid(self, d):
        return list(range(1 << d))

    def nq(self, k):
        return 1 << k

    def nvars(self, k):
        return k

    def Q(self, k, q):
        return (1 << k) | q

    def mul(self, a, b):
        return gf2_mul(a, b)

    def Tpow(self, j):
        return 1 << j

    def deg(self, P):
        return P.bit_length() - 1

    def gcd(self, a, b):
        return gf2_gcd(a, b)

    def coprime(self, a, b):
        return gf2_gcd(a, b) == 1

    def mu(self, F):
        return mu2(F)

    def classify(self, P):
        sf, om = omega2(P)
        if not sf:
            return "nonsqfree"
        return "irred" if om == 1 else "sqfree_composite"

    def split(self, F0, F1):
        """F_0^2 + T F_1^2"""
        return gf2_sq(F0) ^ (gf2_sq(F1) << 1)


class CtxQ:
    def __init__(self, r):
        self.f = Fq(r)
        self.r = r
        self.q = 1 << r
        self.tag = "F_%d[T]" % self.q
        self.ONE = 1
        self.T = 1 << r
        self.h0 = (1, self.T, self.T | 1)
        self.h0sq = (1, 1 << (2 * r), (1 << (2 * r)) | 1)

    def monic(self, d):
        return [(1 << (self.r * d)) | x for x in range(1 << (self.r * d))]

    def resid(self, d):
        return list(range(1 << (self.r * d)))

    def nq(self, k):
        return 1 << (self.r * k)

    def nvars(self, k):
        return self.r * k

    def Q(self, k, q):
        return (1 << (self.r * k)) | q

    def mul(self, a, b):
        return self.f.mulpoly(a, b)

    def Tpow(self, j):
        return 1 << (self.r * j)

    def deg(self, P):
        return self.f.deg(P)

    def gcd(self, a, b):
        return self.f.gcd(a, b)

    def coprime(self, a, b):
        # gcd is only defined up to units, so test its degree
        return self.f.deg(self.f.gcd(a, b)) <= 0

    def mu(self, F):
        return self.f.mu(F)

    def classify(self, P):
        sf, om = self.f.omega(P)
        if not sf:
            return "nonsqfree"
        return "irred" if om == 1 else "sqfree_composite"

    def split(self, F0, F1):
        f = self.f
        return f.sq(F0) ^ (f.sq(F1) << self.r)


# =====================================================================================
# 5.  Self-tests
# =====================================================================================
def _f2_irreds(D):
    irreds = []
    for f in range(2, 1 << (D + 1)):
        d = f.bit_length() - 1
        if all(gf2_mod(f, g) != 0 for g in irreds if g.bit_length() - 1 <= d // 2):
            irreds.append(f)
    return irreds


def _f2_mu_trial(f, irreds):
    cur, om = f, 0
    for g in irreds:
        c = 0
        while gf2_mod(cur, g) == 0:
            cur, _ = gf2_divmod(cur, g)
            c += 1
        if c >= 2:
            return 0
        om += c
    return -1 if (om & 1) else 1


def _q_irreds(ctx, D):
    fq = ctx.f
    irreds = []
    for d in range(1, D + 1):
        for f in ctx.monic(d):
            if all(fq.mod(f, g) != 0 for g in irreds if fq.deg(g) <= d // 2):
                irreds.append(f)
    return irreds


def _q_mu_trial(fq, F, irreds):
    """Exact Mobius by trial division.

    Only irreducibles of degree <= deg(F)//2 are tested (list is degree-sorted); the
    remaining cofactor then has all factors of degree > deg(F)//2, hence at most one
    factor, hence is irreducible.
    """
    cur = fq.monic(F)
    d = fq.deg(cur)
    if d <= 0:
        return 1
    om = 0
    for g in irreds:
        if fq.deg(g) > d // 2:
            break
        c = 0
        while fq.mod(cur, g) == 0:
            cur = fq.divmod(cur, g)[0]
            c += 1
        if c >= 2:
            return 0
        om += c
    if fq.deg(cur) > 0:
        om += 1
    return -1 if (om & 1) else 1


def selftest(verbose=True):
    t0 = time.time()
    # (1) starter cross-check: all 126 monic polys deg<=6 over F_2[T]
    irreds = _f2_irreds(6)
    cnt = 0
    for f in range(2, 1 << 7):
        assert mu2(f) == _f2_mu_trial(f, irreds), f
        cnt += 1
    assert cnt == 126
    print("[PASS] mu2 == trial-division Mobius on all %d monic polys deg<=6 over F_2[T]." % cnt)

    # (2) mu2 == mu2_ref on all polys deg<=10
    for f in range(2, 1 << 11):
        assert mu2(f) == mu2_ref(f), f
    print("[PASS] mu2 (incremental Frobenius table) == mu2_ref on all %d polys deg<=10." % (2 ** 11 - 2))

    # (3) generic Fq(r=1) packed mu == bitmask mu2 on all polys deg<=8
    c1 = CtxQ(1)
    for f in range(2, 1 << 9):
        assert c1.mu(f) == mu2(f), f
    print("[PASS] Fq(r=1) packed mu == bitmask mu2 on all polys deg<=8.")

    # (4) F_4 / F_8 packed mu vs trial division (all monic polys up to degree D)
    for r, D in ((2, 5), (3, 4)):
        ctx = CtxQ(r)
        irr = _q_irreds(ctx, D)
        n = 0
        for d in range(1, D + 1):
            for f in ctx.monic(d):
                assert ctx.mu(f) == _q_mu_trial(ctx.f, f, irr), (r, f)
                n += 1
        print("[PASS] F_%d[T] packed mu == trial-division Mobius on all %d monic polys deg<=%d."
              % (1 << r, n, D))

    # (5) squarefree criterion: mu(F_Q)!=0 <=> gcd(R,F_1)=1  (and the shifted version)
    ctx = Ctx2()
    checks = 0
    for cx, dmax, ks in ((Ctx2(), 3, (2, 3)), (CtxQ(2), 2, (2,)), (CtxQ(3), 1, (2,))):
        for d in range(1, dmax + 1):
            for F1 in cx.monic(d):
                for R in cx.resid(d):
                    for k in ks:
                        for q in range(cx.nq(k)):
                            F0 = R ^ cx.mul(F1, cx.Q(k, q))
                            FQ = cx.split(F0, F1)
                            assert (cx.mu(FQ) != 0) == cx.coprime(R, F1)
                            for i in range(3):
                                assert ((cx.mu(FQ ^ cx.h0sq[i]) != 0)
                                        == cx.coprime(R ^ cx.h0[i], F1))
                            checks += 1
    print("[PASS] squarefree criterion mu(F_Q+h0^2)!=0 <=> gcd(R+h0,F_1)=1 on %d triples "
          "(F_2, F_4, F_8)." % checks)

    # (6) radical law |S| in {0, 2^(k-rho)} for quadratic fibres (rho = rank(B)/2)
    tested = 0
    for d in (2, 3):
        for F1 in ctx.monic(d):
            for R in ctx.resid(d):
                if ctx.gcd(R, F1) != 1 or ctx.gcd(R ^ 1, F1) != 1:
                    continue
                for k in (3, 4, 5):
                    bits, S = [], 0
                    for q in range(ctx.nq(k)):
                        F0 = R ^ ctx.mul(F1, ctx.Q(k, q))
                        FQ = ctx.split(F0, F1)
                        a, b = ctx.mu(FQ), ctx.mu(FQ ^ 1)
                        bits.append(1 if a * b == -1 else 0)
                        S += a * b
                    deg, _, rk, tot = anf_and_symp_rank(bits, k)
                    assert tot == S
                    assert deg <= 2
                    assert rk % 2 == 0
                    assert abs(S) in (0, 1 << (k - rk // 2)), (d, F1, R, k, S, rk)
                    tested += 1
    print("[PASS] radical law |S| in {0, 2^(k-rho)} on %d quadratic fibres." % tested)

    # (7) F_1 classification must reproduce the monic irreducible counts over F_2[T]
    exp = {1: 2, 2: 1, 3: 2, 4: 3, 5: 6, 6: 9}
    c2 = Ctx2()
    for d in range(1, 7):
        cnt = sum(1 for f in c2.monic(d) if c2.classify(f) == "irred")
        assert cnt == exp[d], (d, cnt)
    print("[PASS] F_1 classification reproduces monic irreducible counts 2,1,2,3,6,9.")

    # (8) micro-benchmark (sizes the sweeps)
    Fbig = gf2_sq((1 << 13) | 0x1234) ^ (gf2_sq((1 << 6) | 0x2D) << 1)
    t = time.time()
    for _ in range(2000):
        mu2(Fbig)
    dt = (time.time() - t) / 2000
    print("[INFO] mu2 on deg-%d poly: %.1f us/call" % (Fbig.bit_length() - 1, dt * 1e6))
    ctx4 = CtxQ(2)
    F4big = ctx4.split((1 << 12) | 0x123, (1 << 6) | 0x1D)
    t = time.time()
    for _ in range(500):
        ctx4.mu(F4big)
    dt = (time.time() - t) / 500
    print("[INFO] F_4 mu on deg-%d poly: %.1f us/call" % (ctx4.f.deg(F4big), dt * 1e6))
    ctx8 = CtxQ(3)
    F8big = ctx8.split((1 << 12) | 0x123, (1 << 6) | 0x1D)
    t = time.time()
    for _ in range(500):
        ctx8.mu(F8big)
    dt = (time.time() - t) / 500
    print("[INFO] F_8 mu on deg-%d poly: %.1f us/call" % (ctx8.f.deg(F8big), dt * 1e6))
    print("SELFTEST_OK  (%.2fs)" % (time.time() - t0))


# =====================================================================================
# 6.  Section 1: exhaustive rank / radical-vanishing / Sigma census
# =====================================================================================
def _bump(d, key, inc=1):
    d[key] = d.get(key, 0) + inc


def census(ctx, d_list, k_list, tag, log=print):
    """Exhaustive (F_1,R,Q) census.  For every fibre (F_1,R) with gcd(R,F_1)=1 we build
    F_Q = (R+F_1 Q)^2 + T F_1^2 for all q^k monic Q and evaluate mu at the four shifts
    0, 1, T^2, T^2+1  (i.e. h_0 in {1, T, T+1} for the pair correlation)."""
    res = {}
    for d in d_list:
        F1s = ctx.monic(d)
        Rs = ctx.resid(d)
        for k in k_list:
            t0 = time.time()
            nq = ctx.nq(k)
            nvars = ctx.nvars(k)
            A = {
                "fibers_total": 0, "fibers_sf": 0, "fibers_skipped": 0, "spot_checked": 0,
                "valid": [0, 0, 0], "S_sum": [0, 0, 0], "S_l1": [0, 0, 0],
                "tot_zero": [0, 0, 0], "max_rank": [0, 0, 0], "deg_viol": [0, 0, 0],
                "rank_hist": [{}, {}, {}], "pair_deg_all": [{}, {}, {}],
                "pair_deg_valid": [{}, {}, {}], "single_deg": {},
                "p3_deg": {}, "p3_fibers": 0, "p4_deg": {}, "p4_fibers": 0,
                "law_viol": 0, "mu_zero": 0, "S_hist": [{}, {}, {}],
                "cls_fibers": {}, "cls_rank": {}, "cls_S": {}, "cls_L1": {},
            }
            for F1 in F1s:
                cls = ctx.classify(F1)
                A["cls_fibers"][cls] = A["cls_fibers"].get(cls, 0) + 1
                if cls not in A["cls_rank"]:
                    A["cls_rank"][cls] = [{}, {}, {}]
                    A["cls_S"][cls] = [0, 0, 0]
                    A["cls_L1"][cls] = [0, 0, 0]
                for R in Rs:
                    A["fibers_total"] += 1
                    g0 = ctx.coprime(R, F1)
                    if not g0:
                        # F_Q is non-squarefree for every Q  =>  every product vanishes
                        A["fibers_skipped"] += 1
                        if A["spot_checked"] < 1:
                            for q in range(nq):
                                F0 = R ^ ctx.mul(F1, ctx.Q(k, q))
                                FQ = ctx.split(F0, F1)
                                assert ctx.mu(FQ) == 0, "non-squarefree fibre must give mu=0"
                            A["spot_checked"] += 1
                        continue
                    A["fibers_sf"] += 1
                    v = [ctx.coprime(R ^ ctx.h0[i], F1) for i in range(3)]
                    m = [[0] * nq for _ in range(4)]
                    for q in range(nq):
                        F0 = R ^ ctx.mul(F1, ctx.Q(k, q))
                        FQ = ctx.split(F0, F1)
                        m[0][q] = ctx.mu(FQ)
                        m[1][q] = ctx.mu(FQ ^ ctx.h0sq[0])
                        m[2][q] = ctx.mu(FQ ^ ctx.h0sq[1])
                        m[3][q] = ctx.mu(FQ ^ ctx.h0sq[2])
                        if m[0][q] == 0:
                            A["mu_zero"] += 1
                    bits = [1 if x == -1 else 0 for x in m[0]]
                    dg, _, _, _ = anf_and_symp_rank(bits, nvars)
                    _bump(A["single_deg"], dg)
                    for i in range(3):
                        bits = [1 if m[0][q] * m[i + 1][q] == -1 else 0 for q in range(nq)]
                        dg, _, rk, tot = anf_and_symp_rank(bits, nvars)
                        _bump(A["pair_deg_all"][i], dg)
                        if dg > 2:
                            A["deg_viol"][i] += 1
                        if not v[i]:
                            continue
                        S = sum(m[0][q] * m[i + 1][q] for q in range(nq))
                        assert tot == S, "ANF signed sum must equal the exact correlation"
                        _bump(A["pair_deg_valid"][i], dg)
                        _bump(A["S_hist"][i], S)
                        A["valid"][i] += 1
                        A["S_sum"][i] += S
                        A["S_l1"][i] += abs(S)
                        if S == 0:
                            A["tot_zero"][i] += 1
                        if rk % 2 == 1 or abs(S) not in (0, 1 << (nvars - rk // 2)):
                            A["law_viol"] += 1
                        e = A["rank_hist"][i].get(rk)
                        if e is None:
                            e = [0, 0, 0]
                            A["rank_hist"][i][rk] = e
                        e[0] += 1
                        e[1] += S
                        e[2] += abs(S)
                        e2 = A["cls_rank"][cls][i].get(rk)
                        if e2 is None:
                            e2 = [0, 0, 0]
                            A["cls_rank"][cls][i][rk] = e2
                        e2[0] += 1
                        e2[1] += S
                        e2[2] += abs(S)
                        A["cls_S"][cls][i] += S
                        A["cls_L1"][cls][i] += abs(S)
                        if rk > A["max_rank"][i]:
                            A["max_rank"][i] = rk
                    if v[0] and v[1]:
                        bits = [1 if m[0][q] * m[1][q] * m[2][q] == -1 else 0 for q in range(nq)]
                        dg, _, _, _ = anf_and_symp_rank(bits, nvars)
                        _bump(A["p3_deg"], dg)
                        A["p3_fibers"] += 1
                    if v[0] and v[1] and v[2]:
                        bits = [1 if m[0][q] * m[1][q] * m[2][q] * m[3][q] == -1
                                else 0 for q in range(nq)]
                        dg, _, _, _ = anf_and_symp_rank(bits, nvars)
                        _bump(A["p4_deg"], dg)
                        A["p4_fibers"] += 1
            N_sf = A["fibers_sf"] * nq
            rec = {
                "q": ctx.q, "d": d, "k": k, "nq": nq, "nvars": nvars, "tag": tag,
                "fibers_total": A["fibers_total"], "fibers_sf": A["fibers_sf"],
                "fibers_skipped": A["fibers_skipped"], "spot_checked": A["spot_checked"],
                "triples_sf": N_sf, "valid": A["valid"], "S_sum": A["S_sum"],
                "S_l1": A["S_l1"], "tot_zero": A["tot_zero"], "max_rank": A["max_rank"],
                "deg_viol": A["deg_viol"], "law_viol": A["law_viol"], "mu_zero": A["mu_zero"],
                "rank_hist": [{str(r): e for r, e in h.items()} for h in A["rank_hist"]],
                "pair_deg_all": [{str(x): c for x, c in h.items()} for h in A["pair_deg_all"]],
                "pair_deg_valid": [{str(x): c for x, c in h.items()} for h in A["pair_deg_valid"]],
                "single_deg": {str(x): c for x, c in A["single_deg"].items()},
                "S_hist": [{str(x): c for x, c in h.items()} for h in A["S_hist"]],
                "p3_deg": {str(x): c for x, c in A["p3_deg"].items()},
                "p3_fibers": A["p3_fibers"],
                "p4_deg": {str(x): c for x, c in A["p4_deg"].items()},
                "p4_fibers": A["p4_fibers"],
                "cls_fibers": A["cls_fibers"],
                "cls_S": A["cls_S"], "cls_L1": A["cls_L1"],
                "cls_rank": {c: [{str(r): e for r, e in h.items()} for h in v]
                             for c, v in A["cls_rank"].items()},
                "secs": round(time.time() - t0, 2),
            }
            res["d%dk%d" % (d, k)] = rec
            log("  [%s] q=%d d=%d k=%d  fibres=%d (sf=%d)  triples=%d  "
                "Sigma=%s  L1=%s  deg_viol=%s  law_viol=%d  maxrank=%s  (%.1fs)"
                % (tag, ctx.q, d, k, A["fibers_total"], A["fibers_sf"], N_sf,
                   A["S_sum"], A["S_l1"], A["deg_viol"], A["law_viol"], A["max_rank"],
                   rec["secs"]))
    return res


# =====================================================================================
# 7.  Section 2.1: odd-exponent shift dual (swap F_0 <-> F_1)
# =====================================================================================
def odd_dual(ctx, m_list, k_list, tag, log=print):
    """F_1 = R' + F_0 Q' (deg F_0 = m), F = F_0^2 + T F_1^2, shift h = T h_1^2 (h_1=1,T
    gives h = T, T^3).  Then F + h = F_0^2 + T (F_1+h_1)^2."""
    res = {}
    for mdeg in m_list:
        F0s = ctx.monic(mdeg)
        Rs = ctx.resid(mdeg)
        for k in k_list:
            nq = ctx.nq(k)
            nvars = ctx.nvars(k)
            for hi, h1 in enumerate((ctx.ONE, ctx.T)):
                t0 = time.time()
                A = {"fibers": 0, "deg_viol": 0, "law_viol": 0, "single_deg": {},
                     "pair_deg": {}, "S_sum": 0, "S_l1": 0, "tot_zero": 0,
                     "max_rank": 0, "rank_hist": {}, "S_hist": {}}
                for F0 in F0s:
                    for Rp in Rs:
                        if not ctx.coprime(Rp, F0) or not ctx.coprime(Rp ^ h1, F0):
                            continue
                        A["fibers"] += 1
                        sb, pb, S = [], [], 0
                        for q in range(nq):
                            F1 = Rp ^ ctx.mul(F0, ctx.Q(k, q))
                            a = ctx.mu(ctx.split(F0, F1))
                            b = ctx.mu(ctx.split(F0, F1 ^ h1))
                            sb.append(1 if a == -1 else 0)
                            pb.append(1 if a * b == -1 else 0)
                            S += a * b
                        dg, _, _, _ = anf_and_symp_rank(sb, nvars)
                        _bump(A["single_deg"], dg)
                        dg, _, rk, tot = anf_and_symp_rank(pb, nvars)
                        _bump(A["pair_deg"], dg)
                        if dg > 2:
                            A["deg_viol"] += 1
                        assert tot == S
                        A["S_sum"] += S
                        A["S_l1"] += abs(S)
                        _bump(A["S_hist"], S)
                        if S == 0:
                            A["tot_zero"] += 1
                        if rk % 2 == 1 or abs(S) not in (0, 1 << (nvars - rk // 2)):
                            A["law_viol"] += 1
                        e = A["rank_hist"].get(rk)
                        if e is None:
                            e = [0, 0, 0]
                            A["rank_hist"][rk] = e
                        e[0] += 1
                        e[1] += S
                        e[2] += abs(S)
                        if rk > A["max_rank"]:
                            A["max_rank"] = rk
                key = "m%dk%dh%d" % (mdeg, k, hi)
                rec = {
                    "q": ctx.q, "m": mdeg, "k": k, "h1": hi, "tag": tag,
                    "nq": nq, "nvars": nvars, "fibers": A["fibers"],
                    "triples": A["fibers"] * nq,
                    "S_sum": A["S_sum"], "S_l1": A["S_l1"], "tot_zero": A["tot_zero"],
                    "max_rank": A["max_rank"], "deg_viol": A["deg_viol"],
                    "law_viol": A["law_viol"],
                    "single_deg": {str(x): c for x, c in A["single_deg"].items()},
                    "pair_deg": {str(x): c for x, c in A["pair_deg"].items()},
                    "S_hist": {str(x): c for x, c in A["S_hist"].items()},
                    "rank_hist": {str(r): e for r, e in A["rank_hist"].items()},
                    "secs": round(time.time() - t0, 2),
                }
                res[key] = rec
                log("  [%s] q=%d m=%d k=%d h1=%d  fibres=%d  Sigma=%d  L1=%d  deg_viol=%d "
                    "law_viol=%d  maxrank=%d  (%.1fs)"
                    % (tag, ctx.q, mdeg, k, hi, A["fibers"], A["S_sum"], A["S_l1"],
                       A["deg_viol"], A["law_viol"], A["max_rank"], rec["secs"]))
    return res


# =====================================================================================
# 8.  Section 2.3: char-2 binary Goldbach slice
# =====================================================================================
def goldbach(ctx, cases, tag, log=print):
    """N = N_0^2 + T N_1^2 is monic of degree 2m with m = d+k (deg N_0 = m, deg N_1 <= m-1).
    Along the coset F_0 = R + F_1 Q we measure, as functions of Q,
        g(Q) = mu(N - F_Q)   and   c(Q) = mu(F_Q) mu(N - F_Q),
    comparing the diagonal case N_1 = F_1 against generic N_1 != F_1."""
    res = {}
    for (d, k) in cases:
        t0 = time.time()
        m = d + k
        nq = ctx.nq(k)
        nvars = ctx.nvars(k)
        allN0 = ctx.monic(m)
        if len(allN0) <= 64:
            N0s = allN0
        else:
            stride = len(allN0) // 32
            N0s = [allN0[i] for i in range(0, len(allN0), stride)][:32]
        generic = [ctx.Tpow(j) for j in range(0, m)]     # 1, T, ..., T^{m-1}
        A = {}
        for mode in ("diagonal", "generic"):
            A[mode] = {"combos": 0, "g_deg": {}, "c_deg": {}, "S_hist": {}, "supp_hist": {},
                       "S_sum": 0, "S_l1": 0, "cdeg_gt2": 0, "gdeg_gt2": 0}
        ident_checked = 0
        for F1 in ctx.monic(d):
            for R in ctx.resid(d):
                if not ctx.coprime(R, F1):
                    continue
                F0s = [R ^ ctx.mul(F1, ctx.Q(k, q)) for q in range(nq)]
                FQs = [ctx.split(F0, F1) for F0 in F0s]
                mFQ = [ctx.mu(FQ) for FQ in FQs]
                for N1 in [F1] + [c for c in generic if c != F1]:
                    mode = "diagonal" if N1 == F1 else "generic"
                    a = A[mode]
                    for N0 in N0s:
                        N = ctx.split(N0, N1)
                        gb, cb, S, supp = [], [], 0, 0
                        for q in range(nq):
                            if ident_checked < 4:
                                assert (N ^ FQs[q]) == ctx.split(N0 ^ F0s[q], N1 ^ F1)
                                ident_checked += 1
                            b = ctx.mu(N ^ FQs[q])
                            if mode == "diagonal":
                                # N - F_Q = (N_0+F_0)^2 : mu = 1 iff N_0+F_0 is a nonzero unit
                                G = N0 ^ F0s[q]
                                assert b == (1 if (G and ctx.deg(G) <= 0) else 0)
                            gb.append(1 if b == -1 else 0)
                            cb.append(1 if mFQ[q] * b == -1 else 0)
                            S += mFQ[q] * b
                            if b != 0:
                                supp += 1
                        a["combos"] += 1
                        dg, _, _, _ = anf_and_symp_rank(gb, nvars)
                        dc, _, _, _ = anf_and_symp_rank(cb, nvars)
                        _bump(a["g_deg"], dg)
                        _bump(a["c_deg"], dc)
                        _bump(a["S_hist"], S)
                        _bump(a["supp_hist"], supp)
                        a["S_sum"] += S
                        a["S_l1"] += abs(S)
                        if dg > 2:
                            a["gdeg_gt2"] += 1
                        if dc > 2:
                            a["cdeg_gt2"] += 1
        key = "d%dk%d" % (d, k)
        rec = {"q": ctx.q, "d": d, "k": k, "m": m, "nq": nq, "nvars": nvars, "tag": tag,
               "n_N0": len(N0s), "n_generic_N1": len(generic),
               "identity_checks": ident_checked, "secs": round(time.time() - t0, 2)}
        for mode in ("diagonal", "generic"):
            a = A[mode]
            rec[mode] = {x: (a[x] if not isinstance(a[x], dict) else
                             {str(y): c for y, c in a[x].items()}) for x in a}
        res[key] = rec
        log("  [%s] q=%d d=%d k=%d m=%d  N0=%d  diag: combos=%d gdeg=%s cdeg=%s S=%s | "
            "generic: combos=%d gdeg=%s cdeg=%s S=%s (%.1fs)"
            % (tag, ctx.q, d, k, m, len(N0s),
               rec["diagonal"]["combos"], rec["diagonal"]["g_deg"], rec["diagonal"]["c_deg"],
               rec["diagonal"]["S_hist"],
               rec["generic"]["combos"], rec["generic"]["g_deg"], rec["generic"]["c_deg"],
               rec["generic"]["S_hist"], rec["secs"]))
    return res


# =====================================================================================
# 9.  CLI
# =====================================================================================
SECTIONS = ["selftest", "f2_census", "f4_census", "f2_odd_dual", "f4_odd_dual",
            "goldbach", "summary"]


def _parse_list(s, default):
    if not s:
        return list(default)
    return [int(x) for x in s.split(",") if x.strip()]


def main(argv):
    sec = "all"
    dlist = klist = mlist = None
    jdir = None
    suffix = ""
    i = 1
    while i < len(argv):
        a = argv[i]
        if a == "--section":
            sec = argv[i + 1]
            i += 2
        elif a == "--dlist":
            dlist = argv[i + 1]
            i += 2
        elif a == "--klist":
            klist = argv[i + 1]
            i += 2
        elif a == "--mlist":
            mlist = argv[i + 1]
            i += 2
        elif a == "--json":
            jdir = argv[i + 1]
            i += 2
        elif a == "--suffix":
            suffix = argv[i + 1]
            i += 2
        elif a == "--list":
            print("\n".join(SECTIONS))
            return 0
        else:
            raise SystemExit("unknown arg " + a)
    todo = SECTIONS[:-1] if sec == "all" else [sec]
    out = {}
    t0 = time.time()
    for s in todo:
        print("=== SECTION %s%s ===" % (s, suffix))
        if s == "selftest":
            selftest()
        elif s == "f2_census":
            out[s] = census(Ctx2(), _parse_list(dlist, range(1, 7)),
                            _parse_list(klist, range(2, 8)), "F2")
        elif s == "f4_census":
            # default grid is d=1..3, k=2,3 (~60 s).  The (4,2) cell is added with
            #   --dlist 4 --klist 2     (~200 s);  (4,3) needs ~15 min and is out of budget.
            out[s] = census(CtxQ(2), _parse_list(dlist, (1, 2, 3)),
                            _parse_list(klist, (2, 3)), "F4")
        elif s == "f2_odd_dual":
            out[s] = odd_dual(Ctx2(), _parse_list(mlist, (1, 2, 3, 4, 5)),
                              _parse_list(klist, (2, 3, 4, 5, 6, 7)), "F2")
        elif s == "f4_odd_dual":
            out[s] = odd_dual(CtxQ(2), _parse_list(mlist, (1, 2, 3)),
                              _parse_list(klist, (2, 3)), "F4")
        elif s == "goldbach":
            out[s] = {"F2": goldbach(Ctx2(), [(1, 2), (2, 2), (2, 3), (3, 3)], "F2"),
                      "F4": goldbach(CtxQ(2), [(1, 2), (2, 2)], "F4"),
                      "F8": goldbach(CtxQ(3), [(1, 2)], "F8")}
        elif s == "summary":
            if not jdir:
                raise SystemExit("summary needs --json DIR")
            summary(jdir)
        else:
            raise SystemExit("unknown section " + s)
        if jdir:
            os.makedirs(jdir, exist_ok=True)
            with open(os.path.join(jdir, s + suffix + ".json"), "w", encoding="utf-8") as fh:
                json.dump(out.get(s, {}), fh, indent=1)
    print("ALL_SECTIONS_DONE %s%s  (%.1fs)" % (",".join(todo), suffix, time.time() - t0))
    return 0


# =====================================================================================
# 10.  Summary tables (reads the JSON shards written by --json)
# =====================================================================================
def _frac(x, y):
    return "0" if y == 0 else str(Fraction(x, y))


def _cellkey(s):
    return (int(s[1:s.index("k")]), int(s[s.index("k") + 1:]))


def summary(jdir, log=print):
    def load(prefix):
        out = {}
        for fn in sorted(os.listdir(jdir)):
            if fn.startswith(prefix) and fn.endswith(".json"):
                with open(os.path.join(jdir, fn), encoding="utf-8") as fh:
                    out[fn[:-5]] = json.load(fh)
        return out

    grand = {"fibers": 0, "triples": 0, "deg_viol": 0, "law_viol": 0, "mu_zero": 0}
    for pref, qname in (("f2_census", "F_2"), ("f4_census", "F_4")):
        shards = load(pref)
        if not shards:
            continue
        cells = []
        for _, recs in sorted(shards.items()):
            for key in sorted(recs, key=_cellkey):
                cells.append(recs[key])
        cells.sort(key=lambda r: (r["d"], r["k"]))
        log("\n#### %s census: rank / radical / Sigma ####" % qname)
        log("cell   N_sf    Nval(h0=1) Sigma(1)  |Sig|/N_sf  L1/N_sf   zerofrac  maxrk  rank_hist(h0=1) [r:count/Sigma/L1]")
        for r in cells:
            grand["fibers"] += r["fibers_sf"]
            grand["triples"] += r["triples_sf"]
            grand["deg_viol"] += sum(r["deg_viol"])
            grand["law_viol"] += r["law_viol"]
            grand["mu_zero"] += r["mu_zero"]
            N = r["triples_sf"]
            rh = " ".join("r%s:%s/%s/%s" % (k, v[0], v[1], v[2])
                          for k, v in sorted(r["rank_hist"][0].items(), key=lambda t: int(t[0])))
            log("d%dk%-3d %-7d %-11d %-9d %-11s %-9s %-9s %-6s %s"
                % (r["d"], r["k"], N, r["valid"][0] * r["nq"], r["S_sum"][0],
                   _frac(abs(r["S_sum"][0]), N), _frac(r["S_l1"][0], N),
                   _frac(r["tot_zero"][0], r["valid"][0]) if r["valid"][0] else "-",
                   r["max_rank"][0], rh))
        log("")
        log("cell   |Sigma|/N_sf  (h0=1 | h0=T | h0=T+1)      L1/N_sf (h0=1 | h0=T | h0=T+1)   zerofrac(T) zerofrac(T+1)")
        for r in cells:
            N = r["triples_sf"]
            log("d%dk%-3d %-42s %-42s %-12s %s"
                % (r["d"], r["k"],
                   " | ".join(_frac(abs(r["S_sum"][i]), N) for i in range(3)),
                   " | ".join(_frac(r["S_l1"][i], N) for i in range(3)),
                   _frac(r["tot_zero"][1], r["valid"][1]) if r["valid"][1] else "-",
                   _frac(r["tot_zero"][2], r["valid"][2]) if r["valid"][2] else "-"))
        log("")
        log("cell   single_ANF_deg             pair_ANF_deg(h0=1)     3pt_ANF_deg              4pt_ANF_deg")
        for r in cells:
            log("d%dk%-3d %-25s %-22s %-24s %s"
                % (r["d"], r["k"], r["single_deg"], r["pair_deg_valid"][0],
                   "%s (n=%d)" % (r["p3_deg"], r["p3_fibers"]),
                   "%s (n=%d)" % (r["p4_deg"], r["p4_fibers"])))
        log("")
        log("cell   F_1-class  nF1   rank_hist(h0=1) [r:count/Sigma/L1]              Sigma(h0=1)  L1(h0=1)")
        for r in cells:
            for cls in ("irred", "sqfree_composite", "nonsqfree"):
                if cls not in r["cls_rank"]:
                    continue
                rh = " ".join("r%s:%s/%s/%s" % (k, v[0], v[1], v[2])
                              for k, v in sorted(r["cls_rank"][cls][0].items(),
                                                 key=lambda t: int(t[0])))
                log("d%dk%-3d %-12s %-5d %-46s %-12s %s"
                    % (r["d"], r["k"], cls, r["cls_fibers"][cls], rh,
                       r["cls_S"][cls][0], r["cls_L1"][cls][0]))
    log("\n#### grand totals ####")
    log("squarefree fibres tested: %d ; triples: %d ; ANF_pair>2 violations: %d ; "
        "radical-law violations: %d ; mu(F_Q)=0 inside sf fibres: %d"
        % (grand["fibers"], grand["triples"], grand["deg_viol"], grand["law_viol"],
           grand["mu_zero"]))

    for pref, qname in (("f2_odd_dual", "F_2"), ("f4_odd_dual", "F_4")):
        shards = load(pref)
        if not shards:
            continue
        log("\n#### odd-shift dual (%s) ####" % qname)
        tot = {"fibers": 0, "triples": 0, "dv": 0, "lv": 0}
        for _, recs in sorted(shards.items()):
            for key in sorted(recs):
                r = recs[key]
                tot["fibers"] += r["fibers"]
                tot["triples"] += r["triples"]
                tot["dv"] += r["deg_viol"]
                tot["lv"] += r["law_viol"]
                log("%-12s fibres=%-6d triples=%-8d Sigma=%-8d L1=%-8d maxrank=%-3d "
                    "single=%s pair=%s"
                    % (key, r["fibers"], r["triples"], r["S_sum"], r["S_l1"], r["max_rank"],
                       r["single_deg"], r["pair_deg"]))
        log("TOTAL fibres=%d triples=%d deg_viol=%d law_viol=%d"
            % (tot["fibers"], tot["triples"], tot["dv"], tot["lv"]))

    gb = load("goldbach")
    if gb:
        log("\n#### Goldbach slice ####")
        for _, recs in sorted(gb.items()):
            for qtag in ("F2", "F4", "F8"):
                if qtag not in recs:
                    continue
                for key in sorted(recs[qtag], key=_cellkey):
                    r = recs[qtag][key]
                    for mode in ("diagonal", "generic"):
                        a = r[mode]
                        log("%s %-6s %-9s combos=%-6d g_deg=%-26s c_deg=%-26s "
                            "S_sum=%-6d cdeg>2=%-5d gdeg>2=%d"
                            % (qtag, key, mode, a["combos"], a["g_deg"], a["c_deg"],
                               a["S_sum"], a["cdeg_gt2"], a["gdeg_gt2"]))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
