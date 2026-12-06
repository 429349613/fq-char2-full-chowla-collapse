#!/usr/bin/env python3
"""
Standalone Verification Probe for Exponent-1 Fibre van der Corput Proofs (Cases A-D, Remark 6)
and Elementary 2^d-Point Square Hypercubes (Theorem 1.2, Remark 21,
both even and odd degree, via W_d and Proposition 5.6(i) / Theorem 14).

Pure Python 3.10+ standard library only. Run as:
    python -B -I verify_exponent_one_and_hypercubes.py
Optional JSON telemetry export for plotting:
    python -B -I verify_exponent_one_and_hypercubes.py --dump-json metrics.json
"""

from __future__ import annotations

import json
import math
import random
import sys
import time
from collections import Counter
from fractions import Fraction


# =========================================================================== #
#  1. Finite Field Arithmetic: GF(2^f) for f = 1..10 and GF(4)[T], GF(2)[T]
# =========================================================================== #

PRIMITIVE_POLYS_F2 = {
    1: 0b11,
    2: 0b111,
    3: 0b1011,
    4: 0b10011,
    5: 0b100101,
    6: 0b1000011,
    7: 0b10001001,
    8: 0b100011101,
    9: 0b1000010001,
    10: 0b10000001001,
}


class GF2f:
    """Exact arithmetic in E = GF(2^f) with fast 2D Walsh-Hadamard transform."""

    def __init__(self, f: int):
        self.f = f
        self.q = 1 << f
        self.mask = self.q - 1
        poly = PRIMITIVE_POLYS_F2[f]
        self.exp = [0] * (2 * self.mask + 2)
        self.log = [-1] * self.q
        x = 1
        for i in range(self.mask):
            self.exp[i] = x
            self.exp[i + self.mask] = x
            self.log[x] = i
            x <<= 1
            if x & self.q:
                x ^= poly
        assert len(set(self.exp[: self.mask])) == self.mask
        self.tr = [0] * self.q
        for a in range(self.q):
            s = 0
            cur = a
            for _ in range(f):
                s ^= cur
                cur = self.mul(cur, cur)
            assert cur == a and s in (0, 1)
            self.tr[a] = s
        # Precompute dual basis map for trace-pairing 2D FWHT
        duals = [0] * f
        for i in range(f):
            for cand in range(self.q):
                if all(self.tr[self.mul(1 << j, cand)] == (1 if j == i else 0) for j in range(f)):
                    duals[i] = cand
                    break
        self.dual_map = [0] * self.q
        for m in range(self.q):
            v = 0
            for i in range(f):
                if (m >> i) & 1:
                    v ^= duals[i]
            self.dual_map[m] = v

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
        """Compute a^{2^{-k}} = a^{2^{f - (k mod f)}} in GF(2^f)."""
        r = k % self.f
        if r == 0:
            return a
        return self.pow(a, 1 << (self.f - r))

    def sqrt(self, a: int) -> int:
        return self.pow2_inv(a, 1)

    @staticmethod
    def fwht_1d(arr: list[int]) -> list[int]:
        a = arr[:]
        h = 1
        n = len(a)
        while h < n:
            step = h << 1
            for i in range(0, n, step):
                for j in range(i, i + h):
                    u = a[j]
                    v = a[j + h]
                    a[j] = u + v
                    a[j + h] = u - v
            h = step
        return a

    def fwht_2d(self, grid_flat: list[int]) -> list[int]:
        """Compute sum_{a,b in E} grid[a*q + b] (-1)^{Tr(u*a + v*b)}."""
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
            col = [temp[a * q + v] for a in range(q)]
            fcol = self.fwht_1d(col)
            for ma in range(q):
                out[dmap[ma] * q + v] = fcol[ma]
        return out


# Generic F_q[T] polynomial ring (q in {2, 4}, polynomials as tuples of ints, trimmed)
class FqPolyRing:
    """Exact polynomial arithmetic over F_q[T] for q = 2^r (r = 1 or 2)."""

    def __init__(self, r: int):
        self.r = r
        self.q = 1 << r
        self.field = GF2f(r)
        self.zero: tuple[int, ...] = ()
        self.one: tuple[int, ...] = (1,)
        self.T: tuple[int, ...] = (0, 1)
        self._mu_cache: dict[tuple[int, ...], int] = {}

    @staticmethod
    def trim(p: list[int] | tuple[int, ...]) -> tuple[int, ...]:
        end = len(p)
        while end > 0 and p[end - 1] == 0:
            end -= 1
        return tuple(p[:end])

    @staticmethod
    def deg(p: tuple[int, ...]) -> int:
        return len(p) - 1

    def add(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        n = max(len(a), len(b))
        out = [0] * n
        for i in range(len(a)):
            out[i] ^= a[i]
        for i in range(len(b)):
            out[i] ^= b[i]
        return self.trim(out)

    def scale(self, c: int, a: tuple[int, ...]) -> tuple[int, ...]:
        if c == 0 or not a:
            return ()
        return tuple(self.field.mul(c, x) for x in a)

    def mul(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        if not a or not b:
            return ()
        out = [0] * (len(a) + len(b) - 1)
        fmul = self.field.mul
        for i, ai in enumerate(a):
            if ai == 0:
                continue
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] ^= fmul(ai, bj)
        return self.trim(out)

    def divmod(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
        assert b
        db = len(b) - 1
        lc_inv = self.field.inv(b[-1])
        rem = list(a)
        if len(rem) < len(b):
            return (), tuple(rem)
        q_arr = [0] * (len(rem) - db)
        fmul = self.field.mul
        for i in range(len(rem) - 1, db - 1, -1):
            c = rem[i]
            if c:
                fac = fmul(c, lc_inv)
                q_arr[i - db] = fac
                for j in range(db + 1):
                    rem[i - db + j] ^= fmul(fac, b[j])
        return self.trim(q_arr), self.trim(rem)

    def mod(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        return self.divmod(a, b)[1]

    def gcd(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        while b:
            a, b = b, self.mod(a, b)
        if not a:
            return ()
        return self.scale(self.field.inv(a[-1]), a)

    def inv_mod(self, a: tuple[int, ...], m: tuple[int, ...]) -> tuple[int, ...]:
        r0, r1 = m, self.mod(a, m)
        t0, t1 = (), (1,)
        while r1:
            q_p, r2 = self.divmod(r0, r1)
            t0, t1 = t1, self.add(t0, self.mul(q_p, t1))
            r0, r1 = r1, r2
        assert len(r0) == 1
        return self.mod(self.scale(self.field.inv(r0[0]), t0), m)

    def deriv(self, a: tuple[int, ...]) -> tuple[int, ...]:
        if len(a) <= 1:
            return ()
        out = [a[i] if (i % 2 == 1) else 0 for i in range(1, len(a))]
        return self.trim(out)

    def frob_split(self, F: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
        """Write F = F0^2 + T F1^2 -> return (F0, F1)."""
        f0 = []
        f1 = []
        for i, c in enumerate(F):
            sc = self.field.sqrt(c)
            if i % 2 == 0:
                f0.append(sc)
            else:
                f1.append(sc)
        return self.trim(f0), self.trim(f1)

    def frob_combine(self, F0: tuple[int, ...], F1: tuple[int, ...]) -> tuple[int, ...]:
        """Compute F0^2 + T F1^2."""
        n = max(2 * len(F0) - 1 if F0 else 0, 2 * len(F1) if F1 else 0)
        out = [0] * n
        for i, c in enumerate(F0):
            if c:
                out[2 * i] ^= self.field.mul(c, c)
        for i, c in enumerate(F1):
            if c:
                out[2 * i + 1] ^= self.field.mul(c, c)
        return self.trim(out)

    def pow_mod(self, base: tuple[int, ...], exp: int, mod: tuple[int, ...]) -> tuple[int, ...]:
        res = self.mod((1,), mod)
        b = self.mod(base, mod)
        e = exp
        while e > 0:
            if e & 1:
                res = self.mod(self.mul(res, b), mod)
            b = self.mod(self.mul(b, b), mod)
            e >>= 1
        return res

    def is_irreducible(self, p: tuple[int, ...]) -> bool:
        d = self.deg(p)
        if d <= 0 or p[-1] != 1:
            return False
        cur = self.T
        for _ in range(1, d // 2 + 1):
            cur = self.pow_mod(cur, self.q, p)
            if self.deg(self.gcd(self.add(cur, self.T), p)) > 0:
                return False
        return True

    def all_polys_lt(self, d: int) -> list[tuple[int, ...]]:
        if d <= 0:
            return [()]
        res = []
        q = self.q
        for idx in range(q ** d):
            coeffs = []
            x = idx
            for _ in range(d):
                coeffs.append(x % q)
                x //= q
            res.append(self.trim(coeffs))
        return res

    def all_monic(self, d: int) -> list[tuple[int, ...]]:
        if d == 0:
            return [(1,)]
        res = []
        q = self.q
        for idx in range(q ** d):
            coeffs = []
            x = idx
            for _ in range(d):
                coeffs.append(x % q)
                x //= q
            coeffs.append(1)
            res.append(tuple(coeffs))
        return res

    def factor(self, F: tuple[int, ...]) -> tuple[int, list[tuple[tuple[int, ...], int]]]:
        """Exact distinct-degree + Cantor-Zassenhaus / Berlekamp-free trial factorization."""
        assert F
        lc = F[-1]
        rem = self.scale(self.field.inv(lc), F)
        factors: list[tuple[tuple[int, ...], int]] = []
        # Distinct-degree + trial on small degrees (sufficient for deg <= 18)
        d = 1
        while self.deg(rem) >= 2 * d:
            # Find gcd(rem, T^{q^d} - T)
            h = self.add(self.pow_mod(self.T, self.q ** d, rem), self.T)
            g = self.gcd(rem, h)
            if self.deg(g) > 0:
                # Split g into irreducibles of degree d via trace splitting
                irreds = self._split_equal_degree(g, d)
                for p in irreds:
                    exp = 0
                    while True:
                        q_p, r_p = self.divmod(rem, p)
                        if not r_p:
                            exp += 1
                            rem = q_p
                        else:
                            break
                    if exp > 0:
                        factors.append((p, exp))
            d += 1
        if self.deg(rem) > 0:
            factors.append((rem, 1))
        # Handle square factors whose roots had multiplicity >= 2 (rem may have p^2 left if d*2 <= deg)
        # Re-check squarefreeness of each factor:
        clean_factors: dict[tuple[int, ...], int] = {}
        for p, e in factors:
            if self.is_irreducible(p):
                clean_factors[p] = clean_factors.get(p, 0) + e
            else:
                # p is a square (since DDF stripped distinct factors only if squarefree)
                p0, p1 = self.frob_split(p)
                assert not p1
                _, sub = self.factor(p0)
                for sp, se in sub:
                    clean_factors[sp] = clean_factors.get(sp, 0) + 2 * e * se
        return lc, sorted(clean_factors.items())

    def _split_equal_degree(self, g: tuple[int, ...], d: int) -> list[tuple[int, ...]]:
        """Deterministic char-2 trace splitting of a product of distinct deg-d irreducibles."""
        if self.deg(g) == d:
            return [g]
        # Make g squarefree first
        g_sf = self.divmod(g, self.gcd(g, self.deriv(g)))[0]
        if self.deg(g_sf) == d:
            return [g_sf]
        stack = [g_sf]
        out: list[tuple[int, ...]] = []
        rng = random.Random(1337 + d * 101 + len(g))
        r_bits = self.r * d
        while stack:
            cur = stack.pop()
            if self.deg(cur) == d:
                out.append(cur)
                continue
            deg_c = self.deg(cur)
            while True:
                # Random polynomial a of degree < deg_c
                a = self.trim([rng.randrange(self.q) for _ in range(deg_c)])
                if not a:
                    continue
                # Tr_{F_{2^{r*d}}/F_2}(a) = sum_{j=0}^{r*d-1} a^{2^j} mod cur
                tr_a = a
                pw = a
                for _ in range(r_bits - 1):
                    pw = self.mod(self.mul(pw, pw), cur)
                    tr_a = self.add(tr_a, pw)
                h = self.gcd(cur, tr_a)
                if 0 < self.deg(h) < deg_c:
                    stack.append(h)
                    stack.append(self.divmod(cur, h)[0])
                    break
        return out

    def mu(self, F: tuple[int, ...]) -> int:
        """Exact polynomial Mobius function over F_q[T] (memoized)."""
        if not F:
            return 0
        cached = self._mu_cache.get(F)
        if cached is not None:
            return cached
        if self.deg(F) == 0:
            self._mu_cache[F] = 1
            return 1
        F0, F1 = self.frob_split(F)
        if self.deg(self.gcd(F0, F1)) > 0:
            self._mu_cache[F] = 0
            return 0
        # Separable => squarefree! Count irreducible factors via distinct-degree factorization
        rem = self.scale(self.field.inv(F[-1]), F)
        n_factors = 0
        d = 1
        while self.deg(rem) >= 2 * d:
            h = self.add(self.pow_mod(self.T, self.q ** d, rem), self.T)
            g = self.gcd(rem, h)
            dg = self.deg(g)
            if dg > 0:
                assert dg % d == 0
                n_factors += dg // d
                rem = self.divmod(rem, g)[0]
            d += 1
        if self.deg(rem) > 0:
            n_factors += 1
        ans = -1 if (n_factors % 2 == 1) else 1
        self._mu_cache[F] = ans
        return ans

    def poly_to_idx(self, p: tuple[int, ...], bound_deg: int) -> int:
        res = 0
        q = self.q
        for i in range(min(len(p), bound_deg)):
            res += p[i] * (q ** i)
        return res

    def residue_lambda(self, z: tuple[int, ...], mod: tuple[int, ...]) -> int:
        """T^{-1}-coefficient of z / mod at infinity, in F_q."""
        r = self.mod(z, mod)
        d = self.deg(mod)
        if len(r) < d:
            return 0
        return self.field.mul(r[d - 1], self.field.inv(mod[-1]))

    def pairing(self, x: tuple[int, ...], y: tuple[int, ...], mod: tuple[int, ...]) -> int:
        """<x, y>_mod = Tr_{F_q/F_2}(lambda_mod(x * y)) in {0, 1}."""
        return self.field.tr[self.residue_lambda(self.mul(x, y), mod)]


class LocalCharEvaluator:
    """Precomputed exact evaluator for chi_{P^e, F1, h0}(A, B) with (A mod P^e, B mod P^e) memoization."""

    def __init__(self, ring: FqPolyRing, P: tuple[int, ...], e: int, F1: tuple[int, ...], h0: tuple[int, ...]):
        self.ring = ring
        self.P = P
        self.e = e
        self.F1 = F1
        self.h0 = h0
        self.h00, self.h01 = ring.frob_split(h0)
        Pe = (1,)
        for _ in range(e):
            Pe = ring.mul(Pe, P)
        self.Pe = Pe
        self.dp = ring.deg(P)
        self.f_ext = ring.r * self.dp
        _, self.D_poly = ring.frob_split(F1)
        self._cache: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}

        if e == 1:
            if self.f_ext == 1:
                self.sigma = ring.mod(ring.T, P)
            else:
                self.sigma = ring.pow_mod(ring.T, 1 << (self.f_ext - 2), P)
            self.sig2 = ring.mod(ring.mul(self.sigma, self.sigma), P)
            D_mod = ring.mod(self.D_poly, P)
            assert D_mod, "P must be a simple prime of F1"
            self.sigD = ring.mod(ring.mul(self.sigma, D_mod), P)
            self.D2_inv = ring.inv_mod(ring.mod(ring.mul(D_mod, D_mod), P), P)
        else:
            M_oth, rem_chk = ring.divmod(F1, Pe)
            assert not rem_chk
            self.M_oth = M_oth
            self.P2e = ring.mul(Pe, Pe)
            self.M = 2 * e
            P_der = ring.deriv(P)
            inv_Pder = ring.inv_mod(P_der, P)

            def ep_mul(u: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
                return ring.mod(ring.mul(u, v), P)

            def s_mul(a_s: list[tuple[int, ...]], b_s: list[tuple[int, ...]]) -> list[tuple[int, ...]]:
                out: list[tuple[int, ...]] = [() for _ in range(self.M)]
                for i in range(self.M):
                    ai = a_s[i]
                    if not ai:
                        continue
                    for j in range(self.M - i):
                        bj = b_s[j]
                        if bj:
                            out[i + j] = ring.add(out[i + j], ep_mul(ai, bj))
                return out

            def eval_poly_s(poly_t: tuple[int, ...], T_s: list[tuple[int, ...]]) -> list[tuple[int, ...]]:
                res: list[tuple[int, ...]] = [() for _ in range(self.M)]
                for k in range(len(poly_t) - 1, -1, -1):
                    res = s_mul(res, T_s)
                    if poly_t[k]:
                        res[0] = ring.add(res[0], (poly_t[k],))
                return res

            T_s: list[tuple[int, ...]] = [() for _ in range(self.M)]
            T_s[0] = ring.mod(ring.T, P)
            u_s: list[tuple[int, ...]] = [() for _ in range(self.M)]
            u_s[1] = (1,)
            for _ in range(self.M):
                diff = [ring.add(x, y) for x, y in zip(eval_poly_s(P, T_s), u_s)]
                Pder_val = eval_poly_s(P_der, T_s)
                inv_s: list[tuple[int, ...]] = [() for _ in range(self.M)]
                inv_s[0] = inv_Pder
                for k in range(1, self.M):
                    acc: tuple[int, ...] = ()
                    for i in range(1, k + 1):
                        acc = ring.add(acc, ep_mul(Pder_val[i], inv_s[k - i]))
                    inv_s[k] = ep_mul(acc, inv_Pder)
                step = s_mul(diff, inv_s)
                if all(not x for x in step):
                    break
                T_s = [ring.add(x, y) for x, y in zip(T_s, step)]
            assert eval_poly_s(P, T_s) == u_s
            self.T_s = T_s
            self.dT_s = [T_s[k + 1] if (k % 2 == 0 and k + 1 < self.M) else () for k in range(self.M)]
            D2 = ring.mul(self.D_poly, self.D_poly)
            self.D4 = ring.mul(D2, D2)
            self.D6 = ring.mul(self.D4, D2)
            self.M_oth_sq = ring.mul(M_oth, M_oth)

    def _ep_tr(self, u: tuple[int, ...]) -> int:
        ring = self.ring
        P = self.P
        s: tuple[int, ...] = ()
        cur = ring.mod(u, P)
        for _ in range(self.f_ext):
            s = ring.add(s, cur)
            cur = ring.mod(ring.mul(cur, cur), P)
        assert not s or len(s) == 1
        return 0 if not s else s[0]

    def __call__(self, A: tuple[int, ...], B: tuple[int, ...]) -> int:
        ring = self.ring
        a_m = ring.mod(A, self.Pe)
        b_m = ring.mod(B, self.Pe)
        key = (a_m, b_m)
        cached = self._cache.get(key)
        if cached is not None:
            return cached
        P = self.P
        F0 = ring.frob_combine(a_m, b_m)
        if not ring.mod(F0, P) or not ring.mod(ring.add(F0, self.h0), P):
            self._cache[key] = 0
            return 0
        if self.e == 1:
            def phi0(ap: tuple[int, ...], bp: tuple[int, ...]) -> int:
                u = ring.add(ring.mod(ap, P), ring.mod(ring.mul(self.sig2, ring.mod(bp, P)), P))
                y = ring.add(ring.mod(bp, P), self.sigD)
                y2 = ring.mod(ring.mul(y, y), P)
                y3 = ring.mod(ring.mul(y2, y), P)
                val = ring.mod(ring.mul(y3, ring.mod(ring.mul(self.D2_inv, ring.inv_mod(u, P)), P)), P)
                return self._ep_tr(val)
            p1 = phi0(a_m, b_m)
            p2 = phi0(ring.add(a_m, self.h00), ring.add(b_m, self.h01))
            ans = 1 if (p1 ^ p2) == 0 else -1
        else:
            def ep_mul(u: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
                return ring.mod(ring.mul(u, v), P)

            def s_mul(a_s: list[tuple[int, ...]], b_s: list[tuple[int, ...]]) -> list[tuple[int, ...]]:
                out: list[tuple[int, ...]] = [() for _ in range(self.M)]
                for i in range(self.M):
                    ai = a_s[i]
                    if not ai:
                        continue
                    for j in range(self.M - i):
                        bj = b_s[j]
                        if bj:
                            out[i + j] = ring.add(out[i + j], ep_mul(ai, bj))
                return out

            def eval_poly_s(poly_t: tuple[int, ...]) -> list[tuple[int, ...]]:
                res: list[tuple[int, ...]] = [() for _ in range(self.M)]
                for k in range(len(poly_t) - 1, -1, -1):
                    res = s_mul(res, self.T_s)
                    if poly_t[k]:
                        res[0] = ring.add(res[0], (poly_t[k],))
                return res

            def eval_psi(Ac: tuple[int, ...], Bc: tuple[int, ...]) -> int:
                F0c = ring.frob_combine(Ac, Bc)
                B2 = ring.mul(Bc, Bc)
                B4 = ring.mul(B2, B2)
                t1 = ring.mul(ring.T, ring.mul(B2, ring.add(B4, ring.mul(ring.T, self.D4))))
                t1 = ring.mul(t1, F0c)
                t2 = ring.mul((0, 0, 0, 1), ring.mul(self.D6, ring.mul(self.M_oth, self.Pe)))
                num = ring.add(t1, t2)
                den_u = ring.mul(ring.mul(F0c, F0c), self.M_oth_sq)
                Q_mod = ring.mod(ring.mul(num, ring.inv_mod(den_u, self.P2e)), self.P2e)
                coeff = s_mul(eval_poly_s(Q_mod), self.dT_s)[self.M - 1]
                return self._ep_tr(coeff)

            p1 = eval_psi(a_m, b_m)
            p2 = eval_psi(ring.add(a_m, self.h00), ring.add(b_m, self.h01))
            ans = 1 if (p1 ^ p2) == 0 else -1
        self._cache[key] = ans
        return ans


# =========================================================================== #
#  2. Linearized Polynomials, Moore Interpolation, and Hypercube Engine
# =========================================================================== #

def subspace_poly_coeffs(F: GF2f, basis: list[int]) -> list[int]:
    """Return [l_0, l_1, ..., l_d] for L_V(X) = prod_{v in V} (X + v) = sum_j l_j X^{2^j}."""
    # Iterative q-linearized product: L_{V + <e>}(X) = L_V(X)^2 + L_V(e) L_V(X)
    coeffs = [1]  # L_{0}(X) = X = 1 * X^{2^0}
    for e in basis:
        # Evaluate L(e)
        val = 0
        pw = e
        for c in coeffs:
            val ^= F.mul(c, pw)
            pw = F.mul(pw, pw)
        assert val != 0, "Basis must be F_2-linearly independent"
        # New poly: sum_j (c_j^2 X^{2^{j+1}} + val * c_j X^{2^j})
        nxt = [0] * (len(coeffs) + 1)
        for j, c in enumerate(coeffs):
            nxt[j] ^= F.mul(val, c)
            nxt[j + 1] ^= F.mul(c, c)
        coeffs = nxt
    assert coeffs[-1] == 1 and coeffs[0] != 0
    return coeffs


def eval_linearized(F: GF2f, coeffs: list[int], x: int) -> int:
    res = 0
    pw = x
    for c in coeffs:
        res ^= F.mul(c, pw)
        pw = F.mul(pw, pw)
    return res


def eval_adjoint(F: GF2f, coeffs: list[int], Y: int) -> int:
    """Evaluate L*(Y) = sum_j (c_j * Y)^{2^{-j}}."""
    res = 0
    for j, c in enumerate(coeffs):
        res ^= F.pow2_inv(F.mul(c, Y), j)
    return res


def solve_moore_interpolant(F: GF2f, basis: list[int], vals: list[int]) -> list[int]:
    """Solve sum_{i=0}^{d-1} c_i * basis[k]^{2^i} = vals[k] via Gaussian elimination in GF(2^f)."""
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
    # Gauss-Jordan elimination over GF(2^f)
    for col in range(d):
        piv = -1
        for r in range(col, d):
            if mat[r][col] != 0:
                piv = r
                break
        assert piv != -1, "Moore matrix must be nonsingular"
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


def build_hypercube_chi(
    F: GF2f,
    sigma: int,
    D: int,
    basis_eta: list[int],
    basis_s: list[int],
) -> tuple[list[int], list[int], list[int], list[int]]:
    """Build local hypercube character chi_P^V from Lemma 8. Returns (chi_flat, V_list, s_list, r_list)."""
    q = F.q
    d = len(basis_eta)
    N = 1 << d
    sig2 = F.mul(sigma, sigma)
    sigD = F.mul(sigma, D)
    D2_inv = F.inv(F.mul(D, D))

    V_list = [0] * N
    s_list = [0] * N
    r_list = [0] * N
    for mask in range(N):
        et = 0
        sv = 0
        for j in range(d):
            if (mask >> j) & 1:
                et ^= basis_eta[j]
                sv ^= basis_s[j]
        V_list[mask] = et
        s_list[mask] = sv
        r_list[mask] = et ^ F.mul(sig2, sv)
    assert len(set(V_list)) == N
    V_set = set(V_list)

    chi = [0] * (q * q)
    for a in range(q):
        base = a * q
        for b in range(q):
            x = a ^ F.mul(sig2, b)
            if x in V_set:
                continue
            acc = 0
            for idx in range(N):
                y = b ^ s_list[idx] ^ sigD
                y3 = F.mul(F.mul(y, y), y)
                acc ^= F.mul(y3, F.mul(D2_inv, F.inv(x ^ V_list[idx])))
            chi[base + b] = 1 if F.tr[acc] == 0 else -1
    return chi, V_list, s_list, r_list


def theorem14_spectrum(
    F: GF2f,
    sigma: int,
    D: int,
    basis_eta: list[int],
    basis_s: list[int],
    perturb: str | None = None,
) -> list[int]:
    """Compute full 2D Walsh spectrum via Round 2 Theorems 13-14 (with sign!)."""
    q = F.q
    d = len(basis_eta)
    N = 1 << d
    sig2 = F.mul(sigma, sigma)
    sigD = F.mul(sigma, D)
    D2_inv = F.inv(F.mul(D, D))

    L_coeffs = subspace_poly_coeffs(F, basis_eta)
    l0 = L_coeffs[0]
    l_dm1 = L_coeffs[d - 1]
    lam_coeffs = solve_moore_interpolant(F, basis_eta, basis_s)
    c_dm1 = lam_coeffs[d - 1]
    c_dm2 = lam_coeffs[d - 2] if d >= 2 else 0

    kappa1 = F.mul(l0, F.mul(c_dm1, c_dm1))
    term_k0_a = F.mul(c_dm1, F.mul(c_dm2, c_dm2))
    term_k0_b = F.mul(l_dm1, F.mul(c_dm1, F.mul(c_dm1, c_dm1)))
    kappa0 = F.mul(l0, term_k0_a ^ term_k0_b)

    if perturb == "kappa1":
        kappa1 ^= 1
    elif perturb == "kappa0":
        kappa0 ^= F.exp[0] if F.tr[F.mul(1, D2_inv)] == 1 else next(z for z in range(1, q) if F.tr[F.mul(z, D2_inv)] == 1)

    # Precompute L_hat(Z) = sum_{j=0}^d l_j^{2^{-j}} Z^{2^{d-j}}
    # and alpha_V = (l0^{1/2} * D^{-1})^{1/N}
    alpha_V = F.pow2_inv(F.mul(F.sqrt(l0), F.inv(D)), d)
    Lhat_table = [0] * q
    for Z in range(q):
        val = 0
        for j in range(d + 1):
            lj_inv = F.pow2_inv(L_coeffs[j], j)
            Z_pw = F.pow(Z, 1 << (d - j))
            val ^= F.mul(lj_inv, Z_pw)
        Lhat_table[Z] = val

    # Precompute root counts #{t in E : L_hat(alpha_V t^3 + w_tilde^{1/N} t^2) = u_tilde}
    # grouped by w_tilde
    V_perp = set(Lhat_table)
    assert len(V_perp) == q // N

    out = [0] * (q * q)
    # Build table by w_tilde first: for each w_tilde in E, histogram of L_hat(Z_{w_tilde}(t))
    t2_tab = [F.mul(t, t) for t in range(q)]
    t3_tab = [F.mul(t2_tab[t], t) for t in range(q)]
    aV_t3 = [F.mul(alpha_V, t3_tab[t]) for t in range(q)]

    counts_by_wt: dict[int, dict[int, int]] = {}
    for wt in range(q):
        wt_root = F.pow2_inv(wt, d)
        cnt: dict[int, int] = {}
        for t in range(q):
            Z = aV_t3[t] ^ F.mul(wt_root, t2_tab[t])
            u_val = Lhat_table[Z]
            cnt[u_val] = cnt.get(u_val, 0) + 1
        counts_by_wt[wt] = cnt

    k1_D2 = F.mul(kappa1, D2_inv)
    k0_D2 = F.mul(kappa0, D2_inv)
    for u in range(q):
        base = u * q
        for v in range(q):
            w = F.mul(u, sig2) ^ v
            wt = w ^ k1_D2
            lam_w = eval_linearized(F, lam_coeffs, w) if perturb == "adjoint" else eval_adjoint(F, lam_coeffs, w)
            ut = u ^ lam_w
            if ut not in V_perp and perturb != "support":
                out[base + v] = 0
                continue
            k0 = F.mul(w, sigD) ^ k0_D2
            sign = 1 if F.tr[k0] == 0 else -1
            c_val = counts_by_wt[wt].get(ut, 0)
            out[base + v] = sign * q * (c_val - N)
    return out


# =========================================================================== #
#  Section A: Round 2 Part I (Lemma 1 W(8) + Prop 3 Case A)
# =========================================================================== #

def check_section_a_part1(metrics: dict) -> int:
    print("[A] Checking Round 2 Part I: Lemma 1 W(8) + Prop 3 (Case A)...")
    rng = random.Random(12501)
    checks = 0
    w8_max_generic = {}
    w8_max_degen = {}

    for f in range(3, 8):
        F = GF2f(f)
        q = F.q
        max_gen = 0
        max_deg = 0
        trials = 3 if f <= 6 else 1
        n_sh = 5 if f <= 6 else 3
        for _ in range(trials):
            sigma = rng.randrange(q)
            D = rng.randrange(1, q)
            h01 = rng.randrange(q)
            eta = rng.randrange(1, q)
            h00 = eta ^ F.mul(F.mul(sigma, sigma), h01)
            chi, _, _, _ = build_hypercube_chi(F, sigma, D, [eta], [h01])
            sig2 = F.mul(sigma, sigma)
            # Test generic shifts, degenerate shifts (delta_u in {0, eta}), and trivial shifts
            shifts = [(0, 0), (h00, h01)]
            for _ in range(n_sh):
                # Degenerate: delta_u = 0, s != 0
                s0 = rng.randrange(1, q)
                shifts.append((F.mul(sig2, s0), s0))
                # Degenerate: delta_u = eta, delta != h_bar
                d2 = rng.randrange(q)
                while d2 == h01:
                    d2 = rng.randrange(q)
                shifts.append((eta ^ F.mul(sig2, d2), d2))
                # Generic: delta_u not in {0, eta}
                du = rng.randrange(1, q)
                while du == eta:
                    du = rng.randrange(1, q)
                d2g = rng.randrange(q)
                shifts.append((du ^ F.mul(sig2, d2g), d2g))
            for d1, d2 in shifts:
                g = [0] * (q * q)
                for a in range(q):
                    a2 = a ^ d1
                    for b in range(q):
                        g[a * q + b] = chi[a * q + b] * chi[a2 * q + (b ^ d2)]
                W = F.fwht_2d(g)
                du = d1 ^ F.mul(sig2, d2)
                mx = max(abs(val) for val in W)
                if (d1, d2) in ((0, 0), (h00, h01)):
                    assert abs(W[0]) == q * q - 2 * q
                elif du in (0, eta):
                    assert mx <= 4 * q, f"W(8) degen violation f={f}: {mx} > {4*q}"
                    max_deg = max(max_deg, mx // q)
                else:
                    assert mx <= 8 * q, f"W(8) generic violation f={f}: {mx} > {8*q}"
                    max_gen = max(max_gen, mx // q)
                    # Cross-check pointwise with Theorem 14 (d=2)!
                    W_thm14 = theorem14_spectrum(F, sigma, D, [eta, du], [h01, d2])
                    assert W == W_thm14, f"Lemma 1 vs Thm 14 mismatch at f={f}"
                checks += 1
        w8_max_generic[f] = max_gen
        w8_max_degen[f] = max_deg

    # Prop 3 Case A on real F_2[T] fibres (including boundary cases d_b = m_A and squarefull F_a)
    R2 = FqPolyRing(1)
    case_a_records = []
    # Build several real fibres at m = 8, 9, 10
    p1_T = (0, 1)
    p1_T1 = (1, 1)
    p2 = (1, 1, 1)
    p3a = (1, 1, 0, 1)
    p3b = (1, 0, 1, 1)
    p4a = (1, 1, 0, 0, 1)
    p5a = (1, 0, 1, 0, 0, 1)
    p5b = (1, 0, 0, 1, 0, 1)
    case_a_specs = [
        # (m, Fa, Fb, h0)
        (8, R2.mul(p1_T, p1_T), p5a, p1_T),               # k=1, d=7, da=2, db=5 >= mA=4, squarefull Fa
        (8, p3a, p4a, (1,)),                              # k=1, d=7, da=3=mB-k, db=4=mA (exact boundary!)
        (9, R2.mul(p2, p1_T1), p5b, p1_T1),               # k=1, d=8, da=3, db=5=mA (exact boundary!), P|h0 in Fa
        (9, p2, R2.mul(p2, p4a) if False else R2.mul(p3a, p3b), (1,)),  # k=1, d=8, da=2, db=6, omega_b=2
        (10, R2.mul(p2, p2), p5a, (1,)),                  # k=1, d=9, da=4=mB-k, db=5=mA, H=p2^2 in Fa
    ]
    for m, Fa, Fb, h0 in case_a_specs:
        F1 = R2.mul(Fa, Fb)
        d = R2.deg(F1)
        k = m - d
        mA, mB = (m + 1) // 2, m // 2
        da, db = R2.deg(Fa), R2.deg(Fb)
        _, fac_Fb = R2.factor(Fb)
        wb = len(fac_Fb)
        assert 1 <= k <= d - R2.deg(h0) and db >= mA and da <= mB - k

        # Brute-force S(F1; m) and verify localization (M1)
        alpha0 = (0,) * (m // 2) + (1,) if m % 2 == 0 else ()
        beta0 = () if m % 2 == 0 else (0,) * ((m - 1) // 2) + (1,)
        As = [R2.add(alpha0, a) for a in R2.all_polys_lt(mA)]
        Bs = [R2.add(beta0, b) for b in R2.all_polys_lt(mB)]

        # Precompute f_a and f_b on the box
        _, fac_Fa = R2.factor(Fa)
        eval_fa = [LocalCharEvaluator(R2, P, e, F1, h0) for P, e in fac_Fa]
        eval_fb = [LocalCharEvaluator(R2, P, e, F1, h0) for P, e in fac_Fb]
        fa_map: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
        fb_map: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
        S_brute = 0
        for A in As:
            for B in Bs:
                F0 = R2.frob_combine(A, B)
                val_mu = R2.mu(R2.frob_combine(F0, F1)) * R2.mu(R2.frob_combine(R2.add(F0, h0), F1))
                va = 1
                for ev in eval_fa:
                    va *= ev(A, B)
                    if va == 0:
                        break
                vb = 1
                for ev in eval_fb:
                    vb *= ev(A, B)
                    if vb == 0:
                        break
                assert val_mu == va * vb, "Case A (M1) mismatch"
                fa_map[(A, B)] = va
                fb_map[(A, B)] = vb
                S_brute += val_mu

        # Step 2: Y = Fa * (V_{mA-da} x V_{mB-da}), Cauchy-Schwarz, C(delta)
        T1s = R2.all_polys_lt(mA - da)
        T2s = R2.all_polys_lt(mB - da)
        size_U = 1 << m
        size_Y = len(T1s) * len(T2s)
        assert size_Y == (1 << (m - 2 * da))

        h00, h01 = R2.frob_split(h0)
        Fa_inv_Fb = R2.inv_mod(Fa, Fb)
        tau1 = R2.mod(R2.mul(Fa_inv_Fb, h00), Fb)
        tau2 = R2.mod(R2.mul(Fa_inv_Fb, h01), Fb)

        sum_C = 0
        sum_abs_C = 0
        deg_Gammas = []
        for t1 in T1s:
            d1 = R2.mul(Fa, t1)
            for t2 in T2s:
                d2 = R2.mul(Fa, t2)
                c_val = 0
                for A in As:
                    A_sh = R2.add(A, d1)
                    for B in Bs:
                        c_val += fb_map[(A, B)] * fb_map[(A_sh, R2.add(B, d2))]
                sum_C += c_val
                sum_abs_C += abs(c_val)
                # Compute Gamma_t
                gam_deg = 0
                for P, _ in fac_Fb:
                    t1p, t2p = R2.mod(t1, P), R2.mod(t2, P)
                    tau1p, tau2p = R2.mod(tau1, P), R2.mod(tau2, P)
                    if (not t1p and not t2p) or (t1p == tau1p and t2p == tau2p):
                        gam_deg += R2.deg(P)
                deg_Gammas.append((t1, t2, gam_deg))
                step3_rhs = min(size_U, (8 ** wb) * (1 << (db + gam_deg)))
                assert abs(c_val) <= step3_rhs, f"Step 3 failed: {abs(c_val)} > {step3_rhs}"

        assert S_brute * S_brute <= (size_U // size_Y) * sum_C + 1e-9
        # Step 4 checks
        Delta = m - db
        Pi = math.prod(1.0 + 2.0 / (1 << R2.deg(P)) for P, _ in fac_Fb)
        assert Pi <= (2 ** wb) + 1e-12
        # Check N(Q) for all divisors Q | Fb
        primes_Fb = [P for P, _ in fac_Fb]
        for mask in range(1 << wb):
            Q = (1,)
            wQ = 0
            for j in range(wb):
                if (mask >> j) & 1:
                    Q = R2.mul(Q, primes_Fb[j])
                    wQ += 1
            dQ = R2.deg(Q)
            nQ = 0
            for t1, t2, _ in deg_Gammas:
                ok = True
                for j in range(wb):
                    if (mask >> j) & 1:
                        P = primes_Fb[j]
                        t1p, t2p = R2.mod(t1, P), R2.mod(t2, P)
                        tau1p, tau2p = R2.mod(tau1, P), R2.mod(tau2, P)
                        if not ((not t1p and not t2p) or (t1p == tau1p and t2p == tau2p)):
                            ok = False
                            break
                if ok:
                    nQ += 1
            rhs_nQ = (2 ** wQ) * (size_Y * (2.0 ** (-2 * dQ)) + 1.0)
            assert nQ <= rhs_nQ + 1e-9

        s_small = sum(1 << g for _, _, g in deg_Gammas if g <= Delta)
        c_large = sum(1 for _, _, g in deg_Gammas if g > Delta)
        assert s_small <= size_Y * Pi + (3 ** wb) * (1 << Delta) + 1e-9
        assert c_large <= size_Y * (2.0 ** (-Delta)) * Pi + (3 ** wb) + 1e-9
        prop3_rhs = 2 * (16 ** wb) * (1 << (2 * m - k - da)) + 2 * (24 ** wb) * (1 << (m + 2 * da))
        assert S_brute * S_brute <= prop3_rhs
        case_a_records.append(
            {
                "m": m,
                "da": da,
                "db": db,
                "wb": wb,
                "S": S_brute,
                "cs_lhs": S_brute * S_brute,
                "cs_rhs": (size_U // size_Y) * sum_C,
                "prop3_rhs": prop3_rhs,
            }
        )
        checks += 1

    metrics["section_a"] = {
        "w8_max_generic": w8_max_generic,
        "w8_max_degen": w8_max_degen,
        "case_a_records": case_a_records,
    }
    print(f"      PASS Section A: {checks} checks (W(8) + Prop 3 Case A), 0 mismatches.")
    return checks


# =========================================================================== #
#  Section B: Round 2 Part II (Lemmas 8-11, Thms 13-14, Cor 15 + Neg Controls)
# =========================================================================== #

def check_section_b_part2(metrics: dict) -> int:
    print("[B] Checking Round 2 Part II: Lemmas 8-11, Thms 13-14, Cor 15 + Neg Controls...")
    rng = random.Random(12502)
    checks = 0
    max_g_obs: dict[int, int] = {}

    for d in (1, 2, 3, 4):
        N = 1 << d
        max_g = 0
        f_list = [f for f in range(max(3, d + 1), 8)]
        for f in f_list:
            F = GF2f(f)
            q = F.q
            for _ in range(2):
                # Pick random d-dim subspace V of GF(2^f)
                basis_eta: list[int] = []
                span = {0}
                while len(basis_eta) < d:
                    cand = rng.randrange(1, q)
                    if cand not in span:
                        basis_eta.append(cand)
                        span = span | {x ^ cand for x in span}
                basis_s = [rng.randrange(q) for _ in range(d)]
                sigma = rng.randrange(q)
                D = rng.randrange(1, q)

                # Lemma 9: power sums p_j(x) = 0 for j <= N-2, l0 for j = N-1
                L_coeffs = subspace_poly_coeffs(F, basis_eta)
                l0 = L_coeffs[0]
                V_list = list(span)
                for x in (0, 1, rng.randrange(q)):
                    for j in range(N):
                        pj = 0
                        for et in V_list:
                            val = x ^ et
                            pj ^= 1 if j == 0 else F.pow(val, j)
                        expected_pj = l0 if j == N - 1 else 0
                        assert pj == expected_pj, f"Lemma 9 fail d={d} f={f} j={j}"

                # Lemma 10(a),(b): Moore interpolant & trace adjoints
                lam_coeffs = solve_moore_interpolant(F, basis_eta, basis_s)
                for k in range(d):
                    assert eval_linearized(F, lam_coeffs, basis_eta[k]) == basis_s[k]
                for _ in range(5):
                    x_t, Y_t = rng.randrange(q), rng.randrange(q)
                    assert F.tr[F.mul(Y_t, eval_linearized(F, lam_coeffs, x_t))] == F.tr[F.mul(eval_adjoint(F, lam_coeffs, Y_t), x_t)]
                    assert F.tr[F.mul(Y_t, eval_linearized(F, L_coeffs, x_t))] == F.tr[F.mul(eval_adjoint(F, L_coeffs, Y_t), x_t)]

                # Lemma 11: coset sum of sheared cube (identity (4))
                c_dm1 = lam_coeffs[d - 1]
                c_dm2 = lam_coeffs[d - 2] if d >= 2 else 0
                l_dm1 = L_coeffs[d - 1]
                kappa1 = F.mul(l0, F.mul(c_dm1, c_dm1))
                kappa0 = F.mul(l0, F.mul(c_dm1, F.mul(c_dm2, c_dm2)) ^ F.mul(l_dm1, F.pow(c_dm1, 3)))
                non_V = [x for x in range(q) if x not in span]
                for x in non_V[:4]:
                    Lx = eval_linearized(F, L_coeffs, x)
                    assert Lx != 0
                    for z in (0, 1, rng.randrange(q)):
                        lhs = 0
                        for et in V_list:
                            X = x ^ et
                            num = z ^ eval_linearized(F, lam_coeffs, X)
                            lhs ^= F.mul(F.pow(num, 3), F.inv(X))
                        rhs = F.mul(l0, F.mul(F.pow(z, 3), F.inv(Lx))) ^ F.mul(kappa1, z) ^ kappa0
                        assert lhs == rhs, f"Lemma 11 identity (4) fail d={d} f={f}"

                # Lemma 8 + Theorems 13-14 + Corollary 15 (exact sign-included spectrum!)
                chi, _, _, _ = build_hypercube_chi(F, sigma, D, basis_eta, basis_s)
                W_brute = F.fwht_2d(chi)
                W_thm14 = theorem14_spectrum(F, sigma, D, basis_eta, basis_s)
                assert W_brute == W_thm14, f"Thm 14 exact spectrum mismatch d={d} f={f}"

                # Corollary 15: integrality, <= 2N, exact Phi_d(K')
                for val in W_brute:
                    assert val % q == 0
                    gv = abs(val) // q
                    assert 0 <= gv <= 2 * N
                    if gv > max_g:
                        max_g = gv

                # Verify E[g_P^{(d)}] == Phi_d(K') as exact Fraction
                alpha_V = F.pow2_inv(F.mul(F.sqrt(l0), F.inv(D)), d)
                alpha_inv = F.inv(alpha_V)
                K_prime = []
                for Z in range(q):
                    val = 0
                    for j in range(d + 1):
                        val ^= F.mul(F.pow2_inv(L_coeffs[j], j), F.pow(Z, 1 << (d - j)))
                    if val == 0:
                        K_prime.append(F.mul(alpha_inv, Z))
                assert len(K_prime) == N
                phi_num = 0
                for b in range(q):
                    nb = [0] * q
                    for t in range(q):
                        nb[F.mul(F.mul(t, t), t ^ b)] += 1
                    for c in range(q):
                        phi_num += abs(sum(nb[c ^ kp] for kp in K_prime) - N)
                eg_brute = Fraction(sum(abs(v) // q for v in W_brute), q * q)
                phi_frac = Fraction(phi_num, N * q * q)
                assert eg_brute == phi_frac, f"Prop 5.6(i) mismatch: {eg_brute} vs {phi_frac}"

                # Negative controls at f = max(5, d + 2)
                if f == max(5, d + 2):
                    for mode in ("kappa1", "kappa0", "support"):
                        W_bad = theorem14_spectrum(F, sigma, D, basis_eta, basis_s, perturb=mode)
                        assert W_bad != W_brute, f"Negative control {mode} not detected at d={d}!"
                    if d >= 2:
                        W_bad_adj = theorem14_spectrum(F, sigma, D, basis_eta, basis_s, perturb="adjoint")
                        # Only assert detection if lam != lam* (generic)
                        if any(eval_linearized(F, lam_coeffs, x) != eval_adjoint(F, lam_coeffs, x) for x in range(q)):
                            assert W_bad_adj != W_brute, f"Negative control adjoint not detected at d={d}!"
                checks += 1
        max_g_obs[d] = max_g

    metrics["section_b"] = {"max_g_obs": max_g_obs}
    print(f"      PASS Section B: {checks} checks (Lemmas 8-11, Thms 13-14, Cor 15 + neg controls), 0 mismatches.")
    return checks


# =========================================================================== #
#  Section C: Remark 6 Cases B-D Full Chain over F_2[T] and F_4[T]
# =========================================================================== #

def verify_vdc_box_chain(
    ring: FqPolyRing,
    mode: str,
    m: int,
    Fa: tuple[int, ...],
    Fb: tuple[int, ...],
    h0: tuple[int, ...],
    a0: int = 0,
) -> dict:
    """
    Full step-by-step verification of the van der Corput Proposition 3 chain for:
      - mode == 'B': odd degree n=2m+1, unrestricted box U' = V_{m'_A} x V_{m'_B}
      - mode == 'even_res': even degree n=2m, restricted box x0^(a0) + T V_{mA-1} x V_{mB}
      - mode == 'odd_res': odd degree n=2m+1, restricted box (a0, 0) + T V_{mB} x V_{mA}
    Checks: localization (M1)/(M1'), Y-invariance, Cauchy-Schwarz, U_T^perp size,
    Step 3 |C(delta)| bound, Step 4 N(Q) & both sums, and final Prop 3 squared bound.
    """
    q = ring.q
    F1 = ring.mul(Fa, Fb)
    d = ring.deg(F1)
    da, db = ring.deg(Fa), ring.deg(Fb)
    _, fac_Fa = ring.factor(Fa)
    _, fac_Fb = ring.factor(Fb)
    wb = len(fac_Fb)
    assert all(e == 1 for _, e in fac_Fb)
    assert ring.deg(ring.gcd(Fa, Fb)) == 0
    assert ring.deg(ring.gcd(Fb, h0)) == 0

    mA = (m + 1) // 2
    mB = m // 2
    mpA = mB + 1
    mpB = mA

    if mode == "B":
        assert d == m and F1[-1] == 1 and ring.deg(h0) < m and db >= mpA
        alpha0, beta0 = (), ()
        dimA, dimB = mpA, mpB
        restricted = False
        size_U = q ** (m + 1)
        alpha, beta = mpA - da, mpB - da
        Delta = (m + 1) - db
        prop3_rhs = 2 * (16 ** wb) * (q ** (2 * m + 1 - da)) + 2 * (24 ** wb) * (q ** (m + 1 + 2 * da))
    elif mode == "even_res":
        k = m - d
        assert 1 <= k <= d - ring.deg(h0) and db >= mA
        assert ring.mod(Fb, ring.T) != ()  # T nmid Fb
        alpha0 = ((0,) * (m // 2) + (1,)) if (m % 2 == 0) else ()
        beta0 = () if (m % 2 == 0) else ((0,) * ((m - 1) // 2) + (1,))
        if a0 != 0:
            alpha0 = ring.add(alpha0, (a0,))
        dimA, dimB = mA - 1, mB
        restricted = True
        size_U = q ** (m - 1)
        alpha, beta = mA - 1 - da, mB - da
        Delta = (m - 1) - db
        prop3_rhs = 2 * (16 ** wb) * (q ** (2 * m - 1 - k - da)) + 2 * (24 ** wb) * (q ** (m - 1 + 2 * da))
    elif mode == "odd_res":
        assert d == m and F1[-1] == 1 and ring.deg(h0) < m and db >= mpA
        assert ring.mod(Fb, ring.T) != ()  # T nmid Fb
        alpha0 = (a0,) if a0 != 0 else ()
        beta0 = ()
        dimA, dimB = mB, mA
        restricted = True
        size_U = q ** m
        alpha, beta = mB - da, mA - da
        Delta = m - db
        prop3_rhs = 2 * (16 ** wb) * (q ** (2 * m - da)) + 2 * (24 ** wb) * (q ** (m + 2 * da))
    else:
        raise ValueError(mode)

    assert alpha >= 0 and beta >= 0 and abs(alpha - beta) <= 1
    assert Delta >= 0

    # Verify U^perp exact dimension and orthogonality modulo Fb
    # U_box elements: (T*a, b) if restricted else (a, b)
    U_A = [ring.mul(ring.T, a) if restricted else a for a in ring.all_polys_lt(dimA)]
    U_B = ring.all_polys_lt(dimB)
    assert len(U_A) * len(U_B) == size_U

    # Check annihilator orthogonality on basis of U and U^perp in R_{Fb}^2
    T_inv_Fb = ring.inv_mod(ring.T, Fb) if restricted else (1,)
    perp_dimA = db - dimA
    perp_dimB = db - dimB
    assert size_U * (q ** (perp_dimA + perp_dimB)) == (q ** (2 * db))
    for i in range(dimA):
        u1 = ring.mul(ring.T, (0,) * i + (1,)) if restricted else ((0,) * i + (1,))
        for j in range(perp_dimA):
            z1 = ring.mod(ring.mul(T_inv_Fb, (0,) * j + (1,)), Fb) if restricted else ((0,) * j + (1,))
            assert ring.pairing(u1, z1, Fb) == 0, f"Annihilator fail in mode {mode}"

    As = [ring.add(alpha0, u1) for u1 in U_A]
    Bs = [ring.add(beta0, u2) for u2 in U_B]

    # Precompute f_a, f_b and verify (M1)/(M1') localization identically on the box!
    eval_fa = [LocalCharEvaluator(ring, P, e, F1, h0) for P, e in fac_Fa]
    eval_fb = [LocalCharEvaluator(ring, P, e, F1, h0) for P, e in fac_Fb]
    fa_map: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
    fb_map: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
    S_val = 0
    for A in As:
        for B in Bs:
            F0 = ring.frob_combine(A, B)
            val_mu = ring.mu(ring.frob_combine(F0, F1)) * ring.mu(ring.frob_combine(ring.add(F0, h0), F1))
            va = 1
            for ev in eval_fa:
                va *= ev(A, B)
                if va == 0:
                    break
            vb = 1
            for ev in eval_fb:
                vb *= ev(A, B)
                if vb == 0:
                    break
            assert val_mu == va * vb, f"Localization mismatch in mode={mode} q={q} m={m}"
            fa_map[(A, B)] = va
            fb_map[(A, B)] = vb
            S_val += val_mu

    # Step 2: shifts Y = Fa * (T V_alpha x V_beta) or Fa * (V_alpha x V_beta)
    T1s = ring.all_polys_lt(alpha)
    T2s = ring.all_polys_lt(beta)
    size_Y = len(T1s) * len(T2s)
    assert size_Y == (q ** (alpha + beta))
    assert size_U // size_Y == (q ** (2 * da))

    # Check Y-invariance of x0 + U and f_a
    box_set = {(A, B) for A in As for B in Bs}
    for t1 in T1s[: min(4, len(T1s))]:
        d1 = ring.mul(Fa, ring.mul(ring.T, t1) if restricted else t1)
        for t2 in T2s[: min(4, len(T2s))]:
            d2 = ring.mul(Fa, t2)
            for A in As[: min(4, len(As))]:
                for B in Bs[: min(4, len(Bs))]:
                    sh = (ring.add(A, d1), ring.add(B, d2))
                    assert sh in box_set
                    assert fa_map[sh] == fa_map[(A, B)]

    # Step 3: C(delta) and Gamma_t
    h00, h01 = ring.frob_split(h0)
    Fa_inv = ring.inv_mod(Fa, Fb)
    FaT_inv = ring.inv_mod(ring.mul(Fa, ring.T), Fb) if restricted else Fa_inv
    tau1 = ring.mod(ring.mul(FaT_inv, h00), Fb)
    tau2 = ring.mod(ring.mul(Fa_inv, h01), Fb)

    sum_C = 0
    deg_Gammas = []
    for t1 in T1s:
        d1 = ring.mul(Fa, ring.mul(ring.T, t1) if restricted else t1)
        for t2 in T2s:
            d2 = ring.mul(Fa, t2)
            c_val = 0
            for A in As:
                A_s = ring.add(A, d1)
                for B in Bs:
                    c_val += fb_map[(A, B)] * fb_map[(A_s, ring.add(B, d2))]
            sum_C += c_val
            gam_deg = 0
            for P, _ in fac_Fb:
                t1p, t2p = ring.mod(t1, P), ring.mod(t2, P)
                tau1p, tau2p = ring.mod(tau1, P), ring.mod(tau2, P)
                if (not t1p and not t2p) or (t1p == tau1p and t2p == tau2p):
                    gam_deg += ring.deg(P)
            deg_Gammas.append((t1, t2, gam_deg))
            rhs_step3 = min(size_U, (8 ** wb) * (q ** (db + gam_deg)))
            assert abs(c_val) <= rhs_step3, f"Step 3 fail in mode={mode}: {abs(c_val)} > {rhs_step3}"

    cs_rhs = (size_U // size_Y) * sum_C
    assert S_val * S_val <= cs_rhs + 1e-9

    # Step 4: N(Q) and both sums
    Pi = math.prod(1.0 + 2.0 / (q ** ring.deg(P)) for P, _ in fac_Fb)
    assert Pi <= (2 ** wb) + 1e-12
    primes_Fb = [P for P, _ in fac_Fb]
    max_nQ_ratio = 0.0
    for mask in range(1 << wb):
        wQ = 0
        dQ = 0
        for j in range(wb):
            if (mask >> j) & 1:
                wQ += 1
                dQ += ring.deg(primes_Fb[j])
        nQ = 0
        for t1, t2, _ in deg_Gammas:
            ok = True
            for j in range(wb):
                if (mask >> j) & 1:
                    P = primes_Fb[j]
                    t1p, t2p = ring.mod(t1, P), ring.mod(t2, P)
                    tau1p, tau2p = ring.mod(tau1, P), ring.mod(tau2, P)
                    if not ((not t1p and not t2p) or (t1p == tau1p and t2p == tau2p)):
                        ok = False
                        break
            if ok:
                nQ += 1
        rhs_nQ = (2 ** wQ) * (size_Y * (q ** (-2 * dQ)) + 1.0)
        assert nQ <= rhs_nQ + 1e-9, f"Step 4 N(Q) fail mode={mode}: {nQ} > {rhs_nQ}"
        max_nQ_ratio = max(max_nQ_ratio, nQ / rhs_nQ)

    s_small = sum(q ** g for _, _, g in deg_Gammas if g <= Delta)
    c_large = sum(1 for _, _, g in deg_Gammas if g > Delta)
    assert s_small <= size_Y * Pi + (3 ** wb) * (q ** Delta) + 1e-9
    assert c_large <= size_Y * (q ** (-Delta)) * Pi + (3 ** wb) + 1e-9
    assert S_val * S_val <= prop3_rhs
    return {
        "q": q,
        "mode": mode,
        "m": m,
        "da": da,
        "db": db,
        "wb": wb,
        "a0": a0,
        "S": S_val,
        "cs_lhs": S_val * S_val,
        "cs_rhs": cs_rhs,
        "prop3_rhs": prop3_rhs,
        "max_nQ_ratio": max_nQ_ratio,
    }


def check_section_c_remark6(metrics: dict) -> int:
    print("[C] Checking Remark 6: Cases B, C, D full chain on F_2[T] & F_4[T]...")
    R2 = FqPolyRing(1)
    R4 = FqPolyRing(2)
    checks = 0
    records = []

    # 1. Exact algebraic branch decompositions for Cases C & D over F_2[T] and F_4[T]
    for ring, m_list in ((R2, (3, 4, 5)), (R4, (2,))):
        q = ring.q
        h1_list = [(1,), (1, 1)] if q == 2 else [(1,), (2, 1)]
        for h1 in h1_list:
            h_odd = ring.mul(ring.T, ring.mul(h1, h1))  # T * h1^2
            h_sharp = ring.mul(ring.T, h1)              # T * h1
            h1_0_sqrt = ring.field.sqrt(h1[0] if h1 else 0)
            for m in m_list:
                # Case C: n = 2m + 1
                lhs_C = 0
                br1_C = 0
                br2a_C = 0
                br2b_C = 0
                for F in ring.all_monic(2 * m + 1):
                    lhs_C += ring.mu(F) * ring.mu(ring.add(F, h_odd))
                # Branch 1: T nmid F0 => F^# in M_{2(m+1)} with A^#(0)=0, T nmid F1^#
                for F1_sh in ring.all_polys_lt(m + 1):
                    if not F1_sh or F1_sh[0] == 0:
                        continue
                    for F1_orig in ring.all_monic(m):
                        F0_sh = ring.mul(ring.T, F1_orig)
                        F_sh = ring.frob_combine(F0_sh, F1_sh)
                        br1_C += ring.mu(F_sh) * ring.mu(ring.add(F_sh, ring.mul(h_sharp, h_sharp)))
                # Branch 2a (T | G0): unrestricted M_{2m} sum over G0 with T | G0
                for G0 in ring.all_polys_lt(m):
                    if not G0 or G0[0] == 0:
                        for F1_orig in ring.all_monic(m):
                            F_st = ring.frob_combine(F1_orig, G0)
                            br2a_C += ring.mu(F_st) * ring.mu(ring.add(F_st, ring.mul(h1, h1)))
                    else:
                        # Branch 2b (T nmid G0): disjoint union over a0 in F_q \ {0, sqrt(h1(0))}
                        for a0 in range(q):
                            if a0 == 0 or a0 == h1_0_sqrt:
                                continue
                            for F1_orig in ring.all_monic(m):
                                A_st, _ = ring.frob_split(F1_orig)
                                a_cur = A_st[0] if A_st else 0
                                if a_cur != a0:
                                    continue
                                F_st = ring.frob_combine(F1_orig, G0)
                                br2b_C += ring.mu(F_st) * ring.mu(ring.add(F_st, ring.mul(h1, h1)))
                assert lhs_C == br1_C + br2a_C + br2b_C, f"Case C split mismatch q={q} m={m}"
                checks += 1

                # Case D: n = 2m
                lhs_D = 0
                br1_D = 0
                br2a_D = 0
                br2b_D = 0
                for F in ring.all_monic(2 * m):
                    lhs_D += ring.mu(F) * ring.mu(ring.add(F, h_odd))
                # Branch 1: T nmid F0 => F^# in M_{2m+1}, F1^# in M_m (T nmid F1^#), A^#(0) = 0
                for F1_sh in ring.all_monic(m):
                    if F1_sh[0] == 0:
                        continue
                    for F1_orig in ring.all_polys_lt(m):
                        F0_sh = ring.mul(ring.T, F1_orig)
                        F_sh = ring.frob_combine(F0_sh, F1_sh)
                        br1_D += ring.mu(F_sh) * ring.mu(ring.add(F_sh, ring.mul(h_sharp, h_sharp)))
                # Branch 2: F0 = T * G0, G0 in M_{m-1}
                for G0 in ring.all_monic(m - 1):
                    if not G0 or G0[0] == 0:
                        for F1_orig in ring.all_polys_lt(m):
                            F_st = ring.frob_combine(F1_orig, G0)
                            br2a_D += ring.mu(F_st) * ring.mu(ring.add(F_st, ring.mul(h1, h1)))
                    else:
                        for a0 in range(q):
                            if a0 == 0 or a0 == h1_0_sqrt:
                                continue
                            for F1_orig in ring.all_polys_lt(m):
                                A_st, _ = ring.frob_split(F1_orig)
                                a_cur = A_st[0] if A_st else 0
                                if a_cur != a0:
                                    continue
                                F_st = ring.frob_combine(F1_orig, G0)
                                br2b_D += ring.mu(F_st) * ring.mu(ring.add(F_st, ring.mul(h1, h1)))
                assert lhs_D == br1_D + br2a_D + br2b_D, f"Case D split mismatch q={q} m={m}"
                checks += 1

    # 2. Full van der Corput box chains for Case B, Case C (even_res), Case D (odd_res) over F_2[T]
    p1_T = (0, 1)
    p1_T1 = (1, 1)
    p2 = (1, 1, 1)
    p3a = (1, 1, 0, 1)
    p3b = (1, 0, 1, 1)
    p4a = (1, 1, 0, 0, 1)
    p5a = (1, 0, 1, 0, 0, 1)
    p5b = (1, 0, 0, 1, 0, 1)

    f2_specs = [
        # Case B (unrestricted odd box, m = 7, 8)
        ("B", 7, R2.mul(p1_T, p1_T), p5a, p1_T, 0),            # da=2, db=5 >= m'A=4, H=T^2
        ("B", 7, p3a, p4a, (1,), 0),                           # da=3, db=4 = m'A (exact boundary!)
        ("B", 8, p2, R2.mul(p3a, p3b), (1,), 0),               # da=2, db=6 >= m'A=5, omega_b=2
        ("B", 8, R2.mul(p1_T1, p2), p5b, p1_T1, 0),            # da=3=m'B-1, db=5=m'A (exact boundary!)
        # Case C (even restricted box A(0) = a0, T nmid Fb, including alpha = 0 edge case!)
        ("even_res", 8, p3a, p4a, (0, 1), 0),                  # k=1, da=3, db=4=mA => alpha=0, beta=1!
        ("even_res", 8, R2.mul(p1_T, p1_T), p5a, (1,), 1),     # T^2 in Fa, T nmid Fb, a0=1!
        ("even_res", 9, p2, R2.mul(p3a, p3b), (1,), 0),        # k=1, da=2, db=6, omega_b=2, a0=0
        ("even_res", 9, p3a, p5b, (1, 1), 1),                  # k=1, da=3, db=5=mA, a0=1
        # Case D (odd restricted box A(0) = a0, T nmid Fb, including alpha'=0 edge case!)
        ("odd_res", 7, p3a, p4a, (0, 1), 0),                   # da=3, db=4=m'A => alpha'=0, beta'=1!
        ("odd_res", 7, R2.mul(p1_T, p1_T), p5a, (0, 1), 1),    # T^2 in Fa, T nmid Fb, a0=1
        ("odd_res", 8, p2, R2.mul(p3a, p3b), (0, 1), 0),       # da=2, db=6, omega_b=2, a0=0
        ("odd_res", 8, R2.mul(p1_T1, p2), p5b, (1,), 1),       # da=3, db=5=m'A, a0=1
    ]
    for mode, m, Fa, Fb, h0, a0 in f2_specs:
        rec = verify_vdc_box_chain(R2, mode, m, Fa, Fb, h0, a0)
        records.append(rec)
        checks += 1

    # 3. Full van der Corput box chains over F_4[T] (q = 4) for Cases B, C, D!
    # Find irreducibles over F_4[T] of degrees 1, 2, 3
    ir4_1 = [p for p in R4.all_monic(1) if R4.is_irreducible(p) and p != R4.T]
    ir4_2 = [p for p in R4.all_monic(2) if R4.is_irreducible(p)]
    ir4_3 = [p for p in R4.all_monic(3) if R4.is_irreducible(p)]
    q1a, q1b = ir4_1[0], ir4_1[1]
    q2a, q2b = ir4_2[0], ir4_2[1]
    q3a = ir4_3[0]
    f4_specs = [
        ("B", 4, q1a, q3a, (1,), 0),                           # q=4, m=4, da=1, db=3=m'A
        ("B", 4, (1,), R4.mul(q2a, q2b), (1,), 0),             # q=4, m=4, da=0, db=4, omega_b=2
        ("even_res", 4, q1a, q2a, (0, 1), 0),                  # q=4, m=4, k=1, da=1, db=2=mA => alpha=0, beta=1!
        ("even_res", 5, R4.T, q3a, (1,), 2),                   # q=4, m=5, k=1, T in Fa, T nmid Fb, a0=omega!
        ("odd_res", 4, q1a, q3a, (0, 1), 0),                   # q=4, m=4, da=1, db=3=m'A, a0=0
        ("odd_res", 4, q1b, q3a, (1,), 3),                     # q=4, m=4, da=1, db=3=m'A, a0=omega+1
    ]
    for mode, m, Fa, Fb, h0, a0 in f4_specs:
        rec = verify_vdc_box_chain(R4, mode, m, Fa, Fb, h0, a0)
        records.append(rec)
        checks += 1

    metrics["section_c"] = {"vdc_records": records}
    print(f"      PASS Section C: {checks} checks (Remark 6 Cases B-D over F_2[T] & F_4[T]), 0 mismatches.")
    return checks


# =========================================================================== #
#  Section D: Remark 21 Hypercube Shifted Spectra (d=1,2,3) & Real Fibres
# =========================================================================== #

def check_section_d_remark21(metrics: dict) -> int:
    print("[D] Checking Remark 21: Shifted Hypercube Spectra (d=1,2,3), Pi_d <= 2^{w_b}, & Prop 3_d...")
    rng = random.Random(12504)
    checks = 0

    # 1. Verify Lemma W_d for d = 1, 2, 3 across q_P = 2^f
    shifted_stats = []
    for d in (1, 2, 3):
        N = 1 << d
        max_gen = 0
        max_deg = 0
        max_roots_beta = 0
        for f in range(d + 1, 8):
            F = GF2f(f)
            q = F.q
            # Also explicitly check the boundary q_P = 2^d -> chi === 0
            sigma = rng.randrange(q)
            sig2 = F.mul(sigma, sigma)
            D = rng.randrange(1, q)
            D_inv = F.inv(D)
            D2_inv = F.mul(D_inv, D_inv)
            basis_eta: list[int] = []
            span = {0}
            while len(basis_eta) < d:
                cand = rng.randrange(1, q)
                if cand not in span:
                    basis_eta.append(cand)
                    span = span | {x ^ cand for x in span}
            basis_s = [rng.randrange(q) for _ in range(d)]
            chi, V_list, s_list, r_list = build_hypercube_chi(F, sigma, D, basis_eta, basis_s)
            W_P = {(r_list[i], s_list[i]) for i in range(N)}
            assert len(W_P) == N

            # Verify exact W_P-invariance of chi_P^V
            for r0, s0 in W_P:
                for _ in range(8):
                    a = rng.randrange(q)
                    b = rng.randrange(q)
                    assert chi[a * q + b] == chi[(a ^ r0) * q + (b ^ s0)]

            L_coeffs = subspace_poly_coeffs(F, basis_eta)
            l0 = L_coeffs[0]

            # (c) Trivial shifts in W_P
            for r0, s0 in list(W_P)[:2]:
                g = [chi[a * q + b] * chi[(a ^ r0) * q + (b ^ s0)] for a in range(q) for b in range(q)]
                W = F.fwht_2d(g)
                assert abs(W[0]) == q * (q - N)
                checks += 1

            # (b) Degenerate shifts: delta_u in V, delta not in W_P
            for _ in range(4):
                idx_eta = rng.randrange(N)
                eta_p = V_list[idx_eta]
                s0 = rng.randrange(1, q)
                d2 = s_list[idx_eta] ^ s0
                d1 = r_list[idx_eta] ^ F.mul(sig2, s0)
                assert (d1, d2) not in W_P
                assert (d1 ^ F.mul(sig2, d2)) == eta_p

                g = [0] * (q * q)
                for a in range(q):
                    a2 = a ^ d1
                    for b in range(q):
                        g[a * q + b] = chi[a * q + b] * chi[a2 * q + (b ^ d2)]
                W = F.fwht_2d(g)
                mx = max(abs(v) for v in W)
                assert mx <= 2 * N * q, f"Lemma W_d case (b) fail d={d} f={f}: {mx} > {2*N*q}"
                max_deg = max(max_deg, mx // q)

                # Verify exact quadratic beta(x) formula and root count <= 2N for ALL w in E!
                c1 = F.mul(F.sqrt(F.mul(s0, l0)), D_inv)
                c2 = F.mul(F.mul(F.mul(s0, s0), l0), D2_inv)
                beta_hist: dict[int, int] = {}
                for x in range(q):
                    if x in span:
                        continue
                    Lx = eval_linearized(F, L_coeffs, x)
                    Lx_inv = F.inv(Lx)
                    Lx_inv_half = F.sqrt(Lx_inv)
                    bx = F.mul(c1, Lx_inv_half) ^ F.mul(c2, Lx_inv)
                    beta_hist[bx] = beta_hist.get(bx, 0) + 1
                mx_roots = max(beta_hist.values()) if beta_hist else 0
                assert mx_roots <= 2 * N, f"beta(x) root count > 2N: {mx_roots}"
                max_roots_beta = max(max_roots_beta, mx_roots)
                # Verify |W[u, v]| <= q * beta_hist.get(w, 0) pointwise!
                for u in range(q):
                    for v in range(q):
                        w = F.mul(u, sig2) ^ v
                        assert abs(W[u * q + v]) <= q * beta_hist.get(w, 0)
                checks += 1

            # (a) Generic shifts: delta_u not in V
            non_V = [x for x in range(q) if x not in span]
            for _ in range(4):
                du = rng.choice(non_V)
                d2 = rng.randrange(q)
                d1 = du ^ F.mul(sig2, d2)
                g = [0] * (q * q)
                for a in range(q):
                    a2 = a ^ d1
                    for b in range(q):
                        g[a * q + b] = chi[a * q + b] * chi[a2 * q + (b ^ d2)]
                W = F.fwht_2d(g)
                W_t14 = theorem14_spectrum(F, sigma, D, basis_eta + [du], basis_s + [d2])
                assert W == W_t14, f"Lemma W_d case (a) vs Thm 14 mismatch d={d} f={f}"
                mx = max(abs(v) for v in W)
                assert mx <= 4 * N * q, f"Lemma W_d case (a) bound fail d={d} f={f}: {mx} > {4*N*q}"
                max_gen = max(max_gen, mx // q)
                checks += 1

        shifted_stats.append(
            {
                "d": d,
                "bound_a": 4 * N,
                "obs_a": max_gen,
                "bound_b": 2 * N,
                "obs_b": max_deg,
                "max_beta_roots": max_roots_beta,
                "C_d": (2 ** (d + 2)) * (1 + N),
                "gamma_d": (2 ** (d + 2)) + 4,
            }
        )

    # 2. Verify algebraic inequality gamma_d = ceil(2*(sqrt(C_d) + 1)) == 2^{d+2} + 4 for d = 1..12
    for d in range(1, 13):
        Cd = (2 ** (d + 2)) * (1 + (1 << d))
        gd = math.ceil(2.0 * (math.sqrt(Cd) + 1.0))
        assert gd == (2 ** (d + 2)) + 4, f"gamma_d closed form fail at d={d}"
        checks += 1

    # 3. Real F_2[T] hypercube fibres (d = 2, V = span{1, T}, shifts {0, 1, T^2, T^2+1})
    # Check BOTH even degree (m = 8, 9) and odd degree (m = 7, 8), full Prop 3_d chain!
    R2 = FqPolyRing(1)
    V_poly = [(), (1,), (0, 1), (1, 1)]  # {0, 1, T, T+1}, H_V = 1, B_V = T(T+1)
    V_sq = [R2.mul(v, v) for v in V_poly]
    p1_T = (0, 1)
    p1_T1 = (1, 1)
    p2 = (1, 1, 1)
    p3a = (1, 1, 0, 1)
    p3b = (1, 0, 1, 1)
    p4a = (1, 1, 0, 0, 1)
    p5a = (1, 0, 1, 0, 0, 1)

    hyper_fibres = [
        # (branch, m, Fa, Fb)
        ("even", 8, R2.mul(p1_T, p1_T), p5a),                 # k=1, da=2, db=5 >= mA=4, T^2 in Fa
        ("even", 8, p3a, p4a),                                # k=1, da=3=mB-k, db=4=mA (exact boundary!)
        ("even", 9, p2, R2.mul(p3a, p3b)),                    # k=1, da=2, db=6, omega_b=2
        ("odd", 7, p3a, p4a),                                 # odd n=15, da=3, db=4=m'A
        ("odd", 8, p2, R2.mul(p3a, p3b)),                     # odd n=17, da=2, db=6, omega_b=2
    ]
    hyper_records = []
    d_dim = 2
    N_V = 4
    A_2 = 1 << (d_dim + 3)          # 32
    C_2 = (1 << (d_dim + 2)) * 5    # 80

    for branch, m, Fa, Fb in hyper_fibres:
        F1 = R2.mul(Fa, Fb)
        dF = R2.deg(F1)
        da, db = R2.deg(Fa), R2.deg(Fb)
        _, fac_Fa = R2.factor(Fa)
        _, fac_Fb = R2.factor(Fb)
        wb = len(fac_Fb)
        # Check every P | Fb is good for V = {0, 1, T, T+1} => P nmid T(T+1) => deg P >= 2 => q_P >= 4 = 2^d!
        for P, e in fac_Fb:
            assert e == 1 and P != p1_T and P != p1_T1
            assert (1 << R2.deg(P)) >= N_V, "Good prime must satisfy q_P >= 2^d!"
        Pi_2 = math.prod(1.0 + N_V / (1 << R2.deg(P)) for P, _ in fac_Fb)
        assert Pi_2 <= (2 ** wb) + 1e-12

        mA, mB = (m + 1) // 2, m // 2
        if branch == "even":
            k = m - dF
            dimA, dimB = mA, mB
            alpha0 = ((0,) * (m // 2) + (1,)) if (m % 2 == 0) else ()
            beta0 = () if (m % 2 == 0) else ((0,) * ((m - 1) // 2) + (1,))
            size_U = 1 << m
            Delta = m - db
            prop3d_rhs = 2 * (A_2 ** wb) * (1 << (2 * m - k - da)) + 2 * (C_2 ** wb) * (1 << (m + 2 * da))
        else:
            dimA, dimB = mB + 1, mA
            alpha0, beta0 = (), ()
            size_U = 1 << (m + 1)
            Delta = (m + 1) - db
            prop3d_rhs = 2 * (A_2 ** wb) * (1 << (2 * m + 1 - da)) + 2 * (C_2 ** wb) * (1 << (m + 1 + 2 * da))

        As = [R2.add(alpha0, a) for a in R2.all_polys_lt(dimA)]
        Bs = [R2.add(beta0, b) for b in R2.all_polys_lt(dimB)]

        # Local hypercube character chi_{P^e}^V = chi^{(1)}(a,b) * chi^{(1)}(a+0, b+1) since T = 0^2 + T * 1^2
        # (V' = {0, T}, delta_1 = 1)
        eval_fa = [LocalCharEvaluator(R2, P, e, F1, (1,)) for P, e in fac_Fa]
        eval_fb = [LocalCharEvaluator(R2, P, e, F1, (1,)) for P, e in fac_Fb]
        fa_map: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
        fb_map: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
        S_val = 0
        for A in As:
            for B in Bs:
                F0 = R2.frob_combine(A, B)
                F = R2.frob_combine(F0, F1)
                val_mu = 1
                for vsq in V_sq:
                    val_mu *= R2.mu(R2.add(F, vsq))
                    if val_mu == 0:
                        break
                B1 = R2.add(B, (1,))
                va = 1
                for ev in eval_fa:
                    va *= ev(A, B) * ev(A, B1)
                    if va == 0:
                        break
                vb = 1
                for ev in eval_fb:
                    vb *= ev(A, B) * ev(A, B1)
                    if vb == 0:
                        break
                assert val_mu == va * vb, f"Hypercube (M5) mismatch branch={branch} m={m}"
                fa_map[(A, B)] = va
                fb_map[(A, B)] = vb
                S_val += val_mu

        # Step 2: Y = Fa * (V_{dimA-da} x V_{dimB-da})
        T1s = R2.all_polys_lt(dimA - da)
        T2s = R2.all_polys_lt(dimB - da)
        size_Y = len(T1s) * len(T2s)
        assert size_U // size_Y == (1 << (2 * da))

        # W_P for V = {0, 1, T, T+1} consists of (r, s) in {(0,0), (1,0), (0,1), (1,1)} mod P!
        W_poly = [((), ()), ((1,), ()), ((), (1,)), ((1,), (1,))]
        sum_C = 0
        deg_Gammas = []
        for t1 in T1s:
            d1 = R2.mul(Fa, t1)
            for t2 in T2s:
                d2 = R2.mul(Fa, t2)
                c_val = 0
                for A in As:
                    A_s = R2.add(A, d1)
                    for B in Bs:
                        c_val += fb_map[(A, B)] * fb_map[(A_s, R2.add(B, d2))]
                sum_C += c_val
                gam_deg = 0
                for P, _ in fac_Fb:
                    dp1, dp2 = R2.mod(d1, P), R2.mod(d2, P)
                    if (dp1, dp2) in W_poly:
                        gam_deg += R2.deg(P)
                deg_Gammas.append((d1, d2, gam_deg))
                step3_rhs = min(size_U, (16 ** wb) * (1 << (db + gam_deg)))
                assert abs(c_val) <= step3_rhs, f"Hypercube Step 3 fail: {abs(c_val)} > {step3_rhs}"

        cs_rhs = (size_U // size_Y) * sum_C
        assert S_val * S_val <= cs_rhs + 1e-9

        # Step 4 with 4^{omega(Q)} and (1 + 4)^{omega_b} = 5^{omega_b}
        primes_Fb = [P for P, _ in fac_Fb]
        for mask in range(1 << wb):
            wQ = 0
            dQ = 0
            for j in range(wb):
                if (mask >> j) & 1:
                    wQ += 1
                    dQ += R2.deg(primes_Fb[j])
            nQ = 0
            for d1, d2, _ in deg_Gammas:
                if all(
                    (R2.mod(d1, primes_Fb[j]), R2.mod(d2, primes_Fb[j])) in W_poly
                    for j in range(wb)
                    if (mask >> j) & 1
                ):
                    nQ += 1
            assert nQ <= (4 ** wQ) * (size_Y * (2.0 ** (-2 * dQ)) + 1.0) + 1e-9

        s_small = sum(1 << g for _, _, g in deg_Gammas if g <= Delta)
        c_large = sum(1 for _, _, g in deg_Gammas if g > Delta)
        assert s_small <= size_Y * Pi_2 + (5 ** wb) * (1 << Delta) + 1e-9
        assert c_large <= size_Y * (2.0 ** (-Delta)) * Pi_2 + (5 ** wb) + 1e-9
        assert S_val * S_val <= prop3d_rhs
        hyper_records.append(
            {
                "branch": branch,
                "m": m,
                "da": da,
                "db": db,
                "wb": wb,
                "Pi_2": Pi_2,
                "S": S_val,
                "cs_lhs": S_val * S_val,
                "cs_rhs": cs_rhs,
                "prop3d_rhs": prop3d_rhs,
            }
        )
        checks += 1

    metrics["section_d"] = {
        "shifted_stats": shifted_stats,
        "hyper_records": hyper_records,
    }
    print(f"      PASS Section D: {checks} checks (Remark 21 d=1,2,3 + real d=2 fibres), 0 mismatches.")
    return checks


def main() -> int:
    t0 = time.perf_counter()
    dump_path = None
    if len(sys.argv) == 3 and sys.argv[1] == "--dump-json":
        dump_path = sys.argv[2]

    print("=" * 78)
    print("EXPONENT-1 (CASES B-D) & ELEMENTARY HYPERCUBE W_d VERIFICATION PROBE")
    print("=" * 78)
    metrics: dict = {}
    n_a = check_section_a_part1(metrics)
    n_b = check_section_b_part2(metrics)
    n_c = check_section_c_remark6(metrics)
    n_d = check_section_d_remark21(metrics)
    dt = time.perf_counter() - t0
    metrics["total_checks"] = n_a + n_b + n_c + n_d
    metrics["elapsed_sec"] = round(dt, 3)

    if dump_path is not None:
        with open(dump_path, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(metrics, fh, indent=2)

    print("-" * 78)
    print(f"ALL SECTIONS PASSED ({n_a + n_b + n_c + n_d} checks, 0 mismatches) in {dt:.2f}s | EXIT=0")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
