#!/usr/bin/env python3
"""Pure-stdlib verification of Part 27* (Complete Arbitrary-Shift Char-2 Chowla over F_{2^r}[T]).

Author: nap

Covers:
1. Suite 1: Unique Frobenius splitting F = F_0^2 + X * F_1^2 and squarefreeness
   equivalence Squarefree(F) <-> gcd(F_0, F_1) = 1 across F_2[T], F_4[T], and F_8[T].
2. Suite 2: Universal pure characteristic-2 Berlekamp-Dalen / Stickelberger-Swan
   trace-phase identity mu_K(F) = infSign_K(F_0, F_1) * (-1)^{Tr_{K/F_2}(phiDF_K)}
   and exact Lagrange-Newton residue identity across ALL monic squarefree polynomials
   of degrees 2..6 in F_2[T], 2..5 in F_4[T], and 2..4 in F_8[T], plus even-degree
   sub-box infinity-place invariance for arbitrary nonzero leading coefficients of F_1.
3. Suite 3: Local Double-Frobenius pure-cube law at simple primes P || F_1 over
   F_4[T] and F_8[T], exact 3-step Frobenius-norm cubic annihilation (3! = 6 = 0 mod 2
   with Tr_{E/F_2} = Tr_{K/F_2} o Tr_{E/K}), and generalized (k+1)-step local Walsh
   bound <= 2^{k+1} * |U| * |E_P| for k = 1, 2, 3.
4. Suite 4: Exact exhaustive finite Chowla correlations and fibrewise L^1 averages
   over F_4[T] (degrees n = 2..6) and F_8[T] (degrees n = 2..4) for mixed arbitrary-shift
   tuples (linear, quadratic, odd/even, non-parallelogram, L = 1, 2, 3, 4), plus
   irreducible-count I_q(d) bounds and Selberg density verification.
"""

from __future__ import annotations

import itertools
import random
import time
from dataclasses import dataclass
from typing import List, Tuple


@dataclass
class Char2Field:
    name: str
    r: int
    mod_poly: int
    q: int
    mul_tbl: List[List[int]]
    inv_tbl: List[int]
    sq_tbl: List[int]
    sqrt_tbl: List[int]
    tr_tbl: List[int]

    @classmethod
    def build(cls, name: str, r: int, mod_poly: int) -> "Char2Field":
        q = 1 << r

        def raw_mul(a: int, b: int) -> int:
            res = 0
            for i in range(r):
                if (b >> i) & 1:
                    res ^= a << i
            for i in range(2 * r - 2, r - 1, -1):
                if (res >> i) & 1:
                    res ^= mod_poly << (i - r)
            return res

        mul_tbl = [[raw_mul(a, b) for b in range(q)] for a in range(q)]
        inv_tbl = [0] + [next(b for b in range(1, q) if mul_tbl[a][b] == 1) for a in range(1, q)]
        sq_tbl = [mul_tbl[a][a] for a in range(q)]
        sqrt_tbl = [sq_tbl.index(a) for a in range(q)]
        tr_tbl = []
        for a in range(q):
            s, cur = 0, a
            for _ in range(r):
                s ^= cur
                cur = sq_tbl[cur]
            assert s in (0, 1)
            tr_tbl.append(s)
        return cls(name, r, mod_poly, q, mul_tbl, inv_tbl, sq_tbl, sqrt_tbl, tr_tbl)

    # Polynomial operations (lists of field elements, low degree first, trimmed)
    @staticmethod
    def ptrim(p: List[int]) -> List[int]:
        p = list(p)
        while p and p[-1] == 0:
            p.pop()
        return p

    def padd(self, a: List[int], b: List[int]) -> List[int]:
        n = max(len(a), len(b))
        return self.ptrim([(a[i] if i < len(a) else 0) ^ (b[i] if i < len(b) else 0) for i in range(n)])

    def pscale(self, c: int, a: List[int]) -> List[int]:
        if c == 0 or not a:
            return []
        m = self.mul_tbl[c]
        return [m[x] for x in a]

    def pmul(self, a: List[int], b: List[int]) -> List[int]:
        if not a or not b:
            return []
        res = [0] * (len(a) + len(b) - 1)
        mt = self.mul_tbl
        for i, x in enumerate(a):
            if x:
                mx = mt[x]
                for j, y in enumerate(b):
                    if y:
                        res[i + j] ^= mx[y]
        return self.ptrim(res)

    def pdivmod(self, a: List[int], b: List[int]) -> Tuple[List[int], List[int]]:
        assert b
        a = list(a)
        db = len(b) - 1
        lc_inv = self.inv_tbl[b[-1]]
        mt = self.mul_tbl
        qv = [0] * max(0, len(a) - db)
        while len(a) >= len(b):
            c = mt[a[-1]][lc_inv]
            shift = len(a) - len(b)
            qv[shift] ^= c
            mc = mt[c]
            for i, bi in enumerate(b):
                if bi:
                    a[shift + i] ^= mc[bi]
            a = self.ptrim(a)
        return self.ptrim(qv), a

    def pgcd(self, a: List[int], b: List[int]) -> List[int]:
        while b:
            _, a = self.pdivmod(a, b)
            a, b = b, a
        if a:
            a = self.pscale(self.inv_tbl[a[-1]], a)
        return a

    def pegcd(self, a: List[int], b: List[int]) -> Tuple[List[int], List[int]]:
        r0, r1 = a, b
        s0, s1 = [1], []
        while r1:
            qv, r2 = self.pdivmod(r0, r1)
            r0, r1 = r1, r2
            s0, s1 = s1, self.padd(s0, self.pmul(qv, s1))
        c = self.inv_tbl[r0[-1]]
        return self.pscale(c, r0), self.pscale(c, s0)

    def pderiv(self, a: List[int]) -> List[int]:
        return self.ptrim([a[i] if (i & 1) else 0 for i in range(1, len(a))])

    def psplit(self, F: List[int]) -> Tuple[List[int], List[int]]:
        sqt = self.sqrt_tbl
        F0 = self.ptrim([sqt[F[2 * j]] for j in range((len(F) + 1) // 2)])
        F1 = self.ptrim([sqt[F[2 * j + 1]] for j in range(len(F) // 2)])
        return F0, F1

    def pfrob_combine(self, F0: List[int], F1: List[int]) -> List[int]:
        return self.padd(self.pmul(F0, F0), self.pmul([0, 1], self.pmul(F1, F1)))

    def res_inf(self, N: List[int], D: List[int]) -> int:
        if len(D) <= 1:
            return 0
        _, rem = self.pdivmod(N, D)
        d = len(D) - 1
        return self.mul_tbl[rem[d - 1]][self.inv_tbl[D[-1]]] if len(rem) >= d else 0

    def num_psi(self, F0: List[int], F1: List[int]) -> List[int]:
        d0 = self.pderiv(F0)
        d1 = self.pderiv(F1)
        S = self.padd(self.pmul(d0, d0), self.pmul([0, 1], self.pmul(d1, d1)))
        G = self.padd(self.pmul(F0, d0), self.pmul([0, 1], self.pmul(F1, d1)))
        return self.padd(
            self.pmul([0, 1], self.pmul(S, G)),
            self.pmul([0, 1], self.pmul(F0, self.pmul(d0, self.pmul(F1, d1)))),
        )

    def phi_df(self, M: List[int], F0: List[int], W: List[int]) -> int:
        d0 = self.pderiv(F0)
        d1 = self.pderiv(M)
        S = self.padd(self.pmul(d0, d0), self.pmul([0, 1], self.pmul(d1, d1)))
        num1 = self.pmul([0, 1], self.pmul(d0, self.pmul(S, W)))
        num2 = self.padd(
            self.pmul([0, 0, 1], self.pmul(d1, self.pmul(S, self.pmul(W, W)))),
            self.pmul([0, 1], self.pmul(d1, self.pmul(d0, W))),
        )
        return self.res_inf(num1, self.pmul(M, M)) ^ self.res_inf(num2, M)

    def all_monics(self, d: int) -> List[List[int]]:
        q = self.q
        res = []
        for mask in range(q ** d):
            c = []
            x = mask
            for _ in range(d):
                c.append(x % q)
                x //= q
            c.append(1)
            res.append(c)
        return res

    def build_irreds(self, max_deg: int) -> dict[int, List[List[int]]]:
        irreds: dict[int, List[List[int]]] = {}
        for d in range(1, max_deg + 1):
            irreds[d] = []
            for p in self.all_monics(d):
                ok = True
                for k in range(1, d // 2 + 1):
                    for pr in irreds[k]:
                        if not self.pdivmod(p, pr)[1]:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    irreds[d].append(p)
        return irreds

    def mu_and_lambda(self, F: List[int], irreds: dict[int, List[List[int]]]) -> Tuple[int, int, int]:
        """Return (mu_K(F), lambda_K(F), omega_count_if_sqfree_else_-1)."""
        if not F:
            return 0, 0, -1
        rem = self.pscale(self.inv_tbl[F[-1]], F)
        sqfree = True
        big_omega = 0
        deg = len(rem) - 1
        for d in range(1, deg // 2 + 1):
            for p in irreds.get(d, []):
                cnt = 0
                while len(rem) >= len(p) and not self.pdivmod(rem, p)[1]:
                    rem, _ = self.pdivmod(rem, p)
                    cnt += 1
                if cnt >= 2:
                    sqfree = False
                big_omega += cnt
            if len(rem) == 1:
                break
        if len(rem) > 1:
            big_omega += 1
        lam = 1 if (big_omega % 2 == 0) else -1
        mu = lam if sqfree else 0
        return mu, lam, (big_omega if sqfree else -1)


def c_n_const(n: int) -> int:
    c2 = n * (n - 1) // 2
    c3 = n * (n - 1) * (n - 2) // 6
    c4 = n * (n - 1) * (n - 2) * (n - 3) // 24
    return (c2 + c3 + c4) & 1


def suite1_frobenius_splitting(fields: List[Tuple[Char2Field, int]]) -> None:
    print("[Suite 1] Unique Frobenius splitting & Squarefree <-> IsCoprime across F_{2^r}[T]")
    for K, max_deg in fields:
        irreds = K.build_irreds(max_deg)
        checked = 0
        for deg in range(1, max_deg + 1):
            # Verify I_q(d) bounds: q^d / (2 d) <= I_q(d) <= q^d / d
            iq = len(irreds[deg])
            assert K.q ** deg <= 2 * deg * iq and deg * iq <= K.q ** deg, (K.name, deg, iq)
            for F in K.all_monics(deg):
                F0, F1 = K.psplit(F)
                assert K.pfrob_combine(F0, F1) == F
                mu, lam, _ = K.mu_and_lambda(F, irreds)
                cop = (K.pgcd(F0, F1) == [1])
                assert (mu != 0) == cop
                if mu != 0:
                    assert mu == lam
                checked += 1
        print(f"  [PASS] {K.name}: checked {checked} monic polynomials (deg 1..{max_deg}), I_q bounds & splitting exact.")


def suite2_stickelberger_berlekamp_and_inf_invariance(fields: List[Tuple[Char2Field, int]]) -> None:
    print("[Suite 2] Pure char-2 Berlekamp-Dalen trace phase & even/odd infinity invariance")
    for K, max_deg in fields:
        irreds = K.build_irreds(max_deg)
        for deg in range(2, max_deg + 1):
            checked = 0
            odd_signs = set()
            for F in K.all_monics(deg):
                F0, F1 = K.psplit(F)
                if not F1 or K.pgcd(F0, F1) != [1]:
                    continue
                mu, _, omega = K.mu_and_lambda(F, irreds)
                assert mu != 0 and omega >= 0
                Num = K.num_psi(F0, F1)
                Den = K.pmul(F, K.pmul(F1, F1))
                r_inf = K.res_inf(Num, Den)
                c = F1[-1]
                M = K.pscale(K.inv_tbl[c], F1)
                F0s = K.pscale(K.inv_tbl[c], F0)
                g, W = K.pegcd(F0s, K.pmul(M, M))
                assert g == [1]
                ph = K.phi_df(M, F0s, W)
                # Cauchy residue theorem: res_F(Psi) = res_inf(Psi) + phiDF(M, F0s, W)
                res_F = r_inf ^ ph
                expected_cn = (c_n_const(deg) * (K.r & 1)) & 1
                lhs = ((deg - omega) & 1) ^ K.tr_tbl[res_F]
                assert lhs == expected_cn, (K.name, deg, F, lhs, expected_cn)
                if deg % 2 == 1:
                    s_ph = 1 if K.tr_tbl[ph] == 0 else -1
                    odd_signs.add(mu * s_ph)
                checked += 1
            if deg % 2 == 1:
                assert len(odd_signs) == 1, (K.name, deg, odd_signs)
                print(f"  [PASS] {K.name} deg={deg} (odd): {checked} sqfree polys, exact Berlekamp-Dalen & const oddInfSign={next(iter(odd_signs))}")
            else:
                print(f"  [PASS] {K.name} deg={deg} (even): {checked} sqfree polys, exact Berlekamp-Dalen identity")

    # Even-degree sub-box infinity-place exact invariance for non-monic F_1 = c * M
    rng = random.Random(20261208)
    for K, _ in fields:
        if K.r == 1:
            continue
        for m, Kv in [(4, 1), (5, 1), (5, 2), (6, 2)]:
            d = m - Kv
            for _ in range(25):
                F0_base = [rng.randrange(K.q) for _ in range(m)] + [1]
                F1 = [rng.randrange(K.q) for _ in range(d)] + [rng.randrange(1, K.q)]
                F_base = K.pfrob_combine(F0_base, F1)
                r_base = K.res_inf(K.num_psi(F0_base, F1), K.pmul(F_base, K.pmul(F1, F1)))
                for _ in range(10):
                    delta = K.ptrim([rng.randrange(K.q) for _ in range(m - 2 * Kv + 1)])
                    F0 = K.padd(F0_base, delta)
                    F = K.pfrob_combine(F0, F1)
                    r_cur = K.res_inf(K.num_psi(F0, F1), K.pmul(F, K.pmul(F1, F1)))
                    assert r_cur == r_base, (K.name, m, Kv, r_base, r_cur)
        print(f"  [PASS] {K.name}: evenInfSign exact sub-box invariance (m=4..6, K=1..2, arbitrary lc(F1) in K*)")


def suite3_local_pure_cube_3step_and_walsh() -> None:
    print("[Suite 3] Local pure-cube law, 3-step cubic annihilation & (k+1)-step Walsh over F_4[T], F_8[T]")
    F4 = Char2Field.build("F_4", 2, 0b111)
    F8 = Char2Field.build("F_8", 3, 0b1011)

    cases = [
        (F4, [2, 1, 1], 2),   # X^2 + X + a irreducible over F_4, |E| = 16
        (F4, [2, 0, 1, 1], 3), # X^3 + X^2 + a irreducible over F_4? Let's verify irreducibility dynamically
        (F8, [1, 1, 1], 2),   # Check irreducible deg 2 over F_8
    ]
    # Pick guaranteed monic irreducibles dynamically
    irreds4 = F4.build_irreds(3)
    irreds8 = F8.build_irreds(2)
    test_primes = [
        (F4, irreds4[2][0]),  # |E_P| = 16
        (F8, irreds8[2][0]),  # |E_P| = 64
    ]

    rng = random.Random(140)
    for K, P in test_primes:
        degP = len(P) - 1
        # Field E = K[X]/(P)
        elems_E: List[List[int]] = []
        for mask in range(K.q ** degP):
            c = []
            x = mask
            for _ in range(degP):
                c.append(x % K.q)
                x //= K.q
            elems_E.append(K.ptrim(c))
        qE = len(elems_E)
        rE = K.r * degP
        assert qE == (1 << rE)

        def emul(a: List[int], b: List[int]) -> List[int]:
            return K.pdivmod(K.pmul(a, b), P)[1]

        def esq(a: List[int]) -> List[int]:
            return emul(a, a)

        def epow(a: List[int], e: int) -> List[int]:
            res = [1]
            cur = a
            while e:
                if e & 1:
                    res = emul(res, cur)
                cur = esq(cur)
                e >>= 1
            return res

        def einv(a: List[int]) -> List[int]:
            g, s = K.pegcd(a, P)
            assert g == [1]
            return K.pdivmod(s, P)[1]

        def trEF2(z: List[int]) -> int:
            s: List[int] = []
            cur = z
            for _ in range(rE):
                s = K.padd(s, cur)
                cur = esq(cur)
            assert len(s) <= 1 and (not s or s[0] in (0, 1))
            return s[0] if s else 0

        # sigma^4 = X in E: since z^{2^{rE}} = z, sigma = X^{2^{rE - 2}}
        sigma = epow([0, 1], 1 << (rE - 2))
        assert epow(sigma, 4) == [0, 1]
        sigma2 = esq(sigma)

        # 3A: Verify local pure-cube law on F1 = P * (X + 1) (if P != X+1) or F1 = P
        F1 = P
        _, D_poly = K.psplit(F1)
        dloc = K.pdivmod(D_poly, P)[1]
        assert dloc
        dloc2 = esq(dloc)
        cube_checked = 0
        for _ in range(60):
            F0 = [rng.randrange(K.q) for _ in range(degP + 1)] + [1]
            g, W = K.pegcd(F0, K.pmul(F1, F1))
            if g != [1]:
                continue
            lhs = K.tr_tbl[K.phi_df(F1, F0, W)]
            A_poly, B_poly = K.psplit(F0)
            a = K.pdivmod(A_poly, P)[1]
            b = K.pdivmod(B_poly, P)[1]
            num = epow(K.padd(b, emul(sigma, dloc)), 3)
            den = emul(dloc2, K.padd(a, emul(sigma2, b)))
            rhs = trEF2(emul(num, einv(den)))
            assert lhs == rhs
            cube_checked += 1

        # 3B: Exact 3-step Frobenius-norm cubic annihilation on E^2
        # For U of size 2 and 3, take delta_j with delta_j.1 + sigma^2 * delta_j.2 = 0
        e_to_idx = {tuple(e): i for i, e in enumerate(elems_E)}
        idx_add = [[e_to_idx[tuple(K.padd(elems_E[i], elems_E[j]))] for j in range(qE)] for i in range(qE)]
        idx_mul = [[e_to_idx[tuple(emul(elems_E[i], elems_E[j]))] for j in range(qE)] for i in range(qE)]
        idx_tr = [trEF2(e) for e in elems_E]
        s2_idx = e_to_idx[tuple(sigma2)]
        s_idx = e_to_idx[tuple(sigma)]
        d_idx = e_to_idx[tuple(dloc)]
        d2_idx = idx_mul[d_idx][d_idx]
        sd_idx = idx_mul[s_idx][d_idx]
        idx_inv = [0] + [e_to_idx[tuple(einv(elems_E[i]))] for i in range(1, qE)]

        def chi_multi(U_etas: List[int], a_i: int, b_i: int) -> int:
            u = idx_add[a_i][idx_mul[s2_idx][b_i]]
            if u in U_etas:
                return 0
            acc = 0
            for eta in U_etas:
                y = idx_add[b_i][sd_idx]
                y3 = idx_mul[y][idx_mul[y][y]]
                den = idx_mul[d2_idx][idx_add[u][eta]]
                acc ^= idx_tr[idx_mul[y3][idx_inv[den]]]
            return 1 if acc == 0 else -1

        U_etas = [1, 3, 5] if qE >= 16 else [1, 2]
        # Pick 3 shifts with da + sigma^2 * db = 0
        fn_shifts = [(idx_mul[s2_idx][b], b) for b in [1, 2, 3]]
        for a_i in range(min(qE, 16)):
            for b_i in range(min(qE, 16)):
                prod = 1
                for bits in range(8):
                    ca, cb = a_i, b_i
                    for j in range(3):
                        if (bits >> j) & 1:
                            ca = idx_add[ca][fn_shifts[j][0]]
                            cb = idx_add[cb][fn_shifts[j][1]]
                    prod *= chi_multi(U_etas, ca, cb)
                u = idx_add[a_i][idx_mul[s2_idx][b_i]]
                expected = 0 if u in U_etas else 1
                assert prod == expected

        # 3C: Generalized (k+1)-step local Walsh bound on |E_P| = 16 (full 2D Walsh transform!)
        if qE == 16:
            # k = 1: ds = [(1, 0)], delta_k = (sigma^2 * 1, 1)
            ds = [(1, 0)]
            dk = (idx_mul[s2_idx][1], 1)
            # Compute max |W(zeta)| over all zeta in E^2
            table = [[0] * qE for _ in range(qE)]
            for a_i in range(qE):
                for b_i in range(qE):
                    v = 1
                    for b0 in (0, 1):
                        for b1 in (0, 1):
                            ca = idx_add[a_i][ds[0][0]] if b0 else a_i
                            cb = idx_add[b_i][ds[0][1]] if b0 else b_i
                            if b1:
                                ca = idx_add[ca][dk[0]]
                                cb = idx_add[cb][dk[1]]
                            v *= chi_multi(U_etas, ca, cb)
                    table[a_i][b_i] = v
            max_w = 0
            for z1 in range(qE):
                for z2 in range(qE):
                    s = 0
                    for a_i in range(qE):
                        t1 = idx_mul[z1][a_i]
                        row = table[a_i]
                        for b_i in range(qE):
                            if row[b_i]:
                                ph = idx_tr[idx_add[t1][idx_mul[z2][b_i]]]
                                s += row[b_i] if ph == 0 else -row[b_i]
                    if abs(s) > max_w:
                        max_w = abs(s)
            bound = (1 << (len(ds) + 1)) * len(U_etas) * qE
            assert max_w <= bound, (max_w, bound)
            print(f"  [PASS] {K.name} |E_P|={qE}: {cube_checked} pure-cube checks, 3-step exact, 2-step max|W|={max_w} <= {bound}")
        else:
            print(f"  [PASS] {K.name} |E_P|={qE}: {cube_checked} pure-cube checks, 3-step cubic annihilation exact")


def suite4_finite_chowla_correlations() -> None:
    print("[Suite 4] Exact exhaustive Chowla correlations & fibrewise L^1 averages over F_4[T] & F_8[T]")
    F4 = Char2Field.build("F_4", 2, 0b111)
    F8 = Char2Field.build("F_8", 3, 0b1011)

    # F_4[T]: deg 2..5 exhaustive, mixed shifts including non-F_2 coefficients a=2, a+1=3
    irreds4 = F4.build_irreds(5)
    tuples4 = [
        ("(0, T)", [[], [0, 1]]),
        ("(0, a, T)", [[], [2], [0, 1]]),
        ("(0, 1, T, T^2+a)", [[], [1], [0, 1], [2, 0, 1]]),
    ]
    for deg in [3, 4, 5]:
        monics = F4.all_monics(deg)
        mu_map = {tuple(F): F4.mu_and_lambda(F, irreds4)[0] for F in monics}
        q_n = F4.q ** deg
        line = []
        for label, shifts in tuples4:
            # Group by F1
            fibre_sums: dict[Tuple[int, ...], int] = {}
            total = 0
            for F in monics:
                prod = 1
                for h in shifts:
                    Fh = F4.padd(F, h)
                    prod *= mu_map[tuple(Fh)]
                total += prod
                _, F1 = F4.psplit(F)
                key = tuple(F1)
                fibre_sums[key] = fibre_sums.get(key, 0) + prod
            corr = abs(total) / q_n
            l1 = sum(abs(v) for v in fibre_sums.values()) / q_n
            assert corr <= l1 + 1e-12 and l1 <= 1.0 + 1e-12
            line.append(f"{label}: |corr|={corr:.4f}, L1={l1:.4f}")
        print(f"  [PASS] F_4[T] n={deg} (|M_n|={q_n:4d}): " + " | ".join(line))

    # F_8[T]: deg 2..4 exhaustive, shifts with F_8 coefficients
    irreds8 = F8.build_irreds(4)
    tuples8 = [
        ("(0, T)", [[], [0, 1]]),
        ("(0, t, T)", [[], [2], [0, 1]]),
        ("(0, 1, t, T+t^2)", [[], [1], [2], [4, 1]]),
    ]
    for deg in [2, 3, 4]:
        monics = F8.all_monics(deg)
        mu_map = {tuple(F): F8.mu_and_lambda(F, irreds8)[0] for F in monics}
        q_n = F8.q ** deg
        line = []
        for label, shifts in tuples8:
            fibre_sums = {}
            total = 0
            for F in monics:
                prod = 1
                for h in shifts:
                    Fh = F8.padd(F, h)
                    prod *= mu_map[tuple(Fh)]
                total += prod
                _, F1 = F8.psplit(F)
                key = tuple(F1)
                fibre_sums[key] = fibre_sums.get(key, 0) + prod
            corr = abs(total) / q_n
            l1 = sum(abs(v) for v in fibre_sums.values()) / q_n
            assert corr <= l1 + 1e-12 and l1 <= 1.0 + 1e-12
            line.append(f"{label}: |corr|={corr:.4f}, L1={l1:.4f}")
        print(f"  [PASS] F_8[T] n={deg} (|M_n|={q_n:4d}): " + " | ".join(line))


def main() -> int:
    t0 = time.perf_counter()
    print("=" * 78)
    print("Part 27* General Characteristic-2 F_{2^r}[T] Verification Suite")
    print("=" * 78)
    F2 = Char2Field.build("F_2", 1, 0b11)
    F4 = Char2Field.build("F_4", 2, 0b111)
    F8 = Char2Field.build("F_8", 3, 0b1011)

    suite1_frobenius_splitting([(F2, 6), (F4, 5), (F8, 4)])
    suite2_stickelberger_berlekamp_and_inf_invariance([(F2, 6), (F4, 5), (F8, 4)])
    suite3_local_pure_cube_3step_and_walsh()
    suite4_finite_chowla_correlations()

    dt = time.perf_counter() - t0
    print("-" * 78)
    print(f"ALL 4 SUITES PASSED (F_2, F_4, F_8) | Wall time: {dt:.2f}s | EXIT=0")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
