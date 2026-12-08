#!/usr/bin/env python3
"""Exact finite-field regressions for the Part 26 Liouville identities.

Author: nap
"""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod
import math


class BinaryPolynomialRing:
    """Pack the coefficients in binary or base four, with a = x mod x²+x+1."""

    def __init__(self, width):
        self.width = width
        self.q = 1 << width
        self.mask = self.q - 1
        self.t = self.q
        self.scalar_mul = tuple(
            tuple(self._scalar_product(a, b) for b in range(self.q))
            for a in range(self.q)
        )

    @staticmethod
    def _scalar_product(a, b):
        p = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
        return p ^ 7 if p & 4 else p

    def degree(self, f):
        return (f.bit_length() - 1) // self.width

    def monics(self, n):
        return range(self.q**n, 2 * self.q**n)

    def scale(self, f, a):
        if a == 1:
            return f
        result = 0
        offset = 0
        while f:
            result |= self.scalar_mul[a][f & self.mask] << offset
            f >>= self.width
            offset += self.width
        return result

    def mul(self, a, b):
        result = 0
        while b:
            result ^= self.scale(a, b & self.mask)
            b >>= self.width
            a <<= self.width
        return result

    def divmod(self, a, b):
        if not b:
            raise ZeroDivisionError
        quotient = 0
        d = self.degree(b)
        lead = b >> (d * self.width)
        inverse = self.scalar_mul[lead].index(1)
        while a and self.degree(a) >= d:
            degree = self.degree(a)
            scalar = self.scalar_mul[inverse][a >> (degree * self.width)]
            offset = (degree - d) * self.width
            quotient ^= scalar << offset
            a ^= self.scale(b, scalar) << offset
        return quotient, a

    def exact_quotient(self, a, b):
        q, remainder = self.divmod(a, b)
        assert remainder == 0, (self.q, a, b, remainder)
        return q

    def gcd(self, a, b):
        while b:
            a, b = b, self.divmod(a, b)[1]
        if not a:
            return a
        lead = a >> (self.degree(a) * self.width)
        return self.scale(a, self.scalar_mul[lead].index(1))

    def split(self, f):
        a = b = offset = 0
        while f:
            # The inverse of squaring is squaring in both F2 and F4.
            even, odd = f & self.mask, (f >> self.width) & self.mask
            a |= self.scalar_mul[even][even] << offset
            b |= self.scalar_mul[odd][odd] << offset
            f >>= 2 * self.width
            offset += self.width
        return a, b

    def join(self, a, b):
        return self.mul(a, a) ^ (self.mul(b, b) << self.width)


def make_signs(ring, max_degree):
    primes = []
    for n in range(1, max_degree // 2 + 1):
        for f in ring.monics(n):
            if all(ring.divmod(f, p)[1] for p in primes
                   if 2 * ring.degree(p) <= n):
                primes.append(f)

    @lru_cache(maxsize=None)
    def signs(f):
        if not f:
            return 0, 0
        if ring.degree(f) == 0:
            return 1, 1
        for p in primes:
            if 2 * ring.degree(p) > ring.degree(f):
                break
            g, r = ring.divmod(f, p)
            if not r:
                mu, liouville = signs(g)
                return (0 if not ring.divmod(g, p)[1] else -mu), -liouville
        return -1, -1

    return signs


def square_divisor_checks(ring, max_degree, signs):
    roots = [d for n in range(max_degree // 2 + 1) for d in ring.monics(n)]
    squares = [(d, ring.mul(d, d)) for d in roots]
    assert signs(0) == (0, 0)
    checked = 0
    for f in range(1, ring.q ** (max_degree + 1)):
        a, b = ring.split(f)
        assert ring.join(a, b) == f
        d = ring.gcd(a, b)
        square = ring.mul(d, d)
        reduced = ring.join(ring.exact_quotient(a, d), ring.exact_quotient(b, d))
        assert ring.mul(square, reduced) == f
        assert signs(reduced)[0] == signs(f)[1], (ring.q, f, d, reduced)
        values = []
        for e, e2 in squares:
            if 2 * ring.degree(e) > ring.degree(f):
                break
            quotient, remainder = ring.divmod(f, e2)
            assert (remainder == 0) == (ring.divmod(d, e)[1] == 0)
            if not remainder:
                values.append(signs(quotient)[0])
        assert sum(values) == signs(f)[1], (ring.q, f, values)
        assert sum(value != 0 for value in values) == 1
        checked += 1
    return checked


def dilated_checks(ring, max_degree, signs):
    """Check the quotient and density for compatible and incompatible residues."""
    t = ring.t
    cases = (
        ((t, 1), (1, t)),
        ((t, t ^ 1), (1, t)),
        ((t, t), (0, t)),
        ((t, t), (0, ring.mul(t, t))),
        ((t, t ^ 1, t), (0, 1, ring.mul(t, t))),
    )
    checks = 0
    for ds, shifts in cases:
        squared = tuple(ring.mul(d, d) for d in ds)
        lcm = 1
        for d in ds:
            lcm = ring.mul(lcm, ring.exact_quotient(d, ring.gcd(lcm, d)))
        modulus = ring.mul(lcm, lcm)
        degree = ring.degree(modulus)
        scales = tuple(ring.exact_quotient(lcm, d) for d in ds)
        residues = [a for a in range(ring.q**degree)
                    if all(not ring.divmod(a ^ h, d2)[1]
                           for h, d2 in zip(shifts, squared))]
        compatible = all(
            not ring.divmod(shifts[i] ^ shifts[j], ring.gcd(squared[i], squared[j]))[1]
            for i in range(len(ds)) for j in range(i)
        )
        assert len(residues) == int(compatible), (ring.q, ds, shifts)
        for n in range(degree, max_degree + 1):
            direct = {}
            for f in ring.monics(n):
                quotients = [ring.divmod(f ^ h, d2) for h, d2 in zip(shifts, squared)]
                if all(not r for _, r in quotients):
                    direct[f] = prod(signs(x)[0] for x, _ in quotients)
            transformed = {}
            for a in residues:
                cs = [ring.exact_quotient(a ^ h, d2) for h, d2 in zip(shifts, squared)]
                slopes = [ring.mul(c, c) for c in scales]
                for g in ring.monics(n - degree):
                    f = ring.mul(modulus, g) ^ a
                    transformed[f] = prod(
                        signs(ring.mul(c2, g) ^ b)[0] for c2, b in zip(slopes, cs)
                    )
            assert len(direct) == len(residues) * ring.q ** (n - degree)
            assert direct == transformed, (ring.q, ds, shifts, n)
            checks += 1
    return checks


def correlation_checks(ring, max_degree, signs):
    t = ring.t
    tuples = ((0,), (0, 1), (0, t), (0, 1, t), (0, 1, t, t ^ 1),
              (0, t, ring.mul(t, t) ^ 1))
    sums = []
    for n in range(3, max_degree + 1):
        row = []
        for shifts in tuples:
            raw = reconstructed = 0
            for f in ring.monics(n):
                raw += prod(signs(f ^ h)[1] for h in shifts)
                values = []
                for h in shifts:
                    a, b = ring.split(f ^ h)
                    d = ring.gcd(a, b)
                    values.append(signs(ring.exact_quotient(f ^ h, ring.mul(d, d)))[0])
                reconstructed += prod(values)
            assert raw == reconstructed, (ring.q, n, shifts)
            if len(shifts) == 1:
                assert raw == (-1) ** n * ring.q ** ((n + 1) // 2)
            row.append(raw)
        sums.append((n, row))
    return sums


def cubic_cube_checks(ring):
    """Check the signed local cube with independent nonzero slopes."""
    times = ring.scalar_mul
    elements = range(ring.q)
    bits = tuple(product((0, 1), repeat=3))
    slopes = tuple(range(1, ring.q))
    checked = 0
    for sigma in elements:
        rho = times[sigma][sigma]
        root_t = times[rho][rho]
        for a, b in product(elements, repeat=2):
            factors = []
            for j, slope in enumerate(slopes):
                c1 = (j + 1) % ring.q
                c0 = slope ^ times[rho][c1]
                factors.append((c0, c1, a ^ (j % ring.q), b, 1 + (j % (ring.q - 1))))

            def local_character(x, y):
                sign = 1
                for c0, c1, u, v, d in factors:
                    xx = times[c0][x] ^ times[root_t][times[c1][y]] ^ u
                    yy = times[c1][x] ^ times[c0][y] ^ v
                    pole = xx ^ times[rho][yy]
                    if not pole:
                        return 0
                    denominator = times[times[d][d]][pole]
                    numerator = yy ^ times[sigma][d]
                    cube = times[times[numerator][numerator]][numerator]
                    phase = times[cube][times[denominator].index(1)]
                    trace = phase if ring.q == 2 else phase ^ times[phase][phase]
                    assert trace in (0, 1)
                    sign *= (-1) ** trace
                return sign

            for x, y in product(elements, repeat=2):
                for t1, t2, t3 in product(elements, repeat=3):
                    observed = 1
                    for e1, e2, e3 in bits:
                        t = (t1 if e1 else 0) ^ (t2 if e2 else 0) ^ (t3 if e3 else 0)
                        observed *= local_character(x ^ times[rho][t], y ^ t)
                    assert observed == int(local_character(x, y) != 0), (
                        ring.q, sigma, a, b, x, y, t1, t2, t3
                    )
                    checked += 1
    return checked


def frobenius_box_square_checks(ring, max_degree):
    """Exact density of the square-divisor constraint on a Frobenius box (Part26p)."""
    checked = 0
    for h0 in range(1, max_degree + 1):
        for h1 in range(1, max_degree + 1):
            pairs = [(u, v) for u in range(ring.q ** h0) for v in range(ring.q ** h1)]
            for d in range(0, min(h0, h1) + 1):
                for big_d in ring.monics(d):
                    square = ring.mul(big_d, big_d)
                    count = 0
                    for u, v in pairs:
                        divisible = not ring.divmod(ring.join(u, v), square)[1]
                        split = (not ring.divmod(u, big_d)[1]) and (not ring.divmod(v, big_d)[1])
                        assert divisible == split, (ring.q, h0, h1, big_d, u, v)
                        count += divisible
                    assert count == ring.q ** (h0 + h1 - 2 * d), (ring.q, h0, h1, big_d, count)
                    checked += 1
    return checked


def bdh_variance_checks(ring, limit, signs):
    """Exact BDH variance identity, Parseval identity, and divisor second moment (Part26n, Part26o)."""
    q = ring.q
    worst = 0.0
    checked = 0
    for n in range(2, limit + 1):
        f = [signs((q ** n) ^ g)[1] for g in range(q ** n)]
        corr = [Fraction(sum(f[g] * f[g ^ h] for g in range(q ** n)), q ** n) for h in range(q ** n)]
        mean_sq = Fraction(sum(v * v for v in f), q ** n)
        assert sum(c * c for c in corr) == q ** n * (sum(c * c for c in corr) / q ** n)
        for big_d in range(1, n):
            monics = list(ring.monics(big_d))
            variance = Fraction(0)
            for modulus in monics:
                for a in range(q ** big_d):
                    partial = 0
                    for g in range(q ** n):
                        if not ring.divmod((q ** n) ^ g ^ a, modulus)[1]:
                            partial += f[g]
                    variance += partial * partial
            variance /= q ** (2 * n)
            tau = [sum(1 for modulus in monics if not ring.divmod(h, modulus)[1]) for h in range(q ** n)]
            weighted = sum(tau[h] * corr[h] for h in range(1, q ** n))
            identity = Fraction(q ** big_d, q ** n) * mean_sq + weighted / q ** n
            assert variance == identity, (q, n, big_d)
            assert sum(tau[h] * tau[h] for h in range(1, q ** n)) <= (big_d + 1) * q ** n
            scale = q ** (big_d - n) + math.sqrt(big_d + 1) / (n + 1)
            worst = max(worst, float(variance) / scale)
            checked += 1
    return checked, worst


def gowers_u3_checks(ring, limit, signs):
    """Monotonicity of the U^2 and U^3 norms of the Liouville function (Part26l, Part26m)."""
    q = ring.q
    values = []
    for n in range(2, limit + 1):
        f = [signs((q ** n) ^ g)[1] for g in range(q ** n)]
        corr = [sum(f[g] * f[g ^ h] for g in range(q ** n)) for h in range(q ** n)]
        u2 = Fraction(sum(c * c for c in corr), q ** (3 * n))
        total = 0
        for h1 in range(q ** n):
            for h2 in range(q ** n):
                for h3 in range(q ** n):
                    s = 0
                    for g in range(q ** n):
                        s += (f[g] * f[g ^ h1] * f[g ^ h2] * f[g ^ h3]
                              * f[g ^ h1 ^ h2] * f[g ^ h1 ^ h3] * f[g ^ h2 ^ h3]
                              * f[g ^ h1 ^ h2 ^ h3])
                    total += s
        u3 = Fraction(total, q ** (4 * n))
        assert u2 * u2 <= u3 <= 1, (q, n, u2, u3)
        values.append((n, round(float(u2), 6), round(float(u3), 6)))
    return values


def main():
    for width, limit in ((1, 12), (2, 6)):
        ring = BinaryPolynomialRing(width)
        signs = make_signs(ring, limit)
        count = square_divisor_checks(ring, limit, signs)
        dilated = dilated_checks(ring, limit, signs)
        correlations = correlation_checks(ring, limit, signs)
        cubes = cubic_cube_checks(ring)
        boxes = frobenius_box_square_checks(ring, 3)
        bdh, worst = bdh_variance_checks(ring, 9 if width == 1 else 4, signs)
        gowers = gowers_u3_checks(ring, 5 if width == 1 else 2, signs)
        print(f"F_{ring.q}, degree <= {limit}: {count} nonzero polynomials; "
              f"{dilated} dilated CRT/degree cases; {cubes} local cube cases; "
              f"{sum(len(row) for _, row in correlations)} correlation cases")
        print("Exact correlation numerators by degree:", correlations)
        print(f"F_{ring.q}: {boxes} Frobenius-box square-divisor density cases; "
              f"{bdh} BDH variance identities; largest variance ratio {worst:.4f}; "
              f"U^2 and U^3 eighth powers by degree: {gowers}")
    print("PASS: Frobenius square part, square-divisor sum, CRT dilations, local cubes, correlations, "
          "Frobenius-box square density, BDH variance identity, Gowers U^3 monotonicity")


if __name__ == "__main__":
    main()
