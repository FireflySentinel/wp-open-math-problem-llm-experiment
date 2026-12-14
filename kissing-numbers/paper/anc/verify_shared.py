"""Exact check for the 12-dimensional two-pole estimate with shared moments."""

from flint import fmpz_poly, fmpz_mat, fmpz
from verify_poles import read_prefix, index, integer_matrix, OFFSETS
from verify_four import first_matrix, moment_matrix, pair_sum, product, SCALE
from verify_upper import check, dot, solve
from math import comb, sqrt
from fractions import Fraction as F
import struct, sys

N = 1348
Q = [
    119058,
    333453,
    10851974,
    15819930,
    -168808209,
    -405979811,
    397383536,
    1277126033,
    588118149,
]
DEN = 100000


def core(raw, N):
    rows = [
        (a - q - 2 * r, q, r)
        for a in range(11)
        for r in range(a // 2 + 1)
        for q in range(a - 2 * r + 1)
    ]
    keys = list(dict.fromkeys((q, r) for a, q, r in rows))
    m = len(keys)
    L = [11 - q - 2 * r for q, r in keys]
    check(m == 36 and sum(L) == 161)
    R, S = SCALE.numerator, SCALE.denominator
    wt = [
        [16 * R * R],
        [9 * R * R, 0, -16 * S * S],
        [12 * R * R, -16 * R * S],
        [12 * R * R, 16 * R * S],
    ]
    hs = [
        integer_matrix(raw, off, 173 if i == 0 else 172)
        for i, off in enumerate(OFFSETS)
    ]
    B = max(b for h, b in hs)
    base = fmpz(16 * R * R * B * 2**114 * 2)
    T = [fmpz_poly([1]), fmpz_poly([0, 1])]
    for j in range(2, 23):
        T.append(2 * T[1] * T[-1] - T[-2])
    P = [[fmpz_poly() for j in keys] for i in keys]
    for k, (H, b) in enumerate(hs):
        d = 12 if k == 0 else 11
        c0 = 822241035294227 * 16
        c1 = 3378112112901123 if k == 0 else 1950353937736199 * 2
        check(
            c0 / 2**57 == 1 / sqrt(120)
            and c1 / 2**57 == 1 / sqrt(1820) / sqrt(0.75 if k else 1.0)
        )
        W = [(j, 0, c0) for j in range(d)] + [
            (a, keys.index((q, r)), c1 * (N - 2)) for a, q, r in rows
        ]
        z = [[[fmpz(0) for _ in range(23)] for j in keys] for i in keys]
        for i, (a, l, u) in enumerate(W):
            for j, (b1, r, v) in enumerate(W):
                if l < r:
                    continue
                cij = H[i, j] * (u * v)
                z[l][r][a + b1] += cij
                z[l][r][abs(a - b1)] += cij
        g = fmpz_poly(wt[k]) * (N * (N - 1) * (B // b))
        for i in range(m):
            for j in range(i + 1):
                P[i][j] += g * sum(
                    (a * x for a, x in zip(z[i][j], T) if a), fmpz_poly()
                )
    return P, base, L


def subtract(P, base, Q, DEN):
    R, S = SCALE.numerator, SCALE.denominator
    d = len(Q) - 1
    coef = fmpz(DEN * (4 * R) ** d)
    q = sum(
        (a * (4 * R) ** (d - i) * fmpz_poly([-R, 4 * S]) ** i for i, a in enumerate(Q)),
        fmpz_poly(),
    )
    P[0][0] = P[0][0] * coef - q * base
    return coef


def values(P, L, coef):
    """Exact evaluations at enough integer nodes to recover the full determinant."""
    m = len(L)
    d = 2 * sum(L)
    check(all(P[i][j].degree() <= L[i] + L[j] for i in range(m) for j in range(i + 1)))
    for t in range(-d // 2, d // 2 + 1):
        A = fmpz_mat(m, m)
        for i, row in enumerate(P):
            for j in range(i + 1):
                a = row[j](t)
                # The common denominator introduced by subtracting Q is cleared in column zero.
                A[i, j] = a * coef if j == 0 and i else a
                if i != j:
                    A[j, i] = a
        yield A.det()


def interpolate(v):
    d = len(v) - 1
    coeff = []
    for i in range(d + 1):
        coeff.append(v[0])
        nxt = []
        for x, y in zip(v, v[1:]):
            a, r = divmod(y - x, i + 1)
            check(not r)
            nxt.append(a)
        v = nxt
    D = fmpz_poly()
    for i in range(d, -1, -1):
        D = D * fmpz_poly([d // 2 - i, 1]) + coeff[i]
    return D


def prove_det(P, L, coef):
    """Map [-1,1] to the positive axis, then split offending intervals in half."""
    det = interpolate(list(values(P, L, coef)))
    n = 2 * sum(L)

    def rev(f):
        return fmpz_poly([f[n - j] for j in range(n + 1)])

    def prove(a):
        check(a[0] > 0 and a[n] > 0)
        if all(q >= 0 for q in a.coeffs()):
            return 0
        t = fmpz_poly([1, 2])
        return 1 + max(prove(rev(rev(a)(t))), prove(a(t)))

    y = rev(det(fmpz_poly([1, -2])))(fmpz_poly([1, 1]))
    return prove(y)


def ordinary(M, N, Q, DEN):
    G = moment_matrix(12, N, M)
    h = [
        a / (N - 1)
        for a in pair_sum(N, product(12, [F(1)], [F(x, DEN) for x in Q]), 11)
    ]
    J = range(7, 11)
    v = (
        [F(1)]
        + [F(0)] * 6
        + solve([[G[i][j] for j in J] for i in J], [-h[i] / 2 - G[i][0] for i in J])
        + [F(0)]
    )
    t = [dot(row, v) for row in G]
    d = [2 * s + r for s, r in zip(t, h)]
    check(all(x >= 0 for x in d[1:]))
    L = d[0] - dot(v, t)
    radii = {1: F("3.4e-16"), 2: F("1.4e-21"), 3: F("6e-12"), 4: F("3.91e-12")}
    U = M[0][0] + sum(comb(N, k) * e for k, e in radii.items())
    check(N + L > U)
    return int(L * 10**6), int(U * 10**6)


def verify(file=None):
    raw = read_prefix(file)
    index(raw)
    M = first_matrix(12, file)
    check(
        [t for j in range(14) for t in M[j][: j + 1]]
        == [F(a) for a in struct.unpack_from("<105d", raw, 12980)]
    )
    lo, up = ordinary(M, N, Q, DEN)
    check((lo, up) == (4576262, 1352537981))
    H, b, L = core(raw, N)
    c = subtract(H, b, Q, DEN)
    depth = prove_det(H, L, c)
    check(depth == 4)
    print("K_12 <= 1347. Depth, floor(10^6 L), floor(10^6 U):", depth, lo, up)


if __name__ == "__main__":
    verify(*sys.argv[1:])
