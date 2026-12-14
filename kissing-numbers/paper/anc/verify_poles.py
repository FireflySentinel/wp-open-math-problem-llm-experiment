"""Rational verification of the strengthened four-point inequality in dimension 12.
Requires python-flint; curl is used only if no local .cl2c path is supplied.
"""

from fractions import Fraction as F
from math import comb, sqrt
from pathlib import Path
import subprocess, struct, sys

from flint import fmpz_mat, fmpq_mat, fmpq, fmpq_poly
from verify_four import (
    first_matrix,
    moment_matrix,
    product,
    pair_sum,
    lower,
    SCALE,
    RELEASE,
)
from verify_upper import check, mul

OFFSETS = (181376, 543660, 822044, 1152416)
W = ((1,), (F(1, 2), -F(1, 2), -1), (F(1, 2), -1), (1, 1))


def read_prefix(file):
    nbytes = 1482784
    if file is not None:
        with Path(file).open("rb") as fp:
            raw = fp.read(nbytes)
    else:
        raw = subprocess.check_output(
            ["curl", "-fsSL", "-r", f"0-{nbytes - 1}", RELEASE + "kissing_d12.cl2c"]
        )
    check(
        len(raw) >= nbytes
        and struct.unpack_from("<8Id", raw)
        == (0x43324C43, 3, 12, 16, 22, 22, 136, 77, 0.5)
    )
    check(struct.unpack_from("<2I2d3I", raw, 88) == (0, 1, -1, 0.5, 0, 10, 9))
    return raw


def index(raw):
    pos = 12976
    out = {}
    for i in range(136):
        p = struct.unpack_from("<I", raw, pos)[0]
        out[i - 77] = pos + 4, p
        pos += 4 + 4 * p * (p + 1)
    check(pos == 1482784)
    check([out[i] for i in (0, 15, 29, 44)] == list(zip(OFFSETS, [173, 172, 172, 172])))
    return out


def integer_matrix(raw, off, p):
    size = p * (p + 1) // 2
    y = struct.unpack_from(f"<{size}d", raw, off)
    q = [x.as_integer_ratio() for x in y]
    base = max(d for _, d in q)
    H = fmpz_mat(p, p)
    for j in range(p):
        for i in range(j + 1):
            a, b = q[j * (j + 1) // 2 + i]
            H[i, j] = H[j, i] = a * (base // b)
    return H, base


def pole(raw, w, N):
    off = OFFSETS[w]
    D = 12 if w == 0 else 11
    p = D + 161
    H, h = integer_matrix(raw, off, p)
    L = 2**57
    c0 = 822241035294227 * 16
    c1 = 3378112112901123 if not w else 1950353937736199 * 2
    check(
        c0 / L == 1 / sqrt(120) and c1 / L == 1 / sqrt(1820) / sqrt(0.75 if w else 1.0)
    )
    U = []
    V = fmpz_mat(p, D)
    for j in range(D):
        V[j, j] = c0
    i = D
    for tot in range(11):
        for r in range(tot // 2 + 1):
            for q in range(tot - 2 * r + 1):
                if q == r == 0:
                    V[i, tot] = (N - 2) * c1
                else:
                    U.append(i)
                i += 1
    check(i == p and len(U) == 150)
    B = H * V
    B0 = fmpz_mat([[B[i, j] for j in range(D)] for i in U])
    A = fmpz_mat([[H[i, j] for j in U] for i in U])
    Y = A.solve(B0)
    check(A * Y == B0)
    S = fmpq_mat(V.transpose() * B) - B0.transpose() * Y
    return S * fmpq(N * (N - 1), h * L * L)


def rat(x):
    r = F(x)
    return fmpq(r.numerator, r.denominator)


def total_poly(raw, N):
    x = fmpq_poly([rat(SCALE / 4), rat(SCALE)])
    T = [fmpq_poly([1]), x]
    for j in range(2, 23):
        T.append(2 * x * T[-1] - T[-2])
    P = fmpq_poly()
    for w, wt in enumerate(W):
        S = pole(raw, w, N)
        b = [fmpq(0)] * 23
        for i in range(S.nrows()):
            for j in range(S.nrows()):
                b[i + j] += S[i, j] / 2
                b[abs(i - j)] += S[i, j] / 2
        poly = sum((a * v for a, v in zip(b, T)), fmpq_poly())
        P += fmpq_poly(list(map(rat, wt))) * poly
    check(P.degree() == 22)
    # Round down with a uniform allowance for the sign of t^i.
    Q = 10**10
    y = [F(int((P[j] * Q).floor()), Q) for j in range(23)]
    y[0] -= F(23, Q)
    return y


def bernstein(poly):
    d = len(poly) - 1
    p = [
        sum(c * comb(j, i) * (-1) ** (j - i) for j, c in enumerate(poly) if j >= i)
        * F(3, 2) ** i
        for i in range(d + 1)
    ]
    b = [
        sum(p[i] * comb(k, i) / comb(d, i) for i in range(k + 1)) for k in range(d + 1)
    ]

    def prove(row):
        if min(row) > 0:
            return 0
        check(row[0] > 0 and row[-1] > 0)
        left = [row[0]]
        right = [row[-1]]
        while len(row) > 1:
            row = [(a + b) / 2 for a, b in zip(row, row[1:])]
            left.append(row[0])
            right.append(row[-1])
        return 1 + max(prove(left), prove(right[::-1]))

    return prove(b)


def verify(file=None):
    N = 1350
    raw = read_prefix(file)
    index(raw)
    P = total_poly(raw, N)
    q = [F(j, 1000) for j in [675, 3797, 1002, -18794, 84560, -81429, -115517]]
    for i, a in enumerate(q):
        P[i] -= a
    depth = bernstein(P)
    M = first_matrix(12, file)
    check(
        [t for j in range(14) for t in M[j][: j + 1]]
        == [F(a) for a in struct.unpack_from("<105d", raw, 12980)]
    )
    G = moment_matrix(12, N, M)
    p = [-F(1161, 61208), F(51, 1093), F(6417, 8744), F(1)]
    f = mul(mul([1, -2], mul([1, 2], [1, 2])), mul(p, p))
    r = [F(j, 10**5) for j in (1021, -3065, -39958, -9568, 137324, 100000)]
    g = mul([1, 1], mul(r, r))

    def D(a):
        return pair_sum(N, product(12, [F(1)], a), 11)

    b = [F(72, 100) * x + F(136, 100) * y for x, y in zip(D(f), D(g))]
    L, d = lower(G, b, range(7, 11), F(1))
    g = [a / (N - 1) for a in D(q)]
    check(min(2 * x + y for x, y in zip(d[1:], g[1:])) >= 0)
    radii = {1: F("3.4e-16"), 2: F("1.4e-21"), 3: F("6e-12"), 4: F("3.91e-12")}
    U = M[0][0] + sum(comb(N, k) * e for k, e in radii.items())
    check(N + L + g[0] > U)
    results = depth, int(L * 10**6), int(g[0] * 10**6), int(U * 10**6)
    check(results == (6, 859098, 1718262, 1352541181))
    print(
        "K_12 <= 1349. Bernstein depth, floor(10^6 L), floor(10^6 Q), floor(10^6 U):",
        *results,
    )


if __name__ == "__main__":
    verify(*sys.argv[1:])
