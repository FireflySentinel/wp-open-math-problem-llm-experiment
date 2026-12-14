"""Rational verification of the 11-dimensional two-point contribution.
Python 3.10+ and curl, or supply a local Wave 5 kissing_d11.cl2c file.
"""

from fractions import Fraction as F
from math import comb
from pathlib import Path
import struct, subprocess, sys

from verify_four import RELEASE, SCALE, pair_sum, product
from verify_upper import check, mul


def read(file):
    if file is None:
        raw = subprocess.check_output(["curl", "-fsSL", RELEASE + "kissing_d11.cl2c"])
    else:
        raw = Path(file).read_bytes()
    check(
        struct.unpack_from("<8Id", raw) == (0x43324C43, 3, 11, 16, 20, 20, 130, 77, 0.5)
    )
    check(struct.unpack_from("<2I2d3I", raw, 88) == (0, 1, -1, 0.5, 0, 10, 9))

    def u(off):
        return struct.unpack_from("<I", raw, off)[0]

    pos = 124
    for _ in range(77):
        pos += 4 + 8 * u(pos)
    check(pos == 10856 and u(pos) == 13)
    K = F(struct.unpack_from("<d", raw, pos + 4)[0])
    index = {}
    for i in range(207):
        p = u(pos)
        index[i] = [p, pos + 4, 0]
        pos += 4 + 4 * p * (p + 1)
    for _ in range(9):
        i = u(pos)
        p = u(pos + 4)
        check(index[i][0] == p and index[i][2] == 0)
        index[i][2] = pos + 8
        pos += 8 + 4 * p * (p + 1)
    check(pos == len(raw))
    check(index[130] == [11, 944396, 22179748] and index[131] == [10, 944928, 0])

    def readmat(i):
        p, a, b = index[i]
        M = [[0] * p for _ in range(p)]
        for j in range(p):
            for l in range(j + 1):
                delta = 8 * (j * (j + 1) // 2 + l)
                M[j][l] = M[l][j] = sum(
                    F(struct.unpack_from("<d", raw, off + delta)[0])
                    for off in (a, b)
                    if off
                )
        return M

    return K, readmat(130), readmat(131)


def pair_poly(N, H, J):
    z = [SCALE / 4, SCALE]
    T = [[F(1)], z]
    for i in range(2, 11):
        x = [2 * v for v in mul(z, T[-1])]
        for j, a in enumerate(T[-2]):
            x[j] -= a
        T.append(x)
    r = [-x for x in mul(z, z)]
    r[0] += 1
    p = [F(0)] * 21
    for X, wt in [(H, [F(1)]), (J, r)]:
        for i, row in enumerate(X):
            for j, s in enumerate(row):
                for l, c in enumerate(mul(mul(T[i], T[j]), wt)):
                    p[l] += c * s * comb(N, 2)
    return p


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
    N = 866
    K, H, J = read(file)
    P = pair_poly(N, H, J)
    q = [F(i, 1000) for i in (224, 4319, 9094, -93448, -256628, 158288, 884816, 600000)]
    for i, a in enumerate(q):
        P[i] -= a
    depth = bernstein(P)
    z = pair_sum(N, product(11, [F(1)], q), 7)
    check(min(z[1:]) >= 0)
    L = z[0] / (N - 1)
    eps = [F(x) for x in ("4.1e-11", "1.4e-21", "5.8e-16", "4.1e-14")]
    U = K + sum(comb(N, k) * x for k, x in enumerate(eps, 1))
    check(N + L > U)
    check((depth, int(10**6 * L), int(10**6 * U)) == (2, 345996, 866208401))
    print(
        "K_11 <= 865. Depth, floor(10^6 L), floor(10^6 U):",
        depth,
        int(10**6 * L),
        int(10**6 * U),
    )


if __name__ == "__main__":
    verify(*sys.argv[1:])
