"""Verify the rational strengthening of the published Wave 5 bound.

The input is the first matrix of the original CL2C file. For the global
polynomial enclosures we invoke the published verification (Section 6 of the paper).
Python 3.10+, curl. An optional argument names a local CL2C file.
"""

import struct
import subprocess
import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path

from verify_upper import check, dot, solve

RELEASE = "https://github.com/calistra-labs/calistra-math-proofs/releases/download/kissing-wave5-l2sos-v1/"
SCALE = F(6004799503160661, 2**52)


def first_matrix(n, file=None):
    """Read Haar type (0,0). All its row scales are exactly one."""
    if file is None:
        data = subprocess.check_output(
            ["curl", "-fsSL", "-r", "0-13999", RELEASE + f"kissing_d{n}.cl2c"]
        )
    else:
        with Path(file).open("rb") as source:
            data = source.read(14000)
    degree = 22 if n in (10, 12) else 20
    nz = 136 if degree == 22 else 130
    check(
        struct.unpack_from("<8Id", data)
        == (0x43324C43, 3, n, 16, degree, degree, nz, 77, 0.5)
    )
    check(struct.unpack_from("<2I2d3I", data, 88) == (0, 1, -1, 0.5, 0, 10, 9))
    pos = 124
    dim = degree // 2 + 3
    for i in range(77):
        (p,) = struct.unpack_from("<I", data, pos)
        if i == 0:
            check(
                p == dim and struct.unpack_from(f"<{p}d", data, pos + 4) == (1.0,) * p
            )
        pos += 4 + 8 * p
    check(pos == (12976 if degree == 22 else 10856))
    check(struct.unpack_from("<I", data, pos) == (dim,))
    pos += 4
    M = [[F(0)] * dim for _ in range(dim)]
    for i in range(dim):
        for j in range(i + 1):
            M[i][j] = M[j][i] = F(struct.unpack_from("<d", data, pos)[0])
            pos += 8
    solve(M, [F(0)] * dim)
    return M


def times_t(n, v):
    """t P_i = ((i+n-2) P_(i+1) + i P_(i-1))/(2i+n-2)."""
    out = [F(0)] * (len(v) + 1)
    for i, x in enumerate(v):
        out[i + 1] += x * F(i + n - 2, 2 * i + n - 2)
        if i:
            out[i - 1] += x * F(i, 2 * i + n - 2)
    return out


def affine(n, v, a, b):
    w = [a * x for x in times_t(n, v)]
    for i, x in enumerate(v):
        w[i] += b * x
    return w


def product(n, v, monomial_coefficients):
    w = [F(0)]
    for k, c in enumerate(reversed(monomial_coefficients)):
        if k:
            w = times_t(n, w)
        if len(w) < len(v):
            w.extend([F(0)] * (len(v) - len(w)))
        for i, x in enumerate(v):
            w[i] += c * x
    return w


def pair_sum(N, v, D):
    """Coefficients of (1/N) sum_{x!=y} f(x.y) on (1,z_1,...,z_D)."""
    check(len(v) <= D + 1)
    return [N * v[0] - sum(v)] + v[1:] + [F(0)] * (D + 1 - len(v))


def moment_matrix(n, N, M):
    D = len(M) - 3
    T = [[F(1)], [SCALE / 4, SCALE]]
    for j in range(2, D + 1):
        w = affine(n, T[-1], 2 * SCALE, SCALE / 2)
        for i, x in enumerate(T[-2]):
            w[i] -= x
        T.append(w)
    V = [[F(x)] + [F(0)] * D for x in (1, N)]
    V.extend([[F(N, 2) * b for b in pair_sum(N, t, D)] for t in T])
    check(V[2] == [F(comb(N, 2))] + [F(0)] * D)
    cols = list(zip(*V))
    return [[dot(x, [dot(r, y) for r in M]) for y in cols] for x in cols]


def lower(G, f, J, lam):
    tail = solve([[G[i][j] for j in J] for i in J], [lam * f[i] - G[i][0] for i in J])
    v = [F(1)] + [F(0)] * (len(G) - 1)
    for i, t in zip(J, tail):
        v[i] = t
    h = [dot(row, v) for row in G]
    d = [x - lam * q for x, q in zip(h, f)]
    check(lam >= 0 and all(t >= 0 for t in d[1:]) and all(d[i] == 0 for i in J))
    return 2 * d[0] - dot(v, h), d


def verify12(file=None):
    n, N = 12, 1352
    M = first_matrix(n, file)
    G = moment_matrix(n, N, M)
    p = [-F(1161, 61208), F(51, 1093), F(6417, 8744), F(1)]
    pol = product(n, product(n, [F(1)], p), p)
    pol = affine(n, affine(n, affine(n, pol, 2, 1), 2, 1), -2, 1)
    f = pair_sum(N, pol, 11)
    L, d = lower(G, f, range(7, 11), F(3, 4))
    check(L > F(4, 5) and 10**6 * L // 1 == 814431)
    check(min(d[i] for i in (1, 2, 3, 4, 5, 6, 11)) > F(1, 50))
    # Published interval bounds inflated beyond the displayed rounding units.
    radii = {1: F("3.4e-16"), 2: F("1.4e-21"), 3: F("6e-12"), 4: F("3.91e-12")}
    U = M[0][0] + sum(comb(N, k) * e for k, e in radii.items())
    check(U < N + F(11, 20) and U < N + L and U * 10**6 // 1 == 1352544395)
    print(
        "K_12 <= 1351. floor(10^6 L) =",
        L * 10**6 // 1,
        "floor(10^6 U) =",
        U * 10**6 // 1,
    )


if __name__ == "__main__":
    verify12(*sys.argv[1:])
