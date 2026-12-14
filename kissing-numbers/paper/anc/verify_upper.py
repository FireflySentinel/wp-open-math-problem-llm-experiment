"""Verify the three-point upper bounds for K_18, K_19, K_23, K_42 (Sections 2-5 of the paper).

Requires Python 3.10+, curl, and a C++20 compiler with signed __int128.
The only external inputs are the pinned, public coefficient files.
"""

import json
import subprocess
from collections import defaultdict
from fractions import Fraction as F
from itertools import pairwise
from math import comb, factorial, lcm, prod
from pathlib import Path
from tempfile import TemporaryDirectory

BASE = (
    "https://raw.githubusercontent.com/calistra-labs/calistra-math-proofs/"
    "81edfc84dfdf82e794148a087cc53072f03b4689/kissing-upper-bounds/"
)

# Excluded N, alpha, beta, eta, floor(10^6 R), floor(10^6 L).
TARGETS = {
    18: (16369, F("6.05e-5"), F(0), F(0), 16369987576, 16369990264),
    19: (24367, F("6.04e-5"), F(0), F(0), 24368035034, 24368471717),
    23: (122085, F("1e-8"), F("4.71e-10"), F(0), 122092010623, 122092021184),
    42: (
        106531937,
        F("1.25856e-5"),
        F("3.2e-11"),
        F("8e-12"),
        106919591099557,
        106919591724661,
    ),
}


def read_data(n):
    rel = ("" if n == 23 else "wave4/") + f"certs/kissing_d{n}.cert.json"
    raw = subprocess.check_output(["curl", "-fsSL", BASE + rel])
    c = json.loads(raw)
    check(c["dim"] == n and c["d_bv"] == (26 if n in (18, 19) else 24))
    return parse(c)


def check(test):
    if not test:
        raise ArithmeticError("invalid certificate")


def dyadic(s):
    mantissa, exponent = s.split("p")
    whole, _, frac = mantissa.partition(".")
    return int(whole + frac, 16) * F(2) ** (int(exponent) - 4 * len(frac))


def exact(pair):
    x, y = pair
    return dyadic(x) + dyadic(y)


def gegen(lam2, d):
    # i! C_i^{lam2/2} in ascending monomial order
    seq = [[1]]
    for i in range(1, d + 1):
        z = [0] + [(lam2 + 2 * i - 2) * a for a in seq[-1]]
        if i >= 2:
            for j, a in enumerate(seq[-2]):
                z[j] -= (i - 1) * (lam2 + i - 2) * a
        seq.append(z)
    return seq


def mul(x, y):
    out = [0] * (len(x) + len(y) - 1)
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                if b:
                    out[i + j] += a * b
    return out


def parse(c):
    n, d = c["dim"], c["d_bv"]
    a = [exact(x) for x in c["a"]]
    b = [exact(c["b"][k]) for k in ("b00", "b01", "b11")]
    g = [[[exact(x) for x in row] for row in m["entries"]] for m in c["G"]]
    check(c["s0_hex"] == "0x1p-1" and len(g) == d + 1 and len(a) == 2 * d)
    check(all(m["k"] == k and m["order"] == d + 1 - k for k, m in enumerate(c["G"])))
    return n, d, a, b, g


def onevar(n, d, a, b, g):
    # R and p. Here H_k(u,u,1)=(1-u^2)^k, and H_k(u,1,u)=0 for k>0.
    poly = [F(0)] * (2 * d + 1)
    poly[0] = 1 + 2 * b[1] + b[2]
    diag = 1 + b[0] + sum(a)
    p = gegen(n - 2, 2 * d)
    for i, v in enumerate(a, 1):
        s = v / sum(p[i])
        for j, q in enumerate(p[i]):
            if q:
                poly[j] += s * q
    weight = [1]
    for k, block in enumerate(g):
        c = gegen(n - 2 + 2 * k, d - k)
        for i, row in enumerate(block):
            for j, v in enumerate(row):
                s = v / (factorial(i) * factorial(j))
                if not k:
                    diag += s * sum(c[i]) * sum(c[j])
                    for h, q in enumerate(c[i]):
                        if q:
                            poly[h] += 2 * s * q * sum(c[j])
                if j <= i:
                    if i != j:
                        s *= 2
                    for h, q in enumerate(mul(mul(c[i], c[j]), weight)):
                        if q:
                            poly[h] += s * q
        weight = mul(weight, [1, 0, -1])
    return diag, [-s for s in poly]


def solve(H, v):
    """Exact elimination, checking strict positivity of each pivot."""
    M = [list(r) + [t] for r, t in zip(H, v)]
    m = len(v)
    for i in range(m):
        a = M[i][i]
        if a <= 0:
            raise ValueError("pivot")
        M[i] = [v / a for v in M[i]]
        for j in range(i + 1, m):
            if M[j][i]:
                x = M[j][i]
                M[j] = [p - x * q for p, q in zip(M[j], M[i])]
    y = [0] * m
    for i in reversed(range(m)):
        y[i] = M[i][m] - sum(M[i][j] * y[j] for j in range(i + 1, m))
    return y


def gquad(n, d, g):
    D = [comb(n + i - 3, i) for i in range(d + 1)]
    return [[x * D[i] * D[j] for j, x in enumerate(r)] for i, r in enumerate(g[0])]


def dot(x, y):
    check(len(x) == len(y))
    return sum(p * q for p, q in zip(x, y))


def tangent(n, d, a, g, N):
    """Affine lower bound on the contribution of G_0 and a."""
    M = gquad(n, d, g)
    k0 = 14
    tail = solve(
        [r[k0:] for r in M[k0:]],
        [-a[i - 1] / 2 - M[i][0] * N for i in range(k0, d + 1)],
    )
    x = [F(N)] + [F(0)] * (k0 - 1) + tail
    Mx = [dot(u, x) for u in M]
    grad = [2 * Mx[i] + a[i - 1] for i in range(1, d + 1)]
    check(min(grad) >= 0 and all(t == 0 for t in grad[k0 - 1 :]))
    val = dot(x, Mx) + dot(a[:d], x[1:])
    check(val > 404)
    return val


def threevar(n, d, b, g):
    """Return exact monomial coefficients of -b11-S with a common denominator."""
    h = [prod(range(n - 3, n - 3 + k)) for k in range(d + 1)]
    den = lcm(b[2].denominator, *(x.denominator for m in g for r in m for x in r))
    den *= factorial(d) ** 2 * h[d]
    z1, z2 = {}, {}
    for k in reversed(range(d + 1)):
        z = defaultdict(int)
        # Clenshaw recurrence with basis k! C_k, homogenized in t-uv.
        for (i, j, l), coeff in z1.items():
            v = (n - 3 + 2 * k) * coeff
            z[i, j, l + 1] += v
            z[i + 1, j + 1, l] -= v
        for (i, j, l), coeff in z2.items():
            v = (k + 1) * (n - 3 + k) * coeff
            z[i, j, l] -= v
            z[i + 2, j, l] += v
            z[i, j + 2, l] += v
            z[i + 2, j + 2, l] -= v
        c = gegen(n - 2 + 2 * k, d - k)
        for i, row in enumerate(g[k]):
            for j, x in enumerate(row):
                mult = x * den / (factorial(i) * factorial(j) * h[k])
                check(mult.denominator == 1)
                for r in range(i % 2, i + 1, 2):
                    v = c[i][r] * mult.numerator
                    for s in range(j % 2, j + 1, 2):
                        z[r, s, 0] += v * c[j][s]
        z1, z2 = z, z1
    check(all(max(ijk) <= d for ijk in z1))
    m = d + 1
    w = [
        -z1[i, j, k] - z1[i, k, j] - z1[j, k, i]
        for i in range(m)
        for j in range(m)
        for k in range(m)
    ]
    check((b[2] * den).denominator == 1)
    w[0] -= int(b[2] * 3 * den)
    return w, 3 * den


def bernstein(q, den, d, axes):
    """Exact tensor Bernstein conversion from [-1,1/2]^axes."""
    m = d + 1
    bins = [comb(d, i) for i in range(m)]
    scale = lcm(*bins)

    # Column k is the coefficient vector for (-1+3s/2)^k.
    def entry(i, k):
        return sum(
            (-1) ** (k - j)
            * comb(k, j)
            * 3**j
            * 2 ** (d - j)
            * comb(i, j)
            * (scale // bins[j])
            for j in range(min(i, k) + 1)
        )

    mat = [[entry(i, k) for k in range(m)] for i in range(m)]
    check(len(q) == m**axes)
    for _ in range(axes):
        # Convert the first axis and move it to the last position.
        stride = m ** (axes - 1)
        q = [
            dot(row, col)
            for j in range(stride)
            for col in (q[j::stride],)
            for row in mat
        ]
        den *= scale * 2**d
    return q, den


def half(q):
    left, right = [], []
    while q:
        left.append(q[0] << (len(q) - 1))
        right.append(q[-1] << (len(q) - 1))
        q = [x + y for x, y in pairwise(q)]
    return left, right[::-1]


def check_poly(poly):
    den = lcm(*(v.denominator for v in poly))
    q, _ = bernstein([int(v * den) for v in poly], den, len(poly) - 1, 1)
    todo = [q]
    while todo:
        q = todo.pop()
        if min(q) < 0:
            check(q[0] >= 0 and q[-1] >= 0)
            todo.extend(half(q))


def check_gram(q, den, d, delta, exe, same=False):
    ctrl = [
        ((a * delta.denominator - delta.numerator * den) << 72)
        // (den * delta.denominator)
        for a in q
    ]
    inp = str(d) + "\n" + " ".join(map(str, ctrl)) + "\n"
    subprocess.run([exe] + (["same"] if same else []), input=inp, text=True, check=True)


def verify(n, exe):
    N, alpha, beta, eta, scaled_R, scaled_L = TARGETS[n]
    n, d, a, b, g = read_data(n)
    check(min(a) >= 0)
    for k, H in enumerate(g):
        m = d + 1 - k
        check(len(H) == m and all(len(r) == m for r in H))
        check(H == [list(r) for r in zip(*H)])
        solve(H, [F(0)] * m)
    R, p = onevar(n, d, a, b, g)
    p[0] -= alpha
    check_poly(p)
    w, den = threevar(n, d, b, g)
    check(1 + b[0] + sum(a) - b[2] - F(sum(w), den) == R)
    ctrl, den = bernstein(w, den, d, 3)
    check_gram(ctrl, den, d, beta, exe)
    if eta:
        check_gram(ctrl, den, d, beta + eta, exe, True)
    e = tangent(n, d, a, g, N) if n == 42 else F(0)
    m = N - 1
    B = b[0] + 2 * m * b[1] + m * m * b[2]
    mono = m * (m - 1) - 3 * (m * m // 4)
    L = N + B + e + m * alpha + m * (m - 1) * beta + eta * mono
    check(L > R)
    check((R * 10**6) // 1 == scaled_R and (L * 10**6) // 1 == scaled_L)
    print(
        f"K_{n} <= {N - 1}: floor(10^6 R) = {scaled_R}, floor(10^6 L) = {scaled_L}",
        flush=True,
    )


def main():
    source = Path(__file__).resolve().with_name("gram_bound.cpp")
    with TemporaryDirectory() as folder:
        exe = str(Path(folder) / "gram")
        subprocess.run(
            ["c++", "-std=c++20", "-O3", "-Wall", "-Wextra", str(source), "-o", exe],
            check=True,
        )
        for n in TARGETS:
            verify(n, exe)


if __name__ == "__main__":
    main()
