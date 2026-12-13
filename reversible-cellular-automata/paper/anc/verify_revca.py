"""Exact check of the matrices and local rules of the three-dimensional
reversible cellular automaton in "A three-dimensional reversible cellular
automaton that is not locally reversible".  Python standard library only;
all indices start at 0."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, lcm

SIGNS = tuple(product((-1, 1), repeat=2))
I = range(4)
PAIRS = tuple(product(I, repeat=2))
H = Q(1, 2**25)
DELTA = H * H
D = 1 - DELTA
ETA = Q(1, 128)
E = (1, 1, 0, 0)


def multiply(x, y):
    """Product in D with basis 1, i, j, k = ij, where i^2 = D (theta) and j^2 = -1."""
    a, b, c, f = x
    g, h, m, n = y
    return (a*g + D*b*h - c*m + D*f*n,
            a*h + b*g + c*n - f*m,
            a*m + c*g + D*(b*n - f*h),
            a*n + f*g + b*m - c*h)


def z(t, s):
    eps, nu = SIGNS[s]
    return (1, 1 + t*eps, t*nu, t*eps*nu)


def coords(t, x):
    a, b, c, f = x
    return tuple((a + (eps*(b-a) + nu*c + eps*nu*f)/t)*Q(1, 4)
                 for eps, nu in SIGNS)


A = tuple(z(H, s) for s in I)
B = tuple((1 - DELTA/2 + H*eps/2, 1 + H*eps/(2*D),
           -H*nu/2, H*eps*nu/(2*D)) for eps, nu in SIGNS)


def tr(m):
    return sum(r[i] for i, r in enumerate(m))


def transpose(m):
    return tuple(zip(*m))


def matmul(a, b):
    cols = transpose(b)
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in cols)
                 for row in a)


def tensor(a, b):
    return tuple(tuple(x*y for x in row for y in line)
                 for row in a for line in b)


def add(seq):
    return tuple(tuple(map(sum, zip(*rows))) for rows in zip(*seq))


def scale(k, m):
    return tuple(tuple(k*x for x in r) for r in m)


def as_int(k, m):
    def integer(x):
        assert x.denominator == 1
        return x.numerator
    return tuple(tuple(integer(k*x) for x in r) for r in m)


def eye(n):
    return tuple(tuple(int(i == j) for i in range(n)) for j in range(n))


def positive(m):
    return all(x > 0 for row in m for x in row)


def operator(t, a, b):
    return transpose(coords(t, multiply(multiply(a, z(t, s)), b)) for s in I)


def swap(t_in, t_out):
    # Right multiplication by Omega on D (x) D, from basis z(t_in) to basis z(t_out).
    terms = []
    for u, c in zip(eye(4), (Q(1, 2), 1/(2*D), Q(-1, 2), 1/(2*D))):
        r = transpose(coords(t_out, multiply(z(t_in, s), u)) for s in I)
        terms.append(scale(c, tensor(r, r)))
    return add(terms)


def entries(m):
    return (x for row in m for x in row)


K = {(s, t): operator(ETA, A[s], B[t]) for s, t in PAIRS}
N0 = {(s, t): operator(Q(1), A[s], B[t]) for s, t in PAIRS}
R = swap(ETA, Q(1))
RI = swap(Q(1), ETA)
L = lcm(*(x.denominator for m in (*K.values(), *N0.values(), R, RI)
          for x in entries(m)))
M = {p: as_int(L*L, m) for p, m in K.items()}
N = {p: as_int(L*L, m) for p, m in N0.items()}
U = as_int(L, R)
UI = as_int(L, RI)
K1 = {p: as_int(L, m) for p, m in K.items()}


@lru_cache(maxsize=256)
def V(s, t, u, v):
    return matmul(tensor(K1[s, t], K1[v, u]), UI)


COLUMN = add(tensor(N[s, u], N[u, s]) for s, u in PAIRS)
OUT = tuple(gcd(*row) for row in COLUMN)
IN = tuple(x // OUT[0] for x in COLUMN[0])
ALPHABET = tr(COLUMN)


def unrank(weights, index):
    """Concatenate the parts in order; return the part and the index inside it."""
    if index < 0:
        raise ValueError("negative index")
    for part, size in enumerate(weights):
        if index < size:
            return part, index
        index -= size
    raise ValueError("index out of range")


def split_path(a, b, start, end, index):
    mid, r = unrank((n*b[q][end] for q, n in enumerate(a[start])), index)
    i, j = divmod(r, b[mid][end])
    return mid, i, j


def join_path(a, b, start, end, mid, i, j):
    return (sum(a[start][q]*b[q][end] for q in range(mid))
            + i*b[mid][end] + j)


def letter(p, out_edge, in_edge):
    return sum(OUT[q]*IN[q] for q in range(p)) + out_edge*IN[p] + in_edge


def split_letter(n):
    p, val = unrank((a*b for a, b in zip(OUT, IN)), n)
    return p, *divmod(val, IN[p])


def col_size(s, u, p, q):
    return N[s, u][p//4][q//4]*N[u, s][p%4][q%4]


def encode(read):
    """Phi: read(x, y) gives the (X, Y) symbols at (x, y); return the letter of T at the origin."""
    @lru_cache(None)
    def cut(x, y):
        (s, h, n), (u, g, m) = read(x, y)
        (t, _, _), (v, _, _) = read(x+1, y)
        (_, h1, _), (_, g1, _) = read(x, y+1)
        p, p1 = 4*h + g, 4*h1 + g1
        idx = n*M[v, u][g][g1] + m
        mid, left, right = split_path(V(s, t, u, v), U, p, p1, idx)
        return mid, left, right, p, (s, t, u, v)

    def horizontal(x, y):
        q, _, r, _, _ = cut(x, y-1)
        q1, l, _, p, labels = cut(x, y)
        s, t, u, v = labels
        idx = join_path(U, V(*labels), q, q1, p, r, l)
        a, b = divmod(idx, N[v, t][q%4][q1%4])
        return (q//4, q1//4, a), (q%4, q1%4, b)

    def column(y):
        (s, _, _), (u, _, _) = read(0, y)
        p0, q0, a = horizontal(0, y)[0]
        p1, q1, b = horizontal(-1, y)[1]
        p, q = 4*p0 + p1, 4*q0 + q1
        idx = (sum(col_size(i, j, p, q) for i, j in PAIRS[:4*s+u])
               + a*N[u, s][p1][q1] + b)
        outgoing, incoming_next = divmod(idx, IN[q])
        return p, outgoing, incoming_next

    p, outgoing, _ = column(0)
    return letter(p, outgoing, column(-1)[2])


def decode(read):
    """Phi^{-1}: read(x, y) gives letters of T; return the (X, Y) symbols at the origin."""
    def column(x, y):
        p, outgoing, _ = split_letter(read(x, y))
        q, _, incoming_next = split_letter(read(x, y+1))
        idx = outgoing*IN[q] + incoming_next
        k, val = unrank((col_size(s, u, p, q) for s, u in PAIRS), idx)
        s, u = PAIRS[k]
        a, b = divmod(val, N[u, s][p%4][q%4])
        return s, u, (p//4, q//4, a), (p%4, q%4, b)

    def horizontal(y):
        s, u, (q0, q01, a), _ = column(0, y)
        t, v, _, (q1, q11, b) = column(1, y)
        q, qnext = 4*q0 + q1, 4*q01 + q11
        idx = a*N[v, t][q1][q11] + b
        p, r, l = split_path(U, V(s, t, u, v), q, qnext, idx)
        return p, r, l, qnext, (s, t, u, v)

    p, _, l, z, labels = horizontal(0)
    p1, r, _, _, _ = horizontal(1)
    s, t, u, v = labels
    idx = join_path(V(*labels), U, p, p1, z, l, r)
    n, m = divmod(idx, M[v, u][p%4][p1%4])
    return (s, p//4, n), (u, p%4, m)


def local_rule(read, inverse=False):
    """read(x, y, z) gives the input letter at relative position (x, y, z).
    Return the value of F (or of F^{-1} if inverse=True) at the origin."""
    delta_z = -1 if inverse else 1

    @lru_cache(None)
    def pair(x, y):
        first = decode(lambda i, j: read(x+i, y+j, 0))[0]
        second = decode(lambda i, j: read(x+i, y+j, delta_z))[1]
        return first, second

    return encode(pair)


def check_matrices():
    assert D > 0 and D.numerator % 9 == 3 and D.denominator % 3 != 0
    assert all(positive(m) for m in (*M.values(), *N.values(), U))
    assert matmul(U, UI) == scale(L*L, eye(16))
    assert matmul(UI, U) == scale(L*L, eye(16))
    for s, t, u, v in product(I, repeat=4):
        w = V(s, t, u, v)
        assert positive(w)
        assert matmul(w, U) == tensor(M[s, t], M[v, u])
        assert matmul(U, w) == tensor(N[s, u], N[v, t])
    for f in (M, N):
        diag = add(f[s, s] for s in I)
        assert tr(diag) == 8*L*L*(1+D)
        assert all(diag[x][y]*diag[0][0] == diag[x][0]*diag[0][y]
                   for x, y in PAIRS)
    assert COLUMN == tuple(tuple(a*b for b in IN) for a in OUT)
    assert ALPHABET == (8*L*L*(1+D))**2
    print("L =", L)
    print("|T| =", ALPHABET)
    print("Integrality, positivity, VU = M(x)M, UV = N(x)N and the rank-one column factorization hold.")


def check_rule():
    # A fixed periodic input containing the first and last letters and column boundaries.
    w, h, layers = 3, 5, 3
    cells = tuple(product(range(w), range(h), range(layers)))
    values = (0, ALPHABET-1, ALPHABET//3, ALPHABET//2, 1,
              letter(5, OUT[5]-1, IN[5]//2), letter(12, 0, 0))
    data = {pos: values[k % len(values)] for k, pos in enumerate(cells)}

    def transform(grid, inverse):
        return {(x, y, z): local_rule(
            lambda i, j, k: grid[(x+i) % w, (y+j) % h, (z+k) % layers],
            inverse=inverse) for x, y, z in cells}

    def pair_at(grid, x, y, z):
        return decode(lambda i, j: grid[(x+i) % w, (y+j) % h, z % layers])

    forward, backward = transform(data, False), transform(data, True)
    assert forward != data
    for x, y, z in cells:
        first, second = pair_at(data, x, y, z)
        assert pair_at(forward, x, y, z) == (first, pair_at(data, x, y, z+1)[1])
        assert pair_at(backward, x, y, z) == (first, pair_at(data, x, y, z-1)[1])
    assert transform(forward, True) == transform(backward, False) == data
    print("On the test configuration, F shifts the Y-components and F, F^{-1} are mutually inverse.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O: the checks use assert")
    check_matrices()
    check_rule()
