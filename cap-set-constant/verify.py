#!/usr/bin/env python3
"""Finite computations for the fixed construction of PROOF.md. Python standard library only."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import comb, prod


# Wu v4: table outgoing of versions/v4/FlagTable.lean in deletfsi/cap-set-growth-constant
# at commit 39a732e. The five blocks are read in mixed radix, least significant first.
MASKS = (
  1, 10, 2, 2, 48, 80, 2, 2, 48, 80, 1, 16, 16, 16, 128, 256, 16, 128, 16, 0,
  1, 10, 16, 128, 1, 2, 16, 2, 256, 0, 1, 16, 1, 16, 2, 256, 1, 128, 16, 0,
  4, 12, 128, 0, 128, 0, 128, 0, 0, 0, 1, 10, 2, 2, 96, 2, 2, 32, 80, 0,
  1, 6, 0, 0, 256, 0, 256, 0, 0, 0, 1, 16, 2, 0, 1, 0, 2, 0, 0, 0,
  1, 6, 256, 0, 256, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 10, 2, 2, 48, 32, 2, 2, 128, 0, 1, 10, 16, 0, 2, 0, 2, 0, 0, 0,
  1, 16, 1, 0, 16, 0, 16, 0, 0, 0, 1, 10, 2, 0, 2, 0, 16, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 48, 0, 1, 0, 96, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
)
WIDTH = (1, 2, 2, 1, 1)
SIZE = (0, 1, 1, 1, 2)   # digits 0,1,2,3,4: zero space, the three lines, the whole plane
ETA = F(10661655, 33554432)
B = F(320731, 10**6)


def rises(p):
    """Raise the dimension by one in a single block. Yields mask bit, block, new profile."""
    for j, start in enumerate((0, 1, 4, 7, 8)):
        if SIZE[p[j]] == WIDTH[j]:
            continue
        choices = (4,) if p[j] else ((1,) if WIDTH[j] == 1 else (1, 2, 3))
        for offset, entry in enumerate(choices):
            yield start + offset, j, p[:j] + (entry,) + p[j+1:]


def rank(p):
    return sum(SIZE[x] for x in p)


def check_flags():
    profiles = [tuple(t // m % n for m, n in zip((1, 2, 10, 50, 100), (2, 5, 5, 2, 2)))
                for t in range(200)]
    assert len(MASKS) == len(set(profiles)) == 200
    forward, reverse = defaultdict(list), defaultdict(list)
    mass = 0
    for p, mask in zip(profiles, MASKS):
        r = rank(p)
        free = [w - SIZE[x] for w, x in zip(WIDTH, p)]
        shear = sum(SIZE[x] * sum(free[j+1:]) for j, x in enumerate(p))
        for bit, j, q in rises(p):
            if mask & (1 << bit):
                mask -= 1 << bit
                assert r <= 3
                forward[p].append((j, q))
                reverse[q].append((j, p))
                mass += 2**(shear + r + sum(free[j+1:])) * prod(8 - 2**i for i in range(r))
        assert not mask
    for side in (forward, reverse):
        for choices in side.values():
            assert len(choices) <= 2 and len({j for j, _ in choices}) == 1
    assert sum(map(len, forward.values())) == 114
    assert mass == 90979456 and F(mass, 2**28)*F(15, 16) == ETA

    # The directed graph on all one-dimensional extensions of each common profile.
    for p in profiles:
        if rank(p) > 2:
            continue
        nxt = {x: j for _, j, x in rises(p)}
        adj = {x: set() for x in nxt}
        for x, i in nxt.items():
            for y, j in nxt.items():
                if x != y:
                    join = x[:j] + (4 if i == j else y[j],) + x[j+1:]
                    if (j, join) in forward.get(x, ()):
                        adj[x].add(y)
        for x in nxt:
            for y in adj[x]:
                if x in adj[y]:
                    assert nxt[x] == nxt[y]
                assert all(x not in adj[z] for z in adj[y])

    # The fourteen affine planes of F_2^3.
    planes = [tuple(i for i in range(8) if (i & a).bit_count() % 2 == c)
              for a in range(1, 8) for c in range(2)]
    assert all(len(p) == 4 for p in planes)
    assert all(len(set(p) & set(q)) <= 2 for p, q in combinations(planes, 2))
    area = sum(F(1, 2**(sum(p)-6)) for p in planes)
    assert area == F(72785, 65536)
    uniform = prod(1 - F(1, 2**i) for i in range(1, 33)) * (1 - F(1, 2**32))
    excluded = F(2 * sum(comb(131, i) for i in range(5)), 2**131)
    assert uniform * area * (1 - excluded) > B
    print("binary table and pivot code pass; one-zero rate", ETA, "no-zero rate lower bound", B)


# Lu, Appendix B, Table 4. Three hexadecimal integers per row.
SEED = """0    6c36000     4e000009c000000001b0          27000004e0000001b0
1    1008180     1000000200000000040           8000001000000040
2    201030      1000000200000000008           8000001000000008
3    100920      1000000200000000004           8000001000000004
4    40244       105800020b0000000001          b0080016010000000001
5    4020c       80c80010190000000001          190400032080000000001
6    80490       1000000200000000002           8000001000000002
7    40242       20980004130000000001          130100026020000000001
8    4020a       100d000201a0000000001         1a0800034100000000001"""


def third(a, b):
    """The unique third point -a-b of the line through a and b in F_3^7."""
    result = 0
    for j in range(7):
        result += ((-a-b) % 3) * 3**j
        a //= 3
        b //= 3
    return result


def lines(points):
    return [(x, y, z) for x, y in combinations(sorted(points), 2)
            if y < (z := third(x, y)) and z in points]


def degrees(triples):
    return Counter(v for t in triples for v in t)


def split(points, zero, start):
    """Outside the given zero class, lines with no zero point propagate equal signs and
    lines through a zero point propagate opposite signs."""
    graph = defaultdict(list)
    triples = lines(points)
    assert zero <= points
    for t in triples:
        ends = set(t) - zero
        assert len(ends) != 1
        for i, j in combinations(ends, 2):
            sign = 1 if len(ends) == 3 else -1
            graph[i].append((j, sign))
            graph[j].append((i, sign))
    labels = dict.fromkeys(zero, 0)
    for i in start + sorted(points):
        if i in labels:
            continue
        labels[i] = 1
        stack = [i]
        while stack:
            x = stack.pop()
            for y, sign in graph[x]:
                if y not in labels:
                    labels[y] = sign * labels[x]
                    stack.append(y)
                assert labels[y] == sign * labels[x]
    assert set(labels) == points
    assert all(sum(labels[x] for x in t) % 3 == 0 for t in triples)
    return [{x for x in points if labels[x] == s} for s in (1, -1)]


def check_alphabets():
    T = set()
    for line in SEED.splitlines():
        j, *blocks = line.split()
        for i, token in enumerate(blocks):
            T.update(243*int(j) + 81*i + k for k in range(81) if int(token, 16) >> k & 1)
    U = set(range(3**7)) - {third(a, b) for a, b in combinations_with_replacement(T, 2)}
    E = {9, 18, 81, 162}
    C = {247, 494, 733, 973, 975, 980, 1222, 1466, 1706, 1946, 1948, 1950}
    M = T | E | C | {4, 972, 1952, 8, 976, 1944}
    assert (len(T), len(U), len(M)) == (160, 200, 182) and not U & M
    assert all(third(a, b) not in U for a, b in combinations_with_replacement(M, 2))

    d = degrees(lines(U))
    active = set(d)
    zero = {x for x, v in d.items() if v == 10}
    plus, minus = split(active, zero, [])
    assert (len(U-active), len(plus), len(minus), len(zero)) == (64, 64, 64, 8)
    assert not (lines(zero) or lines(plus) or lines(minus))

    assert lines(C | E) == lines(C)
    phi = {x: (x // 3 + x // 729) % 3 for x in C}
    assert Counter(phi.values()) == {0: 4, 1: 4, 2: 4}
    assert all({phi[x] for x in t} == {0, 1, 2} for t in lines(C))
    plus, minus = split(M, C | E, [4])
    for side, center, start in ((plus, 1952, 972), (minus, 976, 1944)):
        active = set(degrees(lines(side)))
        assert (len(side), len(active)) == (83, 59)
        for child in split(active, {center}, [start]):
            d = degrees(lines(child))
            assert len(child) == 29 and Counter(d.values()) == {11: 1, 1: 22}
    print("seven-dimensional alphabets and colourings pass; sizes of M and U", len(M), len(U))


# Atoms by the six regular classes and the special class. Bit 0 is the lowest bit.
CLASSES = ((18,), (46, 78, 198, 170, 226), (156, 116, 180, 120, 216),
           (39, 135, 75, 139, 99), (29, 85, 57, 177, 209),
           (109, 173, 205, 229, 233), (236,))
TYPE = {r: k for k, group in enumerate(CLASSES) for r in group}
HEAD = ((2, 2, -4, 3, -3, -3), (13, 8, 1, 1, -6, -1))


def atom(r, second):
    i, j, h = r & 1, 1 - ((r >> 1) & 1), 1 - ((r >> 4) & 1)
    P, Q = 3*(i+j)-2, abs(i-j)-2*h*(i+j-1)
    if second:
        return 1-j, 1-i, h, (3*Q, 4*P)
    return i, j, h, (4*P - 2*(i-j), 3*Q - 4*(i-j))


def check_atoms():
    assert len(TYPE) == len({r >> 2 for r in TYPE}) == 27
    for t in combinations_with_replacement(TYPE, 3):
        a, b, c = t
        two = ((a & b) | (b & c) | (a & c)) & ~(a & b & c)
        if two & 252:
            continue
        for second in (False, True):
            data = [atom(r, second) for r in t]
            s, d = (sum(v[j] for v in data) for j in (0, 1))
            assert a == c or s == 2 or d == 1
            if s == d and s in (1, 2):
                assert 236 not in t
                assert sum(v[3][s-1] for v in data) <= 0
                if not second:
                    assert sum(HEAD[s-1][TYPE[r]] for r in t) >= 1
    print("endpoint identities for the 27 atoms pass")


def weight_matrix(x, o, test):
    """Product of 28 2x2 matrices of Laurent polynomials, closed up at the first and last ports.
    test None counts all closed walks; test 0 or 1 counts the regular closed walks failing that test.
    """
    coeff = {(p, p, -1, 0): 1 for p in (0, 1)}
    for t in range(28):
        transitions = [defaultdict(int), defaultdict(int)]
        for r, k in TYPE.items():
            if test is not None and k == 6:
                continue
            i, j, h, scores = atom(r, t >= 14)
            shift = 0 if test is None else scores[test] - (HEAD[test][k] if t == 0 else 0)
            marked = (r & (204 if t == 27 else 236)).bit_count()
            ordinary = 5 - int(t == 27) - marked
            factor = x**marked * o**ordinary * (1 if t == 0 else 1+h)
            endpoint = h if t == 0 else ((r >> 5) & 1 if t == 27 else -1)
            transitions[i][j, endpoint, shift] += factor
        new = defaultdict(int)
        for (start, pos, top, score), v in coeff.items():
            for (j, edge, delta), w in transitions[pos].items():
                if t == 27 and j != start:
                    continue
                key = (start, edge if t == 27 else j, edge if t == 0 else top, score + delta)
                new[key] += v*w
        coeff = new
    result = [0]*4
    for (_, bottom, top, score), val in coeff.items():
        if test is None or score < 0:
            result[2*top + bottom] += val
    return result


# Each row: z, target, s, v, p, q, X, O. The last six columns are integers, read with the
# denominators used in prove_bound.
DATA = (
    ("2", "2.229", 10035460262314, 10013881008206, 10057690398289, 10048787153601,
     16139369675, 19262447556),
    ("2.229", "2.229709", 10039863924292, 10015593062833, 10070672748188, 10054853775003,
     16166047314, 19270212832),
    ("2.229709", "2.229710563", 10039876846115, 10015598085901, 10070711124520, 10054871577980,
     16166126071, 19270235619),
)


def rate_test(z, x, b, rate):
    c = 131
    a = z * ETA*b*x / 3
    w = z * c*B / (3*b*x)
    # Rounding up keeps the final comparison short. It can only make the test stricter.
    u = rate**b / a
    grid = 10**22
    high = F(-(-u.numerator * grid // u.denominator), grid)
    assert high >= u > 0 and high**(c*c-1) < a*w**c


def prove_bound():
    last = F(2)
    for seed, claim, si, vi, pi, qi, X, O in DATA:
        z, target = F(seed), F(claim)
        assert z == last and target > z
        s, v, p, q = [F(n, 10**13) for n in (si, vi, pi, qi)]
        D = 12 + 44*s
        N = 48 + 2*D*v
        rate_test(z, F(1, 22), 249, s)
        rate_test(z, 1/D, 637, v)
        rate_test(z, (4 + 4*z)/N, 141, p)
        rate_test(z, F(1, 16), 181, q)
        assert 0 < F(X, 10**8) < N*p and 0 < F(O, 10**8) < 64 + 128*q

        total, loss1, loss2 = [weight_matrix(X, O, j) for j in (None, 0, 1)]
        lower = [a-u-v for a, u, v in zip(total, loss1, loss2)]
        assert min(lower) > 0
        power = target**1000 * (10**8)**139
        scale = 10**12
        a, b, c, d = [v*scale*power.denominator//power.numerator for v in lower]
        assert min(a, b, c, d) > 0 and (scale-a)*(scale-d) < b*c
        print(seed, "→", claim, "matrix lower bound times 10^12", (a, b, c, d))
        last = target
    assert last == F(2229710563, 10**9)
    print("pass: C_4 >", DATA[-1][1])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Python assertions must be enabled.")
    check_flags()
    check_alphabets()
    check_atoms()
    prove_bound()
