"""Exact checks for the fixed data of the 128-dimensional construction (Section 11 of the paper).
Run with python3 -B verify_128.py."""

from itertools import combinations, permutations
from math import comb


def check(condition):
    if not condition:
        raise ArithmeticError("certificate disagrees with the stated data")


def product(a, b, polynomial):
    """Binary polynomial multiplication modulo the given monic polynomial."""
    q = 1 << (polynomial.bit_length() - 1)
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & q:
            a ^= polynomial
    return c


def field_tables(poly):
    q = 1 << (poly.bit_length() - 1)
    mul = [[product(x, y, poly) for y in range(q)] for x in range(q)]
    inv = [0] * q
    for x in range(1, q):
        z = 1
        for bit in bin(q - 2)[2:]:
            z = mul[z][z]
            if bit == "1":
                z = mul[z][x]
        check(mul[x][z] == 1)
        inv[x] = z
    return mul, inv


def check_octary_matrix():
    mul, inv = field_tables(0b1101)
    r = (1, 0, 2, 1, 2, 4, 1, 1)
    columns = [tuple(int(i == j) for i in range(8)) for j in range(8)]
    columns += [tuple(r[(i+j) % 8] for i in range(8)) for j in range(8)]
    count = 0
    # Each fixed seven-column restriction must have rank seven.
    for cols in combinations(columns, 7):
        basis = {}
        for v in cols:
            v = list(v)
            for i in range(8):
                if v[i] == 0:
                    continue
                if i not in basis:
                    scale = inv[v[i]]
                    basis[i] = [mul[scale][x] for x in v]
                    break
                scale = v[i]
                v = [x ^ mul[scale][y] for x, y in zip(v, basis[i])]
        check(len(basis) == 7)
        count += 1
    check(count == comb(16, 7))
    print("GF(8) matrix: all", count, "seven-column restrictions have rank 7")


def check_octads():
    mul, inv = field_tables(0b10000011)
    inf = -1
    tails = (
        (2, 5, 10, 35, 121), (2, 6, 12, 89, 123),
        (2, 8, 55, 97, 124), (2, 15, 30, 46, 117),
        (2, 22, 61, 74, 78), (2, 24, 80, 94, 100),
        (2, 27, 28, 40, 75), (2, 49, 57, 107, 120),
        (4, 15, 28, 45, 55), (4, 37, 67, 86, 88),
        (8, 14, 21, 33, 108),
    )

    # Determinant on the projective line: x denotes (x,1), infinity (1,0).
    def det(x, y):
        if x == inf or y == inf:
            return int(x != y)
        return x ^ y

    def normalize(x, a, b, c):
        # The unique projectivity sending (a,b,c) to (infinity,0,1).
        num = mul[det(x, b)][det(c, a)]
        den = mul[det(x, a)][det(c, b)]
        check(den != 0)
        return mul[num][inv[den]]

    normalized = set()
    for tail in tails:
        block = (inf, 0, 1) + tail
        for a, b, c in permutations(block, 3):
            rest = frozenset(normalize(x, a, b, c)
                             for x in block if x not in (a, b, c))
            check(len(rest) == 5 and not rest.intersection((inf, 0, 1)))
            normalized.add(rest)
    check(len(normalized) == 462)
    pairs = [pair for rest in normalized for pair in combinations(sorted(rest), 2)]
    check(len(pairs) == len(set(pairs)) == 4620)
    size = len(normalized) * comb(129, 3) // comb(8, 3)
    check(size * comb(8, 3) == len(normalized) * comb(129, 3))
    check(size == 2883408 and size * 121 == 129 * 2704592)
    print("Octads:", len(normalized), "normal forms,", len(pairs),
          "distinct pairs, 2704592 blocks after shortening")


def check_binary_codes():
    exponents = (1, 3, 5, 7, 9, 11, 13, 15, 19, 21, 23, 27)
    doubled = {a * 2**j % 127 for a in exponents for j in range(7)}
    check(len(doubled) == 84 and set(range(1, 29)) <= doubled)
    check({i for i in range(1, 127) if bin(i).count("1") <= 3} <= doubled)
    u = (0xA9, 0x9C, 0x87)
    v = (0xCC, 0xAA, 0xF0)
    for a, b, c in (u, v):
        check(all(bin(x).count("1") == 4 for x in
                  (a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c)))
    check([[bin(a & b).count("1") % 2 for b in v] for a in u] ==
          [[0, 1, 0], [1, 0, 0], [0, 0, 1]])
    print("Binary codes: exponent identities and eight-bit generator identities hold")


def check_count():
    counts = (2**43, 7 * 8**8 * 2**11, 30 * 14 * 8**5 * 2**7,
              140 * 2**17, 2704592 * 2**7, 4 * comb(128, 2))
    old = 2**43 + 512064 * 2**17 + 2704592 * 2**7 + 4 * comb(128, 2)
    check(old == 8863556495104)
    check(sum(counts) == 9038737368832)
    print("Layers:", counts)
    print("Total:", sum(counts), "increase over ERS:", sum(counts) - old)


if __name__ == "__main__":
    check_octary_matrix()
    check_octads()
    check_binary_codes()
    check_count()
