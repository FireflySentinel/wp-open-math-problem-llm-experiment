"""Construct the fixed Lander counterexample. Only the Python standard library is used."""
from itertools import product
from pathlib import Path

V = 9 * 8**3 * 32
F = range(8)
NONZERO = range(1, 8)


def dot(x, y):
    return (x & y).bit_count() & 1


def mul(x, y):
    """F_8 with basis 1, a, a^2 and a^3 = a+1, low bit first."""
    out = 0
    for _ in range(3):
        if y & 1:
            out ^= x
        y >>= 1
        x <<= 1
        if x & 8:
            x ^= 0b1011
    return out


def lift(cell):
    """The canonical lift of [u,b] in (Z/4)^3 into (Z/8)^3."""
    u, b = cell
    return tuple(((u >> j) & 1) + 2 * ((b >> j) & 1) for j in range(3))


def color(directions, side):
    """Three marks for the translated packets, then the fourth for the centre."""
    assert len(set(directions)) == 3 and 0 not in directions
    d = min(set(NONZERO) - set(directions))
    plane = {z for z in F if dot(z, d) == side}
    first, second, third = [{z for z in plane if dot(z, v)} for v in directions]
    a = min(first)
    b = min(second - {a})
    if third - {a, b}:
        c = min(third - {a, b})
    elif first != third:
        c, a = a, min(first - third)
    else:
        c, b = b, min(second - third)
    return a, b, c, min(plane - {a, b, c})


def first_rows():
    """For each distinguished j and nonzero c, give the three endpoint pairs."""
    for c in NONZERO:
        yield 0, c, (0, c), [(mul(c, d), mul(mul(c, d), y), mul(c, d))
                              for d, y in zip((1, 2, 4), (2, 4, 6))]
    # Each record (w,y,v) denotes [w,y], [w,y+v]. For fixed pair,
    # w -> w+v permutes F_8^*, so each c gets one record of each kind.
    targets = {c: [] for c in NONZERO}
    for p, q in ((2, 4), (3, 6), (5, 7)):
        for w in NONZERO:
            v = mul(w, p ^ q)
            targets[w ^ v].append((w, mul(w, p), v))
    for j in (1, 2):
        for c in NONZERO:
            yield j, c, (c, 0 if j == 1 else c), targets[c]


def construct():
    doubled = [0] * V
    used = set()
    cells = {}

    def packet(label, entries):
        """Each entry is (C9 index, lift, coefficient) for one A-character."""
        tau, s = label
        assert label not in used and label in all_labels
        used.add(label)
        for r, g, coefficient in entries:
            # Record the actual sign at the canonical representative.
            key = (r,) + tuple(z & 3 for z in g)
            high = sum(((z >> 2) & 1) << j for j, z in enumerate(g))
            cells.setdefault(key, []).append((tau * 32 + s,
                                              coefficient * (-1)**dot(tau, high)))
            for h, y in product(F, range(32)):
                x0, x1, x2 = ((z + 4 * ((h >> j) & 1)) % 8 for j, z in enumerate(g))
                index = (((8 * r + x0) * 8 + x1) * 8 + x2) * 32 + y
                doubled[index] += coefficient * (-1)**(dot(tau, h) ^ dot(s, y))

    def local(i, j, cell, label):
        packet(label, [(i + 3 * l, lift(cell), 1 if l == j else -2)
                       for l in range(3)])

    def translated(i, j, cell, label, edge):
        w, y, v = edge
        assert cell[0] ^ w == v and dot(label[0], v) == 1
        g, end = lift(cell), lift((w, y))
        other = tuple((3 * e - 2 * d) % 8 for d, e in zip(g, end))
        assert tuple(x & 3 for x in other) == lift((w, y ^ v))
        r = i + 3 * j
        packet(label, [(r, g, -1), (r, end, 2), (r, other, 2)])

    all_labels = set(product(F, range(32)))
    for s in F:
        i = s >> 2
        sign = -1 if s % 4 == 3 else 1
        packet((0, s), [(i + 3*j, (0, 0, 0), sign) for j in range(3)]
               + [(2 + 3*j, lift((0, s)), (-2, 1, 1)[j]) for j in range(3)])

    for j, c, cell, edges in first_rows():
        s = 10 + 7 * j + c
        for i in (0, 1):
            marks = color([v for w, y, v in edges], i)
            local(i, j, cell, (marks[3], s))
            for tau, edge in zip(marks[:3], edges):
                translated(i, j, cell, (tau, s), edge)

    # Row 2. Match each group of four requests along the same direction
    # with the four canonically oriented edges of that fibre.
    requests = {(j, w): [] for j in range(3) for w in range(1, 8) if w != 4}

    def request(j, cell, label, v):
        requests[j, cell[0] ^ v].append((cell, label))

    for b in F:
        cell = (4, b)
        if b < 2:
            centre = (4, b * 4)
            marks = [(4, b * 4 + k) for k in (1, 2, 3)]
            directions = (5, 6, 7)
        else:
            h, p = divmod(b - 2, 2)
            centre = (4*p, 8 + h)
            marks = [(4*p + k, 8 + h) for k in (1, 2, 3)]
            directions = (6, 5, 7) if p == 1 and h < 2 else (1, 3, 2)
        local(2, 0, cell, centre)
        for label, v in zip(marks, directions):
            request(0, cell, label, v)

    for eps in (0, 1):
        j = 1 + eps
        for s in F:
            r, t = s & 1, (s >> 1) & 1
            u = (s & 6) + eps
            cell = (0, s)
            request(j, cell, (1 + 4*eps, s), 1 + 2*t)
            request(j, cell, (2 + 4*(eps ^ r), u), (6, 5)[eps ^ r])
            request(j, cell, (3 + 4*r, u), (2, 7)[r])

    for (j, w), records in requests.items():
        assert len(records) == 4
        v = records[0][0][0] ^ w
        starts = [y for y in F if y < (y ^ v)]
        for (cell, label), y in zip(records, starts):
            translated(2, j, cell, label, (w, y, v))

    assert used == all_labels
    assert len(cells) == 9 * 64
    for items in cells.values():
        if len(items) == 1:
            assert abs(items[0][1]) == 2
        else:
            (a, p), (b, q), (c, r), (d, t) = items
            assert a ^ b ^ c ^ d == 0 and p * q * r * t == -1
    assert set(doubled) == {-2, 2} and sum(doubled) == 768
    return [i for i, value in enumerate(doubled) if value == -2]


if __name__ == "__main__":
    points = construct()
    assert len(points) == 73536
    Path(__file__).with_name("D.txt").write_text("".join(f"{i}\n" for i in points))
    print(f"|G| = {V}, |D| = {len(points)}")
