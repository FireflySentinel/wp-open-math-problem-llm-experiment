"""Exact arithmetic for the renewal bound. Python 3, no third-party packages.

With no argument, read the fixed public coefficient enclosures into memory.
Alternatively pass the original upper-bound-exact/certificate directory.
The analytic input is Du, Sections 2–5, as specified in PROOF.md.
"""
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import json
import sys
from urllib.request import urlopen

SOURCE = ("https://raw.githubusercontent.com/math-optimization-problems/"
          "c10a-real-grothendieck-constant/ed68015ea7e61bdfcbac35adeb7af9b971d92245/"
          "upper-bound-exact/certificate/")


def check(condition, label):
    if not condition:
        raise ValueError(label)


def read(name):
    name = "c10a_v2_" + name + ".json"
    if len(sys.argv) == 2:
        with (Path(sys.argv[1]) / name).open() as f:
            return json.load(f)
    with urlopen(SOURCE + name) as f:
        return json.load(f)


def dyadic(s):
    mantissa, exponent = s.lower().split("p")
    left, _, right = mantissa.lstrip("+-").split("x")[1].partition(".")
    sign = -1 if mantissa.startswith("-") else 1
    return sign * int(left + right, 16) * Q(2) ** (int(exponent) - 4 * len(right))


def endpoints(source):
    data = read(source)["coefficients_hex"]
    check(len(data) == 1604, "degree")
    return [(dyadic(x), dyadic(y)) for x, y in data]


def old_coefficients():
    phys = read("physical")
    check(phys["Q"] == {"1": "-1"}, "Q")
    check(all(1 <= int(k) <= 181 and int(k) % 2 for k in phys["P"]), "P degrees")
    check(sum(abs(Q(x)) for x in phys["P"].values()) == 1, "P norm")
    hull = []
    for (a, b), (c, d) in zip(endpoints("eng1_p181"), endpoints("eng2_p181")):
        check(max(a, c) <= min(b, d), "interval overlap")
        hull.append((min(a, c), max(b, d)))
    check(all(x == y == 0 for x, y in hull[::2]), "parity")

    panels = read("tail")["intervals"]
    check([p["interval"] for p in panels] == list(range(2048)), "panels")
    def upper(p):
        b = p["fourth_derivative_upper"]
        return (int(b["m"]) + int(b["r"])) * Q(10) ** b["e"]
    c4 = Q(847012311, 1024)
    check(sum(upper(p) ** 2 for p in panels) <= 2048 * c4**2, "mean square")
    tail = Q(13376, 10**10)
    check(c4**2 < 14 * 1604**7 * tail**2, "midpoint tail")

    error = Q(2, 10**15)
    head = hull[1][0] - sum(max(abs(a), abs(b)) for a, b in hull[3::2]) - error
    check(head - tail >= G, "original signed bound")
    check(Q("0.882668") < hull[1][0] - error and
          hull[1][1] + error < Q("0.882669"), "linear coefficient")
    for j in range(1, 7):
        check(hull[2*j + 1][1] + error < -A[j], f"coefficient {2*j+1}")


def atan_interval(d):
    s = sum(Q((-1)**j, (2*j + 1) * d**(2*j+1)) for j in range(16))
    return s, s + Q(1, 33*d**33)


def arcsin_term(j):
    return Q(comb(2*j, j), (2*j+1)*4**j) * r**(2*j+1)


def continue_moment(j):
    # E[He_(2j)(X) d(X)] / (-3/(5 pi)), j >= 1
    n = 2*j-1
    return sum(Q((-1)**k * factorial(n), 2**k * factorial(k) * factorial(n-2*k))
               * Q(factorial(j-1-k), 5**(j-1-k)) for k in range(j))


def renewal():
    a, b = atan_interval(5)
    c, d = atan_interval(239)
    pil, piu = 16*a - 4*d, 16*b - 4*c
    check(Q("3.141592653589") < pil < piu < Q("3.141592653590"), "pi")
    lower_l = sum(arcsin_term(j) for j in range(96))
    upper_l = lower_l + arcsin_term(96)/(1-r*r)
    check(upper_l < Q("1.11977"), "L(1)")
    al, au = atan_interval(3)
    dl, du = 2*al/piu, 2*au/pil
    c0l, c0u = Q("0.0419564"), Q("0.0419565")
    check(c0l < dl**2 < du**2 < c0u, "C(0)")
    cl, cu = Q("0.1225329"), Q("0.1225330")
    check(cl < 2*lower_l/piu + 2*dl - 1 < 2*upper_l/pil + 2*du - 1 < cu, "C(1)")

    xl, xu = Q("0.88266"), Q("0.88267")
    check(xl*(1-p*c0l) < (1-p)*Q("0.882668") + p*r, "x lower")
    check(xu*(1-p*c0u) > (1-p)*Q("0.882669") + p*r, "x upper")
    h = [None, 13759, 5480, 2900, 1762, 1163, 400]
    overlap = Q(0)
    extra = Q(0)
    for j in range(1, 7):
        b = continue_moment(j)
        c_lo = 9*b*b/(25*piu*piu*factorial(2*j))
        check(arcsin_term(j) + xl*c_lo > Q(h[j], 10**5), f"input {2*j+1}")
        overlap += min((1-p)*A[j], p*Q(h[j], 10**5))
        if j in (1, 5):
            extra += min((1-p)*A[j]-p*arcsin_term(j), p*xl*c_lo)

    check(overlap == Q(1831494310442, 10**19), "overlap")
    contribution = p*(2*r-Q("1.11977")-2*xu*(cu-c0l)) + 2*overlap
    improvement = contribution - p*(1-cl)*Q("0.882669")
    check(improvement > Q(169, 10**9), "strict improvement over actual W(D)")
    w_lower = Q("0.8826341959")
    check((1-p)*G + contribution > (1-p*cl)*w_lower, "renewal")
    check(piu < 2*w_lower*Q("1.77966856"), "Grothendieck bound")
    check(2*extra-p*xu*(cu-2*c0l)-p*cu*(xu-w_lower) > Q(6, 10**9), "continuation")
    print("sum of cancellations >=", overlap)
    print("W(R) - W(D) > 169 / 10^9")
    print("W(R) - W((1-p)D + pL) > 6 / 10^9")
    print("W(R) > 0.8826341959")
    print("K_G(real) < 1.77966856")


G = Q(882634026899790, 10**15)
A = [Q(x, 10**12) for x in (0, 114760, 38780, 14170, 5030, 31602000, 720)]
r = Q(9, 10)
p = Q(834, 10**9)

if __name__ == "__main__":
    old_coefficients()
    renewal()
