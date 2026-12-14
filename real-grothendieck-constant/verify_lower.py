"""Two sign-game bounds for the real Grothendieck constant, using python-flint.

Use verify_fibres.py for the derivation of scalar bounds from the cited
integer inequalities. All matrices, angular estimates and interval maxima
are checked here. For a local run supply the HJM checkout root directory.
"""
import json
import sys
from fractions import Fraction as F
from math import factorial as fact
from pathlib import Path
from urllib.request import urlopen

from flint import arb, arb_mat, ctx

HJM = ("https://raw.githubusercontent.com/christophsjones/RealGrothendieck/"
       "7ab01d11acbed7dbc729486f0db0294dae082d00/")

# Columns: 10^4 x_i, 10^7 scale, 10^12 e1, 10^12 e2, 10^18 C_i/scale,
# and the cited upper bound on the finite integer polynomial. The other
# repair terms are e0 = e3 = 5010 / 10^12. Indices start at zero.
RECORDS = {
     0: (1250, 10014391,     5010,  14217899,   27662405009281162,   473426329538),
     1: (3750, 10012991,     5010,   7612789,  325599857307664950,  5724345470157),
     2: (6250, 10007391, 23202923,  51435058,  678658276707014605, 11938992126601),
     3: (7750, 10003191,     5010,  23074091,  844134847985377667, 14849669359325),
     4: (8250, 10003191,     5010,      5010,  890081387747460371, 15658098888292),
     6: (8575, 10001791,     5010,  29780666,  917022055956965015, 16132183661364),
     9: (8725, 10001791,     5010,  18374081,  940834907686181646, 16551140648458),
    12: (8875, 10001791, 10249366,  11907897,  960905527855111050, 16904270904928),
    15: (9025, 10001791, 10020662,   7369697,  974282905514785433, 17139668754781),
    19: (9225, 10001791,  4570089,   2878665,  987467053977384366, 17371626297441),
    20: (9275, 10001791,  1978119,   1902028,  990445700664643845, 17424026916668),
    23: (9425, 10001791,     5010,      5010,  998475838739379448, 17565299622850),
    26: (9575, 10001791,     5010,      5010, 1006516660464129163, 17706756227993),
    30: (9775, 10001791,     5010,      5010, 1017597070755571044, 17901679358754),
    32: (9875, 10001791,     5010,      5010, 1022469054616748332, 17987383586474),
    34: (9975,  9987791, 12547522, 452233487, 1031731531213213857, 18150342869679),
}
# alpha, beta, xi in units of 1 / 100000, followed by the norm bound.
DECIMALS = {"heat": F("1.77325029862512"), "four": F("1.77324715340998")}
GAMES = {"heat": (75, 90, 20, F("0.563936180230925")),
         "four": (50, 61, 0, F("0.563937180486648"))}

Q = (1000000000, -655465880, -158142384, 48915490, 86232165,
     76594207, 70949425, -6019394, -58133774, -38818227, 15929423)


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def A(x):
    return arb(str(F(x)))


def read(name, root=None):
    if root is not None:
        return (Path(root)/name).read_bytes()
    with urlopen(HJM+name) as stream:
        return stream.read()


def inputs(root=None):
    return json.loads(read("data/lower_rows.json", root), parse_float=str)["rows"]


def power(n):
    # Vector of coefficients of s^n in psi_(2j + n%2).
    ans = [arb(0)]*11
    for k in range(n//2+1):
        j = n-2*k
        ans[j//2] = A(F(fact(n), 2**k*fact(k)))/arb(fact(j)).sqrt()
    return ans


def crossing_matrix():
    gram = arb_mat([[fact(i+j) for j in range(10)] for i in range(10)])
    cols = arb_mat([[b/(2**j*j) for b in power(2*j)] for j in range(1, 11)])
    return cols.transpose()*gram.solve(cols)


def angular(cap):
    n = cap["N"]
    w = list(map(F, cap["weights"]))
    check(w[0] >= sum(max(0, -z) for z in w[1:]), "angular tail")
    v = [(-1)**i*z for i, z in enumerate(w)]
    total, m = sum(v), min(v)
    if n == 7:
        a, b, c = v
        check(a >= b >= c, "ordered weights")
        lower3 = min(2*c+a, c+2*b)
        upper = max(0, total, 2*total-m, 3*total-lower3)
    else:
        check(n == 9, "circle")
        a, b, c, d = v
        lower4 = min(3*b+c+2*d, a+b+d+3*m, 2*a+4*m)
        upper = max(0, total, 2*total-m, 3*total-3*m, 4*total-lower4)
    return -total + F(4, n)*upper


def positive(mat, label):
    # LDL^T on the lower triangle. Symmetry follows from the construction.
    m = mat.tolist()
    for j in range(len(m)):
        check(m[j][j] > 0, (label, j))
        for i in range(j+1, len(m)):
            z = m[i][j]/m[j][j]
            for k in range(j+1, i+1):
                m[i][k] -= z*m[k][j]


def quad(left, mat, right):
    return (left*mat*right.transpose())[0, 0]


def row_bound(idx, row, method, W):
    sigma = (2/arb.pi()).sqrt()
    alpha, beta, xi = (A(F(n, 100000)) for n in GAMES[method][:3])
    heat = method == "heat"
    centre, scale, e1, e2, ceiling, _ = RECORDS[idx]
    mid = A(F(centre, 10000))
    sc = A(F(scale, 10**7))
    check(sc > 0 and row["index"] == idx, "scaling")
    e = [F(v, 10**12) for v in (5010, e1, e2, 5010)]
    check(len(e) == 4 and min(e) >= 0, "nonnegative repairs")
    d = A(max(F(0), max(e)-e[1], sum(e)/2-2*e[1]))
    C = sc*A(F(ceiling, 10**18))
    budget = sc*A(sum(angular(cap) for cap in row["angular"]))
    angles = [(sc*A(w), (arb.pi()*j/cap["N"]).cos()) for cap in row["angular"]
              for j, w in enumerate(cap["weights"], 1)]
    G = {m: sum(w*c**m for w, c in angles) for m in range(1, 22, 2)}
    matrices = []
    for name in ("H0", "H1", "K0", "K1"):
        v = row[name]
        check(len(v) == 11 and all(len(t) == 11 for t in v), "size")
        check(all(F(v[j][k]) == F(v[k][j]) for j in range(11) for k in range(j)),
              "symmetric")
        mat = arb_mat([list(map(A, t)) for t in v])*sc
        positive(mat, (idx, name))
        matrices.append(mat)

    def block(side, r):
        p = 1-r%2
        slot = 2*side+p
        M = arb_mat(matrices[slot].tolist())
        for j in range(11):
            m = 2*j+p+r
            M[j, j] += A(e[slot])
            if m > 21 or (side == 0 and m == 1):
                continue
            M[j, j] += G[m] - (1-2*side)*A(F(Q[m//2], 10**9))
            if side == 0:
                if m == 3 and r == 0:
                    M[j, j] += alpha
                if m == 7:
                    M[j, j] -= xi
            elif idx >= 3:
                if m == 3 and r < 3:
                    M[j, j] -= alpha
                if m == 7 and r == 3:
                    M[j, j] += xi
        if side == 0 and r == 1:
            M = arb_mat([v[1:] for v in M.tolist()[1:]])
        return M

    gamma = arb(0)
    if idx < 3:
        d += alpha
    else:
        J = block(1, 3)
        if not heat:
            J += (9*alpha/10)*W
        positive(J, (idx, "third transverse degree"))
        gamma = alpha - 1/J.inv()[0, 0]
        check(gamma > 0, "positive price")
        if not heat:
            check(gamma >= 9*alpha/10, "crossing price")
    for side in (0, 1):
        for r in range(1, 22):
            if idx >= 3 and side == 1 and r == 3:
                continue
            M = block(side, r)
            if heat and side == 0 and r == 6:
                M[0, 0] += gamma/3
            positive(M, (idx, side, r))

    kh = block(1, 0)
    mh = block(0, 0)
    h = arb_mat([v[1:] for v in mh.tolist()[1:]])
    positive(kh, (idx, "mean k"))
    positive(h, (idx, "mean h"))
    inv = h.inv()
    g = arb_mat([mh.tolist()[0][1:]])
    lh, lk = [arb_mat([list(map(A, row[z]))])*sc for z in ("ell_h", "ell_k")]
    u = arb_mat([lh.tolist()[0][1:]])
    a = C + budget + A(e[1]) + quad(u, inv, u) + quad(lk, kh.inv(), lk)
    b = sigma*(2*lh[0, 0]-2*quad(u, inv, g)-sc*A(row["t"]))
    c = sigma**2*(1+beta-G[1]-mh[0, 0]+quad(g, inv, g))
    prob = (-mid.log()).sqrt().erf()
    slope = -sigma/(-2*mid.log()).sqrt()
    a += d*(prob-mid*slope)
    b += d*slope
    if heat:
        a += gamma*(prob**2-2*mid*prob*slope)
        b += gamma*2*prob*slope
    else:
        a += 2*gamma*sigma**2
        b -= 2*gamma*sigma**2

    check(c > 0, "row convexity")
    # Keep the exact square in the common ten-dimensional mean.
    return mid, (a, b, c), inv, inv*u.transpose(), -sigma*(inv*g.transpose())


def value(q, x):
    return q[0]+x*(q[1]+x*q[2])


def bridge(first, second):
    x, q, R, q0, q1 = first
    y, p, T, p0, p1 = second
    check(y > x, "ordered centres")
    width = y-x

    def difference(z):
        return (q0-p0)+z*(q1-p1)

    v = (R+T).solve(2*difference((x+y)/2))

    def loss(z, mat):
        return (v.transpose()*(2*difference(z)-mat*v))[0, 0]

    b0 = value(q, x)
    b3 = value(p, y)
    b1 = b0 + (value(p, x)-b0 + width*(q[1]+2*x*q[2])-loss(x, T))/3
    b2 = b3 - (b3-value(q, y) + width*(p[1]+2*y*p[2])+loss(y, R))/3
    # Cubic in the Bernstein basis. Its derivative divided by 3 is
    # c + b*t + a*t^2. Only a maximum with negative second derivative
    # can improve on the endpoints.
    a, b, c = b3-3*b2+3*b1-b0, 2*(b2-2*b1+b0), b1-b0
    disc = b*b-4*a*c
    check((a < 0 or a > 0) and (disc < 0 or disc > 0), "nondegenerate cubic")
    out = [b0, b3]
    if disc > 0:
        t = (-b-disc.sqrt())/(2*a)
        check(t < 0 or t > 1 or (t > 0 and t < 1), "critical point")
        if t > 0 and t < 1:
            out.append(b0+t*(3*c+t*(3*b/2+t*a)))
    return out


def verify(paths=(), only=None):
    ctx.prec = 320
    rows = inputs(*paths)
    for method, (_, beta, _, bound) in GAMES.items():
        if only is not None and method != only:
            continue
        W = crossing_matrix() if method == "four" else None
        vals, prev = [], None
        for idx in RECORDS:
            current = row_bound(idx, rows[idx], method, W)
            if prev is None:
                vals.append(value(current[1], arb(0)))
            else:
                vals.extend(bridge(prev, current))
            prev = current
        vals.append(value(prev[1], arb(1)))
        worst = F(0)
        for numerator in vals:
            z = numerator/(1+A(F(beta, 100000)))
            check(z < A(bound), (method, z))
            n, e = z.upper().man_exp()
            worst = max(worst, F(int(n))*F(2)**int(e))
        check(worst < bound < F("0.56394851756937"), "final comparison")
        check(1/bound > DECIMALS[method], "decimal lower bound")
        print(method, "norm bounded above by", A(worst).str(24),
              "K_G(real) >", str(1/bound), ">", A(DECIMALS[method]).str(18))


if __name__ == "__main__":
    args = sys.argv[1:]
    which = args.pop(0)[2:] if args and args[0] in ("--heat", "--four") else None
    verify(args, which)
