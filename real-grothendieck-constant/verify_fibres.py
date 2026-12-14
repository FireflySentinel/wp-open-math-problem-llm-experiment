"""Independent check of the continuous one-variable input to verify_lower.py.

The cited integer upper bounds are used as lemmas. All other inputs are
data from the specified HJM revision. Supply the HJM checkout root directory
for a wholly local run.
"""
import runpy
import struct
import sys
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

from flint import arb, arb_mat, ctx, fmpz_mat

main = runpy.run_path(str(Path(__file__).with_name("verify_lower.py")))
A, check = main["A"], main["check"]
ctx.prec = 384
rt = [arb(i).sqrt() for i in range(23)]
Z = arb(0)


def ceiling(value, bits):
    n, e = value.upper().man_exp()
    y = F(int(n)) * F(2)**(int(e)+bits)
    return F(-(-y.numerator//y.denominator), 1 << bits)


@lru_cache(None)
def point(t):
    """Gaussian CDF, density and normalized Hermites."""
    if t is None:
        return Z, Z, [Z]*22
    x = A(t)
    phi = (-x*x/2).exp()/(2*arb.pi()).sqrt()
    h = [arb(1), x]
    for j in range(1, 21):
        h.append((x*h[j]-rt[j]*h[j-1])/rt[j+1])
    return (-x/rt[2]).erfc()/2, phi, h


def gram(lo, hi):
    """Integrate psi_i psi_j by parts, including the two exterior blocks."""
    u, p, a = point(lo)
    v, q, b = point(hi)
    G = [[Z]*22 for _ in range(22)]
    G[0][0] = (arb(1) if hi is None else v)-u
    for j in range(1, 22):
        for i in range(j+1):
            h = rt[i]*G[i-1][j-1] if i else Z
            G[i][j] = G[j][i] = (p*a[i]*a[j-1]-q*b[i]*b[j-1]+h)/rt[j]
    return arb_mat(G)


def blocks():
    ends = [None]+[F(i, 2) for i in range(-18, 19)]+[None]
    grams = [gram(a, b) for a, b in zip(ends, ends[1:])]
    mass = [G[0, 0] for G in grams]
    flat = arb_mat([[G[i, j] for i in range(22) for j in range(22)]
                    for G in grams])
    z = [arb(j*(j-1)*(j-2)).sqrt() for j in range(22)]
    deriv = [arb_mat([[z[i]*z[j]*G[i-3, j-3] if i>=3 and j>=3 else Z
                       for j in range(22)] for i in range(22)])
             for G in grams[1:-1]]
    return mass, flat, deriv, grams[0]+grams[-1]


def form(row):
    def combine(letter):
        return [[F(row[letter+str(i%2)][i//2][j//2]) if i%2 == j%2 else F(0)
                 for j in range(22)] for i in range(22)]

    def field(key):
        return [(-2*F(row[key][j//2]) if j%2 else F(0)) for j in range(22)]

    H, K = combine("H"), combine("K")
    h, k = field("ell_h"), field("ell_k")
    h[1] += F(row["t"])
    el = [(h[i]+s*k[i])/2 for s in (1, -1) for i in range(22)]
    R = [[(H[i][j]+s*t*K[i][j])/4 for t in (1, -1) for j in range(22)]
         for s in (1, -1) for i in range(22)]
    return R, el


def interpolation(parts, R, el, counts):
    mass, flat, deriv, tail = parts
    tm = mass[0]+mass[-1]
    err = [Z]*36
    ext = Z
    for shift in (0, 22):
        v = arb_mat([list(map(A, el[shift:shift+22]))])
        ext += (tm*(v*tail*v.transpose())[0, 0]).sqrt()
        for j, D in enumerate(deriv):
            err[j] += (mass[j+1]*(v*D*v.transpose())[0, 0]).sqrt()
        M = arb_mat([list(map(A, r[shift:shift+22])) for r in R[:22]])
        U = M.transpose()*tail*M
        ext += 4*(tm*sum(U[j, j] for j in range(22))).sqrt()
        products = [M.transpose()*D*M for D in deriv]
        terms = flat*arb_mat([[X[i, j] for X in products]
                              for i in range(22) for j in range(22)])
        for j in range(36):
            err[j] += 4*sum((mass[j+1]*m*terms[k, j]).sqrt()
                            for k, m in enumerate(mass))
    total = ext
    for j, n in enumerate(counts):
        h = F(1, 2*n)
        r = F(max(abs(j-18), abs(j-17)), 2)
        total += A(h*r).exp()*A(h**3/96)*err[j]
    return ceiling(total, 90), ceiling(ext, 90)


def columns(counts):
    nodes = [F(j-18, 2)+F(k, 2*n) for j, n in enumerate(counts)
             for k in range(n)]+[F(9)]
    last = [Z]*22
    for a, b in zip(nodes, nodes[1:]):
        x, y, h = A(a), A(b), A(b-a)
        u, p, l = point(a)
        v, q, r = point(b)
        mid = point((a+b)/2)[2]
        m0, m1, m2 = v-u, p-q, v-u+x*p-y*q
        w0 = (m2-2*y*m1+y*y*m0)/(h*h)
        w2 = (m2-2*x*m1+x*x*m0)/(h*h)
        w1 = m0-w0-w2
        check(w0 > 0 and w1 > 0 and w2 > 0, "Bernstein weights")
        yield [t+w0*z for t, z in zip(last, l)]
        yield [w1*(2*z-(s+t)/2) for z, s, t in zip(mid, l, r)]
        last = [w2*z for z in r]
    yield last


def decode(raw, n):
    check(struct.unpack_from("<8sIIII", raw) == (b"KGHAT001", n, 42, 40, 44),
          "integer header")
    vals = struct.unpack_from(f"<{44*45+22*n}q", raw, 24)
    check(len(raw)==24+8*len(vals), "integer length")
    M = [vals[44*i:44*i+44] for i in range(44)]
    a = vals[1936:1980]
    B = [vals[1980+i*n:1980+(i+1)*n] for i in range(22)]
    return M, a, B


def input_error(counts, R, el, M, a, B):
    delta = [Z]*22
    for j, col in enumerate(columns(counts)):
        for i, y in enumerate(col):
            delta[i] += abs(y-A(F(B[i][j], 1<<42)))
    d = [ceiling(y, 80) for y in delta]*2
    b = [F(sum(map(abs, line)), 1<<42) for line in B]*2
    full = [x+y for x, y in zip(b, d)]
    err = F(0)
    for i in range(44):
        t = F(a[i], 1<<40)
        err += abs(t)*d[i]+abs(el[i]-t)*full[i]
        for j in range(44):
            t = F(M[i][j], 1<<40)
            err += (abs(t)*d[i]*(2*b[j]+d[j])
                    +abs(R[i][j]-t)*full[i]*full[j])
    return err


def graph_error(M, a, B):
    check(all(M[i][j]==M[j][i]==M[(i+22)%44][(j+22)%44]
              for i in range(44) for j in range(44)), "integer symmetry")
    N = len(B[0])
    H = fmpz_mat([list(v) for v in B])
    C = fmpz_mat([list(t[:22]) for t in M[:22]])
    D = fmpz_mat([list(t[22:]) for t in M[:22]])
    lin = fmpz_mat([list(a[:22]), list(a[22:])])*H
    P, Q = H.transpose()*C*H, H.transpose()*D*H

    def e(v, k):
        half = 1 << (k-1)
        return abs((int(v)+half) % (2*half)-half)

    err = sum(e(lin[i, j], 38) for i in range(2) for j in range(N)) << 42
    err += e(2*sum(P[j, j] for j in range(N)), 80)
    err += 4*sum(e(P[i, j], 79) for i in range(N) for j in range(i))
    err += 2*sum(e(Q[i, j], 79) for i in range(N) for j in range(N))
    return F(err, 1<<124)


def verify(root=None):
    rows = main["inputs"](root)
    parts = blocks()
    for i, record in main["RECORDS"].items():
        ceiling_i, U = record[-2:]
        row = rows[i]
        check(row["index"]==i, "row index")
        counts = row["counts"]
        check(len(counts)==36 and all(isinstance(n, int) and n>0 for n in counts),
              "panel counts")
        R, el = form(row)
        main["positive"](arb_mat([list(map(A, r)) for r in R]), ("form", i))
        E, T = interpolation(parts, R, el, counts)
        check(0<=T<=E, ("interpolation", i))
        raw = main["read"](f"lower/inputs/row{i}.bin", root)
        M, a, B = decode(raw, 1+2*sum(counts))
        delta = input_error(counts, R, el, M, a, B)+graph_error(M, a, B)
        bound = A(F(U, 1<<44)+delta+T)+A("13/35").sqrt()*A(E-T)
        check(bound <= A(F(ceiling_i, 10**18)), ("continuous upper bound", i))
        print("row", i, "integer lemma", U, "continuous bound OK", flush=True)


if __name__ == "__main__":
    verify(*sys.argv[1:])
