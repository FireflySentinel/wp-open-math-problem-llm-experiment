"""Construct the paired-jump witness using the integer data in lee-v1.2.0.json."""
import json
from pathlib import Path

N, D = 54_784, 1 << 50
m = N // 2
ROOT = Path(__file__).resolve().parent


def scores(x):
    """Return S_x(k), indexed by signed shifts, including both zero endpoints."""
    if not (len(x) == N and min(x) >= 0 and max(x) <= D and sum(x)*2 == N*D):
        raise ValueError("inadmissible input")
    # 2^120 exceeds N D^2. Work with the two integer polynomials at that base.
    def pack(seq):
        return int.from_bytes(b"".join(t.to_bytes(15, "little") for t in seq), "little")

    p = pack(reversed(x)) * pack(D-t for t in x)
    data = p.to_bytes(15*(2*N-1), "little")
    s = {j-N+1: int.from_bytes(data[15*j:15*j+15], "little") for j in range(2*N-1)}
    s[-N] = s[N] = 0
    return s


def extend(z, right, left):
    """Minimal majorant with edge costs right[i] and left[i] on edge (i, i+1)."""
    for i in range(m):
        z[i+1] = max(z[i+1], z[i]-right[i])
    for i in reversed(range(m)):
        z[i] = max(z[i], z[i+1]-left[i])
    return z


def lift(H, S, T, current):
    # E[k] is the same additive change at k and -k, after removing the odd response.
    E = []
    for k in range(N+1):
        d = current[k]+current[-k]-S[k]-S[-k]
        if d % 2:
            raise ArithmeticError("nonintegral symmetric response")
        E.append(d//2)
    a = [min(H[i], D-H[~i]) for i in range(m)]
    b = [min(D-H[i], H[~i]) for i in range(m)]
    lower = [(max(S[-k]+E[k], S[k-N]+E[N-k])-T)//D for k in range(m+1)]
    neg_upper = [(max(S[k]+E[k], S[N-k]+E[N-k])-T)//D for k in range(m+1)]
    lo = extend(lower, a, b)
    hi = [-r for r in extend(neg_upper, b, a)]
    if any(x > y for x, y in zip(lo, hi)) or not lo[0] <= 0 <= hi[0]:
        raise ArithmeticError("incompatible prefix constraints")
    v = [max(x, min(y, 0)) for x, y in zip(lo, hi)]
    out = H.copy()
    for i in range(m):
        jump = v[i+1]-v[i]
        if not -a[i] <= jump <= b[i]:
            raise ArithmeticError("capacity")
        out[i] += jump
        out[~i] -= jump
    return out


def construct():
    source = json.loads((ROOT / "lee-v1.2.0.json").read_text(encoding="utf8"))
    H = source["H"]
    if source["N"] != N or source["D"] != D:
        raise ValueError("wrong input dimensions")
    S = scores(H)
    J = max(max(S[k], S[N-k])+max(S[-k], S[k-N]) for k in range(m+1))
    T = (2*max(S.values())+J)//4
    Z = lift(H, S, T, S)
    X = lift(H, S, T, scores(Z))
    print("max S_H =", max(S.values()), "J =", J, "T =", T)
    print("changed cells =", sum(x != h for x, h in zip(X, H)))
    return {
        "N": N, "D": D, "H": X,
        "source": "Ethan Nathaniel Lee, v1.2.0, https://doi.org/10.5281/zenodo.25143416",
        "changes": "Paired jumps from two prefix envelopes. Signed shift convention g(t+x).",
        "license": source["license"],
    }


if __name__ == "__main__":
    target = ROOT / "witness.json"
    witness = construct()
    if target.exists():
        if json.loads(target.read_text(encoding="utf8")) != witness:
            raise ValueError("stored witness differs from the construction")
        print("identical to witness.json")
    else:
        target.write_text(json.dumps(witness, separators=(",", ":"), ensure_ascii=False)+"\n",
                          encoding="utf8")
        print("created witness.json")
