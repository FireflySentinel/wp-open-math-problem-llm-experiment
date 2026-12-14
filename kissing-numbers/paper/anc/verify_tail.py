"""Check the sparse data used in the 34- and 35-dimensional constructions.
Usage: uv run --no-project --with numpy python -B verify_tail.py [path-to-ZIP]
"""

from pathlib import Path
from io import BytesIO
from zipfile import ZipFile
import subprocess
import sys

import numpy as np

RECORD = "https://zenodo.org/api/records/25144660/files/kissing-bounds-2026-12-12.zip/content"


def check(ok):
    if not ok:
        raise ArithmeticError("incorrect data")


def sparse(z, n, count):
    entry = f"kissing-bounds-2026-12-12/dim{n}/witness.npz"
    with np.load(BytesIO(z.read(entry)), allow_pickle=False) as d:
        for name in ("supports", "roots", "stars"):
            check(d[name].dtype.kind in "iu")
        S = list(map(int, d["supports"]))
        R, T = d["roots"], d["stars"]
        check((len(S), len(R), len(T)) == count)
        check(R.shape == (count[1], n) and T.shape == (count[2], n))
        check(all(a.min() >= -4 and a.max() <= 4 for a in (R, T)))
        V = np.vstack((R.astype(np.int64), T.astype(np.int64)))
    check(all(0 < b < 2**n and b.bit_count() == 8 for b in S))
    for i, b in enumerate(S):
        check(all((a & b).bit_count() <= 4 for a in S[:i]))
    check(np.all((V * V).sum(axis=1) == 32))
    W = np.abs(V)
    check(W.sum(axis=1).max() <= 16)
    for b in S:
        check(W[:, [i for i in range(n) if (b >> i) & 1]].sum(axis=1).max() <= 8)
    H = V @ V.T
    np.fill_diagonal(H, 0)
    check(H.max() <= 16)
    return S, W


def truncate(S, W, high):
    n = W.shape[1]
    a = np.array([2] * high + [1] * 24 + [0] * 8, dtype=np.int64)
    check(a.size == n and (W @ a).max() <= 16)
    good = [s for s in S if sum(a[i] for i in range(n) if s >> i & 1) <= 8]
    return len(good), 128 * len(good) + len(W)


def cuboctahedron(S, W):
    pattern = np.array(
        [
            [0 if i == j else 2 for i in range(3)]
            + [0 if k == j else 1 for k in range(4) for _ in range(8)]
            for j in range(3)
        ],
        dtype=np.int64,
    )
    check((W @ pattern.T).max() <= 16)
    kept = [
        s
        for s in S
        if pattern[:, [i for i in range(35) if (s >> i) & 1]].sum(axis=1).max() <= 8
    ]
    return len(kept), 128 * len(kept) + len(W)


def main(path=None):
    src = (
        Path(path)
        if path
        else BytesIO(subprocess.check_output(["curl", "-fsSL", RECORD]))
    )
    with ZipFile(src) as z:
        n = 35
        S, W = sparse(z, n, (2202, 2102, 326))
        L = 128 * len(S) + len(W)
        check(L == 284284)
        total = L + 2**17 + 2 * 2**12
        check(total == 423548)
        print(f"K_{n} >= {total}. Sparse rows: {L}")
        good, L = truncate(S, W, 3)
        total = L + 2**17 + 6 * 2**12
        check(good == 2080 and total == 424316)
        print(f"K_{n} >= {total}. Sparse rows: {L}")
        good, L = cuboctahedron(S, W)
        total = L + 2**17 + 12 * 2**12
        check(good == 2064 and L == 266620 and total == 446844)
        print(f"K_{n} >= {total}. Sparse rows: {L}")
        n = 34
        S, W = sparse(z, n, (2013, 2140, 128))
        good, L = truncate(S, W, 2)
        total = L + 2**17 + 4 * 2**12
        check(good == 1968 and total == 401628)
        print(f"K_{n} >= {total}. Sparse rows: {L}")


if __name__ == "__main__":
    main(*sys.argv[1:])
