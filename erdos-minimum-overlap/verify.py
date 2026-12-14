"""Exact verification for the paired-jump upper bound. Python 3, standard library."""
import json
from fractions import Fraction
from pathlib import Path

N = 54_784
D = 1 << 50
MAXIMUM = 13224609047328062227366477217684175
OTHER = 13224609047328028604881824449996110
U = Fraction(2222623034839318505235049072092808241614781695655349779,
             5835878994329680778512929856205440089797427200000000000)


def require(ok, label):
    if not ok:
        raise ValueError(label)


def read_witness():
    p = json.loads(Path(__file__).with_name("witness.json").read_text(encoding="utf-8"))
    h = p["H"]
    require((p["N"], p["D"], len(h)) == (N, D, N), "input dimensions")
    require(all(type(x) is int and 0 <= x <= D for x in h), "input heights")
    require(2 * sum(h) == N * D, "input mass")
    return h


def overlaps(q):
    # S(k) is digit N-1+k. Zero padding keeps all 2N-1 digits.
    width = 15
    require(N * D * D < 1 << (8 * width), "possible carries")

    def pack(terms):
        return int.from_bytes(b"".join(x.to_bytes(width, "little") for x in terms), "little")

    product = pack(reversed(q)) * pack(D - x for x in q)
    digits = product.to_bytes((2 * N - 1) * width, "little")
    return [int.from_bytes(digits[i:i + width], "little")
            for i in range(0, len(digits), width)]


def main():
    q = read_witness()
    s = overlaps(q)
    peak = N - 1 - 15664
    require(len(s) == 2 * N - 1, "shift count")
    require(s[peak] == MAXIMUM, "peak value")
    require(max(s[:peak] + s[peak+1:]) == OTHER < MAXIMUM, "all other shifts")
    require(s[N - 1 - 15665] == OTHER, "second value")
    value = Fraction(2 * MAXIMUM, N * D * D)
    require(value == Fraction(13224609047328062227366477217684175,
                                34723485241451659765797694201659392), "fraction")
    ceiling = Fraction(380854886984126670, 10**18)
    require(ceiling - Fraction(1, 10**18) < value < ceiling < U, "comparison")
    print("admissible; shifts =", len(s), "unique maximizing k =", peak - N + 1)
    print("maximum integer coefficient =", s[peak])
    print("maximum overlap =", value)
    print("maximum overlap < 0.380854886984126670 < U")


if __name__ == "__main__":
    main()
