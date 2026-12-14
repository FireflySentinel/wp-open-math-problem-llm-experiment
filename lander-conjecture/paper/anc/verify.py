"""Exact difference multiplicities for the single set D.txt. No construction code."""
from pathlib import Path

# Least significant digit first. Each digit is added modulo its own radix.
RADICES = (2, 2, 2, 2, 2, 8, 8, 8, 9)
V = 147456
K = 73536
LAMBDA = 36672


def elementary_translations():
    """For an axis of stride s, move a bit by s or wrap by -(radix-1)s."""
    stride = 1
    ones = (1 << V) - 1
    for radix in RADICES:
        period = stride * radix
        repeats = ones // ((1 << period) - 1)
        wrap = repeats * (((1 << stride) - 1) << (period - stride))
        yield radix, stride, period - stride, ones ^ wrap, wrap
        stride = period
    if stride != V:
        raise ValueError("Incorrect group order")


def verify():
    points = [int(s) for s in Path(__file__).with_name("D.txt").read_text().split()]
    if len(points) != K or len(set(points)) != K or min(points) < 0 or max(points) >= V:
        raise ValueError("Invalid list of elements")
    packed = bytearray(V // 8)
    for i in points:
        packed[i // 8] |= 1 << (i % 8)
    base = int.from_bytes(packed, "little")
    axes = tuple(elementary_translations())

    def check(axis, index, translated):
        if axis == len(axes):
            count = (base & translated).bit_count()
            if count != (K if index == 0 else LAMBDA):
                raise ValueError(f"Translation {index} gives {count}")
            return 1
        radix, step, back, forward_mask, wrap_mask = axes[axis]
        number = 0
        for j in range(radix):
            if j:
                translated = ((translated & forward_mask) << step) | (
                    (translated & wrap_mask) >> back)
            number += check(axis + 1, index + j * step, translated)
        return number

    checked = check(0, 0, base)
    if checked != V or K * (K - 1) != LAMBDA * (V - 1):
        raise ValueError("Incorrect number of differences")
    print(f"Identity: {K}. All {checked - 1} nonidentity shifts: {LAMBDA} each.")
    print(f"n = {K - LAMBDA}. Sylow 3-subgroup: C9.")


if __name__ == "__main__":
    verify()
