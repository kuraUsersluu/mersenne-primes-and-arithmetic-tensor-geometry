"""Verify the common input lists in the binary subrank table. Use Python 3.10+.

The bit at position j denotes the coefficient of X^j. Each row gives a
monic modulus, the input columns and the images of the power basis under
the decoder. The least significant output bit is the first coordinate.
Degree 13 and the original list for degree 16 are from Pullagurla, Table 2
(doi:10.5281/zenodo.24612510, version 2). For degree 16 the list has been
rescaled after a Frobenius automorphism.
"""

from itertools import combinations, combinations_with_replacement


ROWS = (
    (0x139, [1, 2, 16, 32], [1, 0, 2, 5, 0, 0, 0, 10]),
    (0x211, [1, 2, 8, 16], [1, 0, 2, 0, 0, 0, 4, 0, 8]),
    (0x7FF, [38, 8, 283, 67, 28], [19, 0, 27, 15, 14, 18, 2, 16, 28, 1]),
    (0x817, [136, 2, 207, 204, 6], [14, 2, 2, 2, 18, 25, 10, 2, 18, 25, 0]),
    (0x1FFF, [1, 2, 32, 48, 96], [1, 0, 2, 31, 0, 0, 0, 0, 12, 4, 4, 4]),
    (0x201B, [1, 1654, 6528, 1357, 5440, 2714],
     [1, 27, 57, 46, 50, 23, 29, 62, 18, 3, 25, 58, 22]),
    (0x402B, [1926, 1934, 1093, 1097, 2186, 2194],
     [60, 10, 34, 0, 15, 3, 3, 3, 51, 25, 57, 52, 26, 26]),
    (0x8017, [298, 263, 460, 506, 596, 526],
     [0, 0, 42, 13, 22, 25, 37, 59, 0, 58, 48, 34, 63, 14, 54]),
    (0x1002D, [4160, 10000, 32770, 36953, 449, 21777, 10368],
     [13, 33, 51, 118, 113, 98, 66, 35, 113, 86, 0, 103, 105, 126, 94, 11]),
)


def remainder(x, f):
    while x.bit_length() >= f.bit_length():
        x ^= f << (x.bit_length() - f.bit_length())
    return x


def multiply(x, y, f):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        y >>= 1
    return remainder(z, f)


def linear(columns, bits):
    value = 0
    for j, col in enumerate(columns):
        if (bits >> j) & 1:
            value ^= col
    return value


def rank(vectors):
    pivots = {}
    for z in vectors:
        while z and z.bit_length() in pivots:
            z ^= pivots[z.bit_length()]
        if z:
            pivots[z.bit_length()] = z
    return len(pivots)


def verify(f, columns, outputs):
    d, k = f.bit_length() - 1, len(columns)
    if len(outputs) != d or max(outputs) >= 1 << k or max(columns) >= 1 << d:
        raise ValueError("coordinate outside its space", d)
    # A reducible polynomial of degree d has a factor of degree at most d//2.
    for g in range(2, 1 << (d // 2 + 1)):
        if remainder(f, g) == 0:
            raise ValueError("reducible modulus", f, g)
    if d == 16:
        original = [1, 12612, 15341, 45665, 44336, 36634, 50881]
        for _ in range(5):
            original = [multiply(z, z, f) for z in original]
        if [multiply(4160, z, f) for z in original] != columns:
            raise ValueError("change of basis in degree sixteen")
    inputs = [linear(columns, u) for u in range(1 << k)]
    for u, x in enumerate(inputs):
        for v, y in enumerate(inputs):
            if linear(outputs, multiply(x, y, f)) != (u & v):
                raise ValueError("decoding failed", d, u, v)
    mixed = rank(multiply(x, y, f) for x, y in combinations(columns, 2))
    total = rank(multiply(x, y, f) for x, y in combinations_with_replacement(columns, 2))
    if total != mixed + k:
        raise ValueError("rank difference", d, total, mixed)
    print(f"{d:2d} {k:2d} {mixed:5d} {total:5d} {len(inputs)**2:6d}")


if __name__ == "__main__":
    print(" d  k mixed total  pairs")
    for row in ROWS:
        verify(*row)
