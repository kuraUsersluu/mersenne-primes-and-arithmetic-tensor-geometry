"""Binary diagonals in degrees 17 to 19. Run with Python 3.10 or later.

Each row consists of a monic polynomial, the common columns, and the
images of the power basis. All three encodings are low bit first.
The degree-19 columns are scaled from Pullagurla, version 2, Table 2.
The degree-17 and degree-18 examples evaluate the cubics in the degree-16
construction of the supplement (doi:10.5281/zenodo.24612510).
"""

from itertools import combinations

ROWS = (
    (131117, [116488, 37352, 107568, 1090, 98576, 28736, 33128],
     [0, 43, 92, 76, 114, 83, 1, 105, 97, 122, 109, 2, 43, 77, 23, 94, 66]),
    (262657, [165918, 33174, 55296, 163844, 34832, 229392, 200838],
     [123, 0, 44, 109, 0, 82, 88, 101, 122, 30, 108, 51, 27, 7, 53, 54, 12, 27]),
    (524327, [192, 8488, 166149, 8584, 16976, 332298, 17168, 15920],
     [183, 165, 22, 211, 248, 78, 186, 228, 157, 18, 131, 209, 136, 208, 137, 209, 216, 233, 204]),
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


def origin(f, d):
    if d == 19:
        original = [1, 327787, 108058, 65657, 131313, 216116, 131314, 130991]
        return [multiply(192, value, f) for value in original]
    y, steps, scale = {17: (10020, 3, 6457), 18: (31013, 8, 3823)}[d]
    x = 2
    xx, xy, yy = multiply(x, x, f), multiply(x, y, f), multiply(y, y, f)
    basis = [multiply(xx, x, f), multiply(xx, y, f), xx,
             multiply(x, yy, f), xy, x, multiply(yy, y, f), yy, y, 1]
    values = [linear(basis, mask) for mask in (374, 670, 54, 30, 394, 430, 46)]
    for _ in range(steps):
        values = [multiply(v, v, f) for v in values]
    return [multiply(scale, v, f) for v in values]


def echelon(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length() - 1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return sorted(pivots.items(), reverse=True)


def extension_test(f, columns, pivots):
    def reduce_mod_mixed(v):
        for i, row in pivots:
            if v >> i & 1:
                v ^= row
        return v

    counts = {17: 0, 18: 0}
    for a in range(1, 128):
        p = (a & -a).bit_length() - 1
        basis = [x ^ (columns[p] if a >> j & 1 else 0)
                 for j, x in enumerate(columns) if j != p]

        def image(v):
            return sum(reduce_mod_mixed(multiply(v, y, f)) << (18 * j)
                       for j, y in enumerate(basis))

        rank = len(echelon(image(1 << i) for i in range(18)))
        if a.bit_count() == 1:
            if rank != 17 or image(columns[p]) != 0:
                raise ValueError("unexpected kernel", a, rank)
        elif rank != 18:
            raise ValueError("unexpected rank", a, rank)
        counts[rank] += 1
    print("Degree 18, hyperplanes by rank", counts)


def verify(f, columns, outputs):
    d, n = f.bit_length() - 1, len(columns)
    if (len(outputs) != d or any(not 0 <= v < 1 << n for v in outputs)
            or any(not 0 < v < 1 << d for v in columns)):
        raise ValueError("invalid data", d)
    for g in range(2, 1 << (d // 2 + 1)):
        if remainder(f, g) == 0:
            raise ValueError("reducible modulus", f, g)
    if origin(f, d) != columns:
        raise ValueError("origin of columns", d)
    inputs = [linear(columns, a) for a in range(1 << n)]
    for a, x in enumerate(inputs):
        for b, y in enumerate(inputs):
            if linear(outputs, multiply(x, y, f)) != (a & b):
                raise ValueError("decoding failed", d, a, b)
    mixed = [multiply(x, y, f) for x, y in combinations(columns, 2)]
    pivots = echelon(mixed)
    total = echelon(mixed + [multiply(x, x, f) for x in columns])
    if (n, len(pivots), len(total)) != {17: (7, 9, 16), 18: (7, 9, 16), 19: (8, 11, 19)}[d]:
        raise ValueError("product dimensions", d)
    print(f"Degree {d}, dimensions {len(pivots)} and {len(total)}, {len(inputs)**2} input pairs")
    if d == 18:
        extension_test(f, columns, pivots)


if __name__ == "__main__":
    for row in ROWS:
        verify(*row)
