"""Verify the equal endpoint residues and valuations in the paper.

Run with Python 3.10+ and the standard library. The prime counts at 256
and 65536 are a separate computation, covered by recheck.py.
"""
from math import prod


if not __debug__:
    raise RuntimeError("Use Python without -O to enable all checks.")


def rows(last, modulus, restart=None):
    """Yield d and (v_d, w_d, M_d, U_d) modulo modulus, starting at d = 3."""
    v, w, x, y = 7, 1, 7, 3
    for d in range(3, last + 1):
        if d == restart:
            w = 1
        yield d, (v, w, x, y)
        square = v * v % modulus
        v, w, x, y = ((2 * square - 1) % modulus,
                      (square * w + (square - 1) * x) % modulus,
                      (2 * x + 1) % modulus, square * y % modulus)


def coordinates(row, modulus):
    v, w, _, y = row
    return w, (v * v - 1) % modulus, y


def valuation(n):
    assert n != 0
    return (n & -n).bit_length() - 1


def check():
    m = 14_599_309_725
    assert m == prod((27, 25, 7, 11, 13, 17, 31, 41))
    table = {7: (1573080307, 7988254561, 127, 213129588),
             16: (3431174272, 1174139260, 65535, 1229261817),
             256: (3431174272, 1174139260, 9732938685, 1229261817),
             367: (1573080307, 7988254561, 127, 213129588)}
    assert {d: r for d, r in rows(367, m) if d in table} == table
    assert table[7] == table[367]
    assert 256**2 % 360 == 16 and 16**2 % 360 == 256
    assert coordinates(table[16], m) == coordinates(table[256], m)
    print("All four rows and the period of 360 starting at 7 agree.")

    # Only w changes when the recurrence starts at 65537.
    A, B, C = 65537, 85936, 86296
    test = [B, C, 110416, 132016, 215896, 2**32]
    assert all(d % 360 == 256 for d in test)
    offsets = {0: (941909767, 1, 131071, 3471133953),
               239: (3431174272, 11402781244, 9732938685, 1229261817),
               360: (941909767, 1, 131071, 3471133953)}
    seen = {}
    for d, row in rows(max(test[:-1]), m, restart=A):
        if d-A in offsets:
            seen[d-A] = row
        if d in test:
            assert coordinates(row, m) == (11402781244, 470954883, 1229261817)
    assert seen == offsets and seen[0] == seen[360]
    assert 2*B-2 == 171870
    print("The restarted state repeats after 360 steps and the selected residues agree.")

    small = {j: coordinates(r, 1 << 44) for j, r in rows(17, 1 << 44)}
    assert small[7][0] % 1024 == 385
    assert valuation(small[8][0] - small[7][0]) == 21
    for a in range(8, 17):
        for b in range(a+1, 18):
            assert tuple(valuation(y - x) for x, y in zip(small[a], small[b])) == (
                2*a + 5, 2*a - 2, 2*a - 2)
    print("Sharp endpoint at 7 and all 45 pairs from 8 to 17 agree.")

    # One extra binary digit beyond the largest claimed valuation suffices.
    B = 256
    modulus = m << (2 * B + 6)
    a, b = [coordinates(row, modulus) for d, row in rows(B**2, modulus)
            if d in (B, B**2)]
    differences = [right - left for left, right in zip(a, b)]
    assert all(delta % (m << (2 * B - 2)) == 0 for delta in differences)
    values = tuple(map(valuation, differences))
    assert values == (2 * B + 5, 2 * B - 2, 2 * B - 2)
    print("Valuations from 256 to 65536 in the order w, v^2 - 1, U", values)


if __name__ == "__main__":
    check()
