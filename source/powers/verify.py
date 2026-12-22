"""Check the seven-sum and five-sum tests and their fixed-size witnesses.

Run with Python 3.10 or later. The prime-counting sieve uses only the
distinct positive floor quotients of each endpoint.
"""
from itertools import combinations, product
from math import isqrt, lcm, prod


def prime_count(n):
    root = isqrt(n)
    values = [n // h for h in range(1, root + 1)]
    values.extend(range(values[-1] - 1, 0, -1))
    counts = {v: v - 1 for v in values}
    for p in range(2, root + 1):
        if counts[p] == counts[p - 1]:
            continue
        for v in values:
            if v < p * p:
                break
            counts[v] -= counts[v // p] - counts[p - 1]
    return counts[n]


def triangular(r):
    return r * (r + 1) // 2


def multiply(left, right):
    coefficients = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            coefficients[i + j] += x * y
    return coefficients


def witness(k):
    n = 2 ** (k - 1)
    a = [n, n, n // 2]
    for j in range(8):
        if j != k:
            a = multiply(a, [2**j, -1])
    return a


def mixed_pair(size, orders, multiplier):
    """Split the coefficients and pad with 31 ones and then twos."""
    a = [multiplier, -multiplier]
    for i in orders:
        a = multiply(a, [2**i, -1])
    xs = [max(-v, 0) for v in a]
    ys = [max(v, 0) for v in a]
    initial = sum(xs)
    if initial != sum(ys) or initial != multiplier * prod(2**i + 1 for i in orders):
        raise ArithmeticError((orders, xs, ys))
    if initial + 31 > size:
        raise ArithmeticError((orders, initial))
    for v in (xs, ys):
        v[0] += 31
        v[1] += size - 31 - initial
    if sum(xs) != size or sum(ys) != size or xs[0] != 31:
        raise ArithmeticError((orders, xs, ys))
    if ys[0] != 31 + multiplier * 2**sum(orders) or ys[0] % 36 != 31:
        raise ArithmeticError((orders, ys[0]))
    deltas = [sum((y - x) * 2**(r*i) for r, (x, y) in enumerate(zip(xs, ys)))
              for i in range(8)]
    if any(deltas[i] for i in orders):
        raise ArithmeticError((orders, deltas))
    return initial, deltas


def check_common(size):
    """One input with 31 ones works for every possible set of four queries."""
    common = [31, 202619852, 0, 653760, 0, 36]
    if sum(common) != size:
        raise ArithmeticError(common)
    cases = 0
    for n in range(5):
        for orders in combinations(range(1, 8), n):
            a = [36, -36]
            for i in orders:
                a = multiply(a, [2**i, -1])
            a += [0] * (len(common) - len(a))
            ys = [x + d for x, d in zip(common, a)]
            if min(ys) < 0 or sum(ys) != size or ys[0] != 31 + 36 * 2**sum(orders):
                raise ArithmeticError((orders, ys))
            for i in orders:
                if sum(d * 2**(r*i) for r, d in enumerate(a)) != 0:
                    raise ArithmeticError((orders, i, ys))
            cases += 1
    if cases != 99:
        raise ArithmeticError(cases)
    print("The same multiset with 31 ones works in all 99 cases.")


def check_five(size):
    a = [0, 0, 0, 1]
    for j in range(1, 5):
        a = multiply(a, [-2**j, 1])
    if a != [0, 0, 0, 1024, -960, 280, -30, 1] or 31 * sum(a) != 9765:
        raise ArithmeticError(a)
    for r in range(1, 5):
        if sum(c * 2**(r*k) for k, c in enumerate(a)) != 0:
            raise ArithmeticError(r)
    # At and above r = 5 each monomial vanishes separately.
    if any(c * 2**(5*k) % 2**25 != 0 for k, c in enumerate(a)):
        raise ArithmeticError(a)
    bits = [25 - ((c & -c).bit_length() - 1) for c in a[3:]]
    if bits != [15, 19, 22, 24, 25]:
        raise ArithmeticError(bits)
    if not size < lcm(36, 2**25) == 301989888:
        raise ArithmeticError(size)
    answers = [z for z in range(31, size + 1, 2**25) if z % 36 == 31]
    if answers != [31]:
        raise ArithmeticError(answers)
    print("Five precisions with the count modulo 36:", bits)

    masses = [mixed_pair(size, orders, 36)[0] for n in range(5)
              for orders in combinations(range(1, 8), n)]
    if len(masses) != 99 or max(masses) != 169343460:
        raise ArithmeticError(masses)
    print("Checked all 99 choices of at most four orders. Maximum initial size:", max(masses))
    check_common(size)
    masses = []
    for k, b in enumerate(bits, 3):
        orders = [i for i in range(3, 8) if i != k]
        mass, deltas = mixed_pair(size, orders, 9 * 2**(k-1))
        if deltas[k] % 2**b != 2**(b-1) or k - 1 + sum(orders) != 24:
            raise ArithmeticError((k, deltas))
        masses.append(mass)
    if max(masses) != masses[-1] or masses[-1] != 189034560:
        raise ArithmeticError(masses)
    print("Five initial sizes for the one-bit reductions:", masses)


def check():
    low, high = prime_count(2**16), prime_count(2**32)
    size = high - low
    if (low, high, size) != (6542, 203280221, 203273679):
        raise ArithmeticError((low, high, size))
    print("Prime count in the interval:", size)

    shifts = [2**j * (2**triangular(7 - j) - 1) for j in range(1, 8)]
    precision = [28 - triangular(7 - k) for k in range(1, 8)]
    if shifts != [4194302, 131068, 8184, 1008, 224, 64, 0]:
        raise ArithmeticError(shifts)
    value = prod(c + 1 for c in shifts)
    if (value % 2**28, 31 * value % 2**28) != (31184795, 161422277):
        raise ArithmeticError(value)
    if precision != [7, 13, 18, 22, 25, 27, 28]:
        raise ArithmeticError(precision)
    print("Precisions:", precision)

    sizes = [200278016, 175324011, 179081278, 180632220, 181391800, 181777776, 181973728]
    for k, digits in enumerate(precision, 1):
        a = witness(k)
        copies = sum(x for x in a if x > 0)
        if copies != sizes[k - 1] or sum(a) != 0 or a[0] != 2**27:
            raise ArithmeticError((k, copies, a))
        if copies + 31 > size:
            raise ArithmeticError((k, copies))
        for i in range(8):
            delta = sum(x * 2**(i * r) for r, x in enumerate(a))
            if i == k:
                if delta % 2**digits != 2**(digits - 1):
                    raise ArithmeticError((k, i, delta))
            elif delta != 0:
                raise ArithmeticError((k, i, delta))
        print(f"Order {k}, initial size {copies}, add 31 ones and {size - 31 - copies} twos.")

    check_five(size)
    negative, positive = initial_orders()
    check_bits(negative, positive)


SIZE = 203_273_679
ORDERS = range(1, 8)


def evaluate(a, x):
    return sum(c * x**i for i, c in enumerate(a))


def common_input(h, negative, positive):
    """Use the rounded coefficient bound, once for all failed allocations."""
    # The bounds through degree ten are scaled by 2^21. Adding order
    # seven adds (X/128) times the corresponding positive bound.
    a = [((128*x+y) << (h-1)) // (1 << 28)
         for x, y in zip(negative, [0]+positive)]
    assert a[0] == 0 and sum(a) < 12 * 2**(h-1)
    a[0] = 31
    a[1] += SIZE - sum(a)
    assert sum(a) == SIZE and min(a) >= 0
    return a


def check_bits(negative, positive):
    # The test visits orders in decreasing order. An order i enters if
    # it has at least h - sum(j-i for j>i retained) low digits available.
    xs = common_input(25, negative, positive)
    assert xs == [31,171918090,3997696,17512960,100628,1172816,8497792,2510,71140,0,16]
    for h in (25, 24):
        costs = []
        failures = 0
        for n in range(8):
            for chosen in combinations(ORDERS, n):
                bits = [h - sum(j-i for j in chosen if j > i) for i in ORDERS]
                if sum(chosen) >= h:
                    if sum(chosen[1:]) < h:
                        assert min(bits[i-1] for i in chosen) > 0
                        costs.append((sum(bits[i-1] for i in chosen), chosen))
                    continue

                # Every failure with this retained set reads fewer than
                # bits[i-1] digits at each discarded order i.
                failures += 1
                w = sum(1 << (6-j) for j in chosen if j <= 6)
                coeffs = next(row[1:] for row in ROWS if w <= row[0])
                a = [x << (h-1-sum(chosen)) for x in (9, *coeffs)]
                for j in chosen:
                    a = multiply(a, [2**j, -1])
                assert sum(a) == 0 and a[0] == 9 * 2**(h-1)
                assert len(a) <= len(xs)
                ys = [x+y for x, y in zip(xs, a + [0]*(len(xs)-len(a)))]
                assert min(ys) >= 0 and sum(ys) == SIZE
                assert xs[0] == 31 and ys[0] == 31 + 9*2**(h-1)
                assert xs[0] % 36 == ys[0] % 36 == 31
                for i in ORDERS:
                    delta = evaluate(ys, 2**i) - evaluate(xs, 2**i)
                    if i in chosen:
                        assert delta == 0
                    else:
                        assert bits[i-1] > 0
                        assert delta % 2**(bits[i-1]-1) == 0
        expected = [(105, (3,4,5,6,7)), (107, (1,2,4,5,6,7))] if h == 25 else [
            (96, (2,4,5,6,7)), (100, (1,2,3,5,6,7)), (100, (3,4,5,6,7))]
        assert sorted(costs) == expected
        print("Target", h, "bits. Failure witnesses:", failures, "Costs:", sorted(costs))

    a = [0, 0, 16, 15]
    for j in range(1, 5):
        a = multiply(a, [-2**j, 1])
    assert a == [0, 0, 16384, 0, -9920, 3720, -434, 15]
    assert evaluate(a, 1) == 9765 and 31*sum(a) == 302715
    bits = [24 - ((x & -x).bit_length() - 1) if x else 0 for x in a[1:]]
    assert bits == [0,10,0,18,21,23,24] and sum(bits) == 96
    assert all(evaluate(a, 2**r) == 0 for r in range(1, 5))
    assert all((x * 2**(5*i)) % 2**24 == 0 for i, x in enumerate(a))
    for h in (24, 25):
        lo, hi = 31+9*2**(h-1), 31+9*2**h
        assert lo <= (SIZE if h == 25 else SIZE - 54_707_975) < hi
        assert lo % 36 == hi % 36 == 31
    print("Lowest precisions in orders 1 through 7 with the additional bound:", bits)


ROWS = [
    (6, -8,  0, -1,  0),
    (20, -7, -1, -1,  0),
    (28, -6, -2, -1,  0),
    (31, -5, -3, -1,  0),
    (42, -4, -2, -2, -1),
    (48, -3, -3, -2, -1),
    (56, -2, -3, -3, -1),
    (62, -1, -3, -3, -2),
    (63, -1, -4, -3, -1),
]


def initial_orders():
    negative, positive = [0]*11, [0]*11
    for w in range(64):
        coeffs = next(row[1:] for row in ROWS if w <= row[0])
        assert sum(coeffs) == -9
        selected = [j for j in range(1, 7) if w & (1 << (6-j))]
        # Multiply by all the factors (2^j-X) before applying the scale.
        a = [9, *coeffs]
        for j in selected:
            a = [2**j*x-y for x, y in zip(a+[0], [0]+a)]
        a = [x << (21-sum(selected)) for x in a]
        assert a[0] == 9*2**21 and sum(a) == 0
        for j in selected:
            assert sum(x * 2**(j*r) for r, x in enumerate(a)) == 0
        for r, x in enumerate(a):
            negative[r] = max(negative[r], -x)
            positive[r] = max(positive[r], x)
    assert negative == [0, 20840448, 499712, 2166784, 8704, 130218,
                        1043520, 242, 7744, 0, 1]
    assert positive == [18874368, 0, 2859008, 495936, 2097152, 2394112,
                        9186, 147008, 2, 128, 0]
    assert sum(negative) == 24697373 and sum(positive) == 26876900
    assert 64*sum(negative) < (12*64-14)*2**21
    assert sum(positive) < 13*2**21
    print("Checked all 64 subsets in orders one through six.")
    print("Sums of the scaled coefficient bounds:", sum(negative), sum(positive))
    return negative, positive


if __name__ == "__main__":
    check()
