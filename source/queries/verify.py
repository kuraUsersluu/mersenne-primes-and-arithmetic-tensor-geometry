"""Finite examples of detection from sums of matches. Python 3.10 or later."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt, prod

# Each prime exponent indexes one block. Bit 0 is the first position.
PAIRS = ((11, 89), (17, 137), (17, 239), (19, 191))
FREQUENCY = {11: 127, 17: 255, 19: 508}
MODULUS = 29
ROWS = range(512)


def parity(mask, row):
    return (mask & row).bit_count() % 2


def class_list(p, q):
    """The residues u^(2p) distinguish classes, with 1 first."""
    assert all(v > 1 and all(v % d for d in range(2, isqrt(v) + 1)) for v in (p, q))
    assert (q - 1) % (2 * p) == 0 and q % 8 in (1, 7)
    representatives = {}
    for u in range(1, q):
        representatives.setdefault(pow(u, 2 * p, q), u)
    residues = sorted(representatives)
    assert residues[0] == 1 and len(residues) == (q - 1) // (2 * p)
    return residues, [representatives[t] for t in residues]


def walsh_column(p, r):
    positions = [1 << j for j in range(9) if FREQUENCY[p] & (1 << j)]
    forms = [positions[0] + u for u in positions[1:6]]
    span = {0}
    for vector in forms + [FREQUENCY[p]]:
        span |= {x ^ vector for x in span}
    assert len(span) == 64
    assert span.intersection(FREQUENCY.values()) == {FREQUENCY[p]}
    # Cancel copies of the reference class 1 before padding both signs.
    positive = [u for u in range(2, r + 1)
                for _ in range(MODULUS // r + int(u <= MODULUS % r))]
    assert len(positive) == MODULUS - MODULUS // r - int(MODULUS % r != 0)
    positive.extend([1] * (32 - len(positive)))
    for row in ROWS:
        slot = sum(parity(v, row) << j for j, v in enumerate(forms))
        yield 1 if parity(FREQUENCY[p], row) else positive[slot]


def arithmetic_rows():
    classes = [class_list(p, q) for p, q in PAIRS]
    maxima = [len(residues) - 1 for residues, _ in classes]
    assert maxima == [3, 3, 6, 4]
    period = prod(q for p, q in PAIRS)
    factors = [period // q * pow(period // q, -1, q) for p, q in PAIRS]
    labels, queries = set(), []
    for row in zip(*(walsh_column(p, r) for (p, q), r in zip(PAIRS, maxima))):
        t = sum(factor * reps[u] for factor, (_, reps), u
                in zip(factors, classes, row)) % period
        if t % 2 == 0:
            t += period
        assert 0 < t < 2 * period
        actual = tuple(residues.index(pow(t, 2 * p, q))
                       for (p, q), (residues, _) in zip(PAIRS, classes))
        assert actual == row and all(actual)
        labels.add(t)
        queries.append(actual)
    assert len(labels) == 51 and max(labels) == 1024725889
    print(len(queries), "queries using", len(labels), "different integer labels")
    return queries, maxima


def check_blocks():
    queries, maxima = arithmetic_rows()
    distribution = Counter()
    for target in product(*(range(r + 1) for r in maxima)):
        answers = [sum(u == v for u, v in zip(row, target)) for row in queries]
        flags, totals = [], []
        for p, mask in FREQUENCY.items():
            positions = [j for j, (exp, q) in enumerate(PAIRS) if exp == p]
            numerator = sum((-1) ** parity(mask, row) * answers[row] for row in ROWS)
            total, remainder = divmod(numerator, 8)
            assert remainder == 0
            assert total == sum(MODULUS // maxima[j] + int(target[j] <= MODULUS % maxima[j])
                                - MODULUS * int(target[j] == 1)
                                for j in positions if target[j])
            totals.append(total)
            weight = sum(Fraction(1, maxima[j]) for j in positions)
            distance = Fraction(total, MODULUS) - weight
            distance = abs(distance - round(distance))
            flag = distance > Fraction(1, 2 * max(maxima))
            assert flag == any(target[j] == 0 for j in positions)
            flags.append(flag)
        distribution[tuple(flags)] += 1
        # Two integers determine all three totals via centered reduction.
        R = 19
        a, b, c = totals
        y1, y2 = R * a + b, R * b + c
        third = (y2 - R * y1 + R * R // 2) % (R * R) - R * R // 2
        second = (y2 - third) // R
        assert [(y1 - second) // R, second, third] == totals
    counts = [sum(n for flags, n in distribution.items() if sum(flags) == h)
              for h in range(4)]
    assert len(distribution) == 8 and counts == [216, 246, 88, 10]
    print(sum(counts), "targets with distribution", counts)


def check_split_moduli():
    large, small = (17, 19), (3, 5, 7, 11)
    divisors = [prod(small) // s for s in small]
    def encode(values):
        y1 = 19 * values[0] + 17 * values[1]
        y2 = 19 * values[2] + 17 * values[3]
        return y1, y2, sum(b * d for b, d in zip(values, divisors))

    def read(y1, y2, z):
        for j, s in enumerate(small):
            ell = large[j % 2]
            b = (y1, y2)[j // 2] * pow(large[1 - j % 2], -1, ell) % ell
            u = z * pow(divisors[j], -1, s) % s
            yield b + ell * ((u - b) * pow(ell, -1, s) % s)

    example = encode((-54, 198, 246, -407))
    assert example == (2340, -2245, 22803)
    assert tuple(read(*example)) == (48, 8, 8, 11)
    values = (-10000, -209, -119, -95, -51, -1, 0, 1, 51, 95, 119, 209, 10000)
    for test in product(values, repeat=4):
        assert tuple(read(*encode(test))) == tuple(v % m for v, m
                                                    in zip(test, (51, 95, 119, 209)))
    print(len(values) ** 4, "signed tuples for the split moduli")


def distance_to_period(value, modulus):
    return min(value % modulus, -value % modulus)


def array_weights(r, scale):
    """The signed coefficients on the long axes of both arrays."""
    first = [0] * (r + 1)
    for u in range(1, (r + 1) // 2):
        first[u] = round(Fraction(scale * (2 * u - r), r))
        first[r - u] = -first[u]

    # The fractional parts of 3u(u+1)/r have integral sum. Subtract
    # one from that many positive parts before rounding the scaled list.
    a = [3 * u * (u + 1) % r for u in range(1, r - 1)]
    units, remainder = divmod(sum(a), r)
    assert remainder == 0
    for i, x in enumerate(a):
        if units and x > 0:
            a[i] -= r
            units -= 1
    assert units == 0 and sum(a) == 0
    b = [scale * x // r for x in a]
    extra = -sum(b)
    for i, x in enumerate(a):
        if extra and (scale * x) % r:
            b[i] += 1
            extra -= 1
    assert extra == 0 and sum(b) == 0
    second = [0] + b + [0, 0]
    assert sum(first) == sum(second) == 0
    assert all(abs(x) <= scale for x in first + second)
    return first, second


def check_arrays():
    # The numbers below are test alphabets for the finite constructions.
    maximum = 512
    scale = 64 * maximum**2
    checked = 0
    for r in range(3, maximum + 1):
        first, second = array_weights(r, scale)
        for u in range(1, r + 1):
            v = first[u] - first[u - 1]
            w = second[u] - 2 * second[u - 1] + second[u - 2]
            assert distance_to_period(r * v - 2 * scale, r * scale) <= r
            assert distance_to_period(r * w - 6 * scale, r * scale) < 4 * r
            checked += 1
    print(checked, "nonzero symbols checked for both array formulas")

    # Eight simultaneous blocks, one coordinate per block. Grouping
    # identical rows in the third axis keeps all operations integral.
    alphabets = tuple(range(13, 21))
    maximum = max(alphabets)
    scale = 64 * maximum**2
    weights = [array_weights(r, scale)[1] for r in alphabets]
    largest = max(sum(max(w, 0) for w in col) for col in weights)
    slots = 1 << (largest - 1).bit_length()
    masks = list(product((1, 2), repeat=3))
    modes = {}
    for mask, r, col in zip(masks, alphabets, weights):
        for sign in (-1, 1):
            hist = Counter({u: max(0, sign * col[u]) for u in range(1, r - 1)})
            hist[1] += slots - sum(hist.values())
            assert min(hist.values()) >= 0 and sum(hist.values()) == slots
            assert all(1 <= x + y + t <= r for x, y in product((0, 1), repeat=2) for t in hist)
            modes[mask, sign] = hist
    cases = 0
    for shift in range(maximum + 1):
        target = {m: (shift + j) % (r + 1) for j, (m, r) in enumerate(zip(masks, alphabets))}
        values = {}
        for row in product(range(4), repeat=3):
            x, y, z = row
            values[row] = sum(modes[(a, b, c), (-1)**parity(c, z)]
                              [target[a, b, c] - parity(a, x) - parity(b, y)]
                              for a, b, c in masks)
        for mask, r, w in zip(masks, alphabets, weights):
            signed = sum((-1)**sum(parity(m, y) for m, y in zip(mask, row)) * count
                         for row, count in values.items())
            coeff, rem = divmod(signed, 8)
            t = target[mask]
            assert rem == 0
            assert coeff == (w[t] - 2 * w[t - 1] + w[t - 2] if t else 0)
            distance = distance_to_period(r * coeff - 6 * scale, r * scale)
            assert (distance * maximum > 3 * scale * r) == (t == 0)
            cases += 1
    print(cases, "simultaneous array coefficients checked in eight blocks")


def check_moduli():
    """Compute the two sets of attainable residues before testing separation."""
    from itertools import combinations_with_replacement
    cases = 0
    for bound in range(2, 13):
        blocks = [sizes for n in range(1, bound // 2 + 1)
                  for sizes in combinations_with_replacement(range(2, bound + 1), n)
                  if sum(Fraction(1, r) for r in sizes) <= Fraction(1, 2)]
        by_error = [[], [], []]
        for p in range(1, bound * (bound // 2 + 4) + 3):
            all_work = [True] * len(by_error)
            for sizes in blocks:
                no, yes = {0}, set()
                for r in sizes:
                    values = {p // r + int(i < p % r) for i in range(r)}
                    yes = yes | no | {(a + b) % p for a in yes for b in values}
                    no = {(a + b) % p for a in no for b in values}
                for e in range(len(by_error)):
                    with_errors = {(a + h) % p for a in no for h in range(-e, e + 1)}
                    possible = {(a + h) % p for a in yes for h in range(-e, e + 1)}
                    works = with_errors.isdisjoint(possible)
                    assert works == (p > max(sizes) * (sum(p % r != 0 for r in sizes) + 2 * e))
                    all_work[e] &= works
                    cases += 1
            for e, ok in enumerate(all_work):
                if p % bound:
                    rule = p > bound * (bound // 2 + 2 * e)
                else:
                    t = max((r for r in range(2, bound) if p % r), default=0)
                    rule = 2 * p > 4 * bound * e + t * (bound - 2)
                assert ok == rule
                by_error[e].append(ok)
        first = next(i for i, ok in enumerate(by_error[0], 1) if ok)
        assert first == (2 if bound == 2 else bound * ((bound - 1) // 2))
        for e, results in enumerate(by_error):
            last_bad = max(i for i, ok in enumerate(results, 1) if not ok)
            assert last_bad + 1 == bound * (bound // 2 + 2 * e)
    print(cases, "block, modulus and error choices checked")


def divisions(p, r):
    """Place the reference multiplicity first. The other classes are interchangeable."""
    row = [p // r + int(i < p % r) for i in range(r)]
    for ref in sorted(set(row)):
        others = row.copy()
        others.remove(ref)
        yield (ref, *others)


def signed_sums(p, rows):
    """All signed integers for targets without and with a zero, respectively."""
    no, yes = {0}, set()
    for ref, *others in rows:
        weights = {ref - p, *others}
        # A zero at this position contributes zero to either previous set.
        yes = no | yes | {a + w for a in yes for w in weights}
        no = {a + w for a in no for w in weights}
    return no, yes


def signed_margin(rows):
    """Check that the leftmost minimum of the total width works at every position."""
    width, upper = {}, {}
    for z in (-1, 0, 1):
        shifted = [(ref - z, *others) for ref, *others in rows]
        upper[z] = [max(row) for row in shifted]
        width[z] = sum(max(row) - min(row) for row in shifted)
    first = min(width, key=lambda z: (width[z], z))
    for i in range(len(rows)):
        assert upper[first][i] - width[first] == max(upper[z][i] - width[z] for z in width)
    return first, min(upper[first]) - width[first]


def parity_separates(rows):
    """Every reference is the unique high or low value in its row."""
    from itertools import combinations
    weights = [row[1] for row in rows]
    high = {i for i, row in enumerate(rows) if row[0] > row[1]}
    low_count = len(rows) - len(high)
    even = [i for i, w in enumerate(weights) if w % 2 == 0]
    odd = [i for i, w in enumerate(weights) if w % 2 == 1]
    tests = [(i,) for i in even] + list(combinations(odd, 2))
    return all(sum(weights[i] for i in zeros) > 2 * min(low_count, len(high.difference(zeros)))
               for zeros in tests)


def check_signed_examples():
    rows = tuple(max(divisions(19, r)) for r in (6, 7, 8))
    no, yes = signed_sums(19, rows)
    assert signed_margin(rows) == (1, 1) and no.isdisjoint(yes)
    assert 7 in no and -12 in yes and 7 % 19 == -12 % 19

    rows = (max(divisions(5, 4)), min(divisions(5, 6)))
    no, yes = signed_sums(5, rows)
    assert no == {-8, -4, -2, 2} and yes == {-5, -3, 0, 1}
    assert signed_margin(rows) == (-1, -1) and parity_separates(rows)
    assert no.isdisjoint(yes) and 2 % 5 == -3 % 5

    # Two odd weights can give a collision even when no singleton does.
    rows = (max(divisions(7, 6)), min(divisions(7, 8)), min(divisions(7, 8)))
    no, yes = signed_sums(7, rows)
    assert not parity_separates(rows) and -5 in no & yes


def check_signed_decoder(p, rows, e, z, exceptional, observed, possible):
    """Compare the explicit decoder with all responses, including both error endpoints."""
    if exceptional:
        high = sum(row[0] > row[1] for row in rows)
        low = len(rows) - high
        base = sum(row[1] for row in rows)
    else:
        threshold = sum(min(row[0] - z, *row[1:]) for row in rows) - e

    def no_zero(y):
        k = max(0, -((y + e) // p))
        if exceptional:
            h, remainder = divmod(y + p * k - base + k, 2)
            return not remainder and max(0, k - low) <= h <= min(k, high)
        return y + (p - z) * k >= threshold

    assert all(no_zero(y) for y in observed)
    assert not any(no_zero(y) for y in possible)


def check_signed_moduli():
    from itertools import combinations_with_replacement
    check_signed_examples()
    cases = exceptional = 0
    shifts = set()
    for n in range(1, 5):
        for sizes in combinations_with_replacement(range(2, 9), n):
            if sum(Fraction(1, r) for r in sizes) > Fraction(1, 2):
                continue
            for p in range(1, 65):
                all_references = [True] * 3
                for rows in product(*(divisions(p, r) for r in sizes)):
                    no, yes = signed_sums(p, rows)
                    z, margin = signed_margin(rows)
                    shifts.add(z)
                    unique = all(len(set(row[1:])) == 1 and row[0] != row[1] for row in rows)
                    for e in range(len(all_references)):
                        if e == 0 and unique:
                            predicted = parity_separates(rows)
                            exceptional += 1
                        else:
                            predicted = margin > 2 * e
                        errors = range(-e, e + 1)
                        observed = {a + h for a in no for h in errors}
                        possible = {a + h for a in yes for h in errors}
                        works = observed.isdisjoint(possible)
                        assert works == predicted, (sizes, p, rows, e)
                        if works:
                            check_signed_decoder(p, rows, e, z, e == 0 and unique, observed, possible)
                        all_references[e] &= works
                        cases += 1
                # Requiring success for every reference gives the residue criterion.
                remainder_count = sum(p % r != 0 for r in sizes)
                for e, works in enumerate(all_references):
                    assert works == (p > max(sizes) * (remainder_count + 2 * e))
    assert shifts == {-1, 0, 1}
    print(cases, "signed observations checked, including", exceptional, "parity cases")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run the checks.")
    check_moduli()
    check_signed_moduli()
    check_blocks()
    check_split_moduli()
    check_arrays()
