"""A finite Walsh table with two successive coefficient extractions.

The first block has eight symbols occurring once each. Each of four further
blocks has the two symbols 1 and 2 once each. The known spare symbol is 9.
Only left halves are requested. Each assignment of the left halves determines
all the counts that the subdivision must recover.
"""

from itertools import combinations, product

ROWS = tuple(product(range(4), range(4), range(2)))
SUBSETS = (3, 1, 2, 0)  # {1,2}, {1}, {2}, empty


def sign(mask, y):
    return 1 - 2 * ((mask & y).bit_count() % 2)


def weight(mask):
    return 2 if mask == 3 else 1


def normalized_coefficient(mask, values):
    total = sum(sign(mask, y) * values[y] for y in range(4))
    quotient, remainder = divmod(total, 1 << (2 - mask.bit_count()))
    assert remainder == 0
    return quotient


def request(y1, y2, z):
    """Realize one query. In each left half use at most one requested symbol."""
    row = [9] * 16
    if y1 == 0:
        row[:4] = [2 * y2 + z + 1] * 4
    for mask in SUBSETS:
        if y2 == 0 and sign(mask, y1) == 1:
            row[8 + 2 * mask] = z + 1
    assert all(1 <= x <= 9 for x in row)
    return tuple(row)


def decode(answers):
    residual = answers.copy()
    first, further = {}, {}
    for mask in SUBSETS:
        for z in range(2):
            upper = []
            for y2 in range(4):
                coefficient = normalized_coefficient(
                    mask, [residual[y1, y2, z] for y1 in range(4)]
                )
                high, low = divmod(coefficient, weight(mask))
                if mask == 3:
                    first[y2, z] = low
                    residual[0, y2, z] -= low
                else:
                    assert low == 0
                upper.append(high)
            value = normalized_coefficient(3, upper)
            assert upper == [value, 0, 0, 0] and value in (0, 1)
            further[mask, z] = value
            for y1 in range(4):
                if sign(mask, y1) == 1:
                    residual[y1, 0, z] -= value
    assert not any(residual.values())
    return first, further


def check_subdivision():
    queries = {row: request(*row) for row in ROWS}
    seen = set()
    for left in combinations(range(1, 9), 4):
        for choices in product((1, 2), repeat=4):
            target = list(left) + [u for u in range(1, 9) if u not in left]
            for u in choices:
                target.extend((u, 3 - u))
            answers = {row: sum(x == c for x, c in zip(query, target))
                       for row, query in queries.items()}
            first, further = decode(answers)
            assert first == {(y2, z): int(2 * y2 + z + 1 in left)
                             for y2, z in product(range(4), range(2))}
            assert further == {(mask, z): int(choices[mask] == z + 1)
                               for mask, z in product(range(4), range(2))}
            seen.add(tuple(answers.values()))
    assert len(seen) == 1120
    print(len(queries), "rows distinguish all", len(seen), "left-half assignments")


def check_factors():
    """Check the coefficient at S and vanishing for every T outside S."""
    count = 0
    for m in range(1, 8):
        for mask in range(1 << m):
            positive = [u for u in range(1 << m)
                        if (u & mask) == u and sign(mask, u) == 1]
            assert len(positive) == 1 << max(mask.bit_count() - 1, 0)
            for u in range(len(positive) + 1):
                selected = set(positive[:u])
                support = [y for y in range(1 << m) if (mask & y) in selected]
                assert sum(sign(mask, y) for y in support) == u << (m - mask.bit_count())
                for other in range(1 << m):
                    if other & ~mask:
                        assert sum(sign(other, y) for y in support) == 0
                count += 1
    print(count, "Walsh columns checked through 7 bits")


def rank(vectors):
    """Integer elimination. Scaling a row by a nonzero integer preserves rank."""
    basis = {}
    for vector in vectors:
        v = list(vector)
        for j in sorted(basis):
            if v[j]:
                w = basis[j]
                v = [w[j] * x - v[j] * y for x, y in zip(v, w)]
        if any(v):
            pivot = next(i for i, x in enumerate(v) if x)
            assert pivot not in basis
            basis[pivot] = v
    return len(basis)


def check_rank():
    # For h <= 3 and m = 2^(h-1)+1 distinct targets, at most 2^(m-1)
    # oriented indicator patterns separate any pair. If the distance
    # condition holds, at least one such pattern is frequent. Complements
    # give opposite difference columns and can be identified for rank.
    for h in range(1, 4):
        m = 2**(h - 1) + 1
        assert 2**(m - 1) <= 2**(h + 1)
        patterns = [(0,) + x for x in product((0, 1), repeat=m - 1) if any(x)]
        separating = [sum(1 << i for i, p in enumerate(patterns) if p[a] != p[b])
                      for a, b in combinations(range(m), 2)]
        checked = 0
        for mask in range(1 << len(patterns)):
            if not all(mask & pair for pair in separating):
                continue
            selected = [p for i, p in enumerate(patterns) if mask >> i & 1]
            assert any(rank(tuple(p[k] - p[ids[0]] for k in ids[1:]) for p in selected) == h
                       for ids in combinations(range(m), h + 1))
            checked += 1
        print(f"h={h}: all {checked} separating pattern families have full-rank witnesses")


def check_conditional_variances():
    """Exhaust the deterministic two-query trees with alphabet sizes 3 and 4."""
    from fractions import Fraction
    alphabet_sizes = (3, 4)
    targets = tuple(product(*(range(m) for m in alphabet_sizes)))
    choices = tuple(product(*(range(1, m) for m in alphabet_sizes)))

    def score(x, c):
        return sum(u == v for u, v in zip(x, c))

    def masses(group, x):
        return [tuple(c for c in group if score(x, c) == r) for r in range(3)]

    def node(group, x):
        # Each edge is weighted by the unconditional probability of its child.
        total = Fraction()
        if not group:
            return total
        def matches(data):
            return [Fraction(sum(c[i] == u for c in data), len(data))
                    for i, u in enumerate(x)]

        before = matches(group)
        mean = sum(before)
        bound = max(score(x, c) for c in group)
        assert mean == Fraction(sum(score(x, c) for c in group), len(group))
        for answer, child in enumerate(masses(group, x)):
            if not child:
                continue
            after = matches(child)
            predicted = sum(after)
            assert predicted == answer
            # A rational lower bound for the sum of Phi(a,b) at queried symbols.
            # For t=a/b, t log t - t + 1 - 3(t-1)^2/(2(t+2)) and its derivative
            # vanish at one. Its second derivative is (t-1)^2(t+8)/(t(t+2)^3).
            assert all(not a or b for a, b in zip(after, before))
            lower = sum(3*(a-b)**2/(2*(a+2*b))
                        for a, b in zip(after, before) if b)
            assert (predicted - mean)**2 <= 2*bound*lower
            total += Fraction(len(child), len(targets)) * (predicted - mean)**2
        return total

    checked = 0
    maximum = Fraction()
    for first in choices:
        root = node(targets, first)
        children = masses(targets, first)
        costs = [{x: node(group, x) for x in choices} for group in children]
        for later in product(choices, repeat=3):
            total = root + sum(cost[x] for cost, x in zip(costs, later))
            assert total <= len(alphabet_sizes)**2
            maximum = max(maximum, total)
            checked += 1
    print(checked, "two-query trees, largest total conditional variance", maximum)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run the checks.")
    check_subdivision()
    check_factors()
    check_rank()
    check_conditional_variances()
