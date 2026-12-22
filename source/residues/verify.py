"""Verify the power test integrals and the cyclic pair inequalities.

Python 3.9 or later. All endpoints and error bounds are rational.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import gcd, lcm
from collections import Counter
from itertools import combinations


@lru_cache(None)
def phi(n):
    value = n
    p = 2
    while p * p <= n:
        if n % p == 0:
            value -= value // p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        value -= value // n
    return value


@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1, n + 1) if n % d == 0)


left, right = F(1, 17), F(1, 9)


def verify_pairs(reduced):
    @lru_cache(None)
    def theta(d):
        conductor = d if reduced and d % 4 == 0 else 2 * d
        return min(F(1, 2), F(2, phi(conductor)))

    orders = tuple(d for d in range(1, 2049)
                   if theta(d) > left)

    # Maximal elements of a down-set form an antichain. Positive
    # compatibility is downward closed, so testing the maxima suffices.
    def antichains(rest, chosen=()):
        if chosen:
            yield chosen
        for i, d in enumerate(rest):
            tail = tuple(e for e in rest[i + 1:]
                         if e % d != 0 and theta(lcm(d, e)) > left)
            yield from antichains(tail, chosen + (d,))

    # The line for d dominates the line for e iff u is to the left
    # of the crossing when d>e, and to the right when d<e.
    @lru_cache(None)
    def corners(M):
        result = {left, right}
        for d in divisors(M):
            lo, hi = left, right
            for e in divisors(M):
                if d == e:
                    continue
                u = (d * theta(d) - e * theta(e)) / (d - e)
                if d > e:
                    hi = min(hi, u)
                else:
                    lo = max(lo, u)
            if lo <= hi:
                result.update((lo, hi))
        return sorted(result)

    seen = set()
    full = tests = max_length = 0
    gap = F(100)
    for A in antichains(orders):
        M = lcm(*A)
        D = frozenset(d for j in A for d in divisors(j))
        assert D not in seen
        seen.add(D)
        assert all(theta(lcm(d, e)) > left for d in D for e in D)
        assert (len(A) == 1) == (D == set(divisors(M)))
        full += int(len(A) == 1)
        # Retain the actual circular order, including x=0 at the start.
        # Sorting V numerically instead would not give this certificate.
        V = [M // gcd(M, x) for x in range(M) if M // gcd(M, x) in D]
        assert all(V.count(d) == phi(d) for d in D)
        max_length = max(max_length, len(V))
        cost = sum(theta(lcm(d, e)) for d, e in zip(V, V[1:] + V[:1]))
        for u in corners(M):
            tests += 1
            rhs = max(d * (theta(d) - u) for d in divisors(M))
            margin = rhs - cost + len(V) * u
            assert margin >= 0, (A, M, u, margin)
            if len(A) > 1:
                gap = min(gap, margin)
    result = (len(orders), len(seen), full, tests, max_length, gap)
    print("reduced", reduced,
          "orders/sets/full/checks/max_length/gap", result)

    # Comparison within each admissible class. For even d, 2d|e-1
    # and e=+/-1 mod 8 force e=1 mod 8. Compare both endpoints of
    # the linear function d*((1+s)*theta(d)-s) against a single winner.
    useful = tuple(d for d in orders if d * (17 * theta(d) - 1) > 32)
    winners = ((5, 7, 8, 9, 12, 15, 20, 21, 28) if reduced
               else (5, 6, 7, 9, 15, 21))
    assert set(winners).issubset(useful)
    B0 = lcm(8, *(2 * d for d in useful))
    B = lcm(8, *(2 * d for d in winners))
    assert (B0, B) == ((20160, 5040) if reduced else (2520, 2520))
    for d in useful:
        forced = lcm(8, 2 * d) if d % 2 == 0 else 2 * d
        assert any(forced % (2 * w) == 0 and all(
            d * (theta(d) - u) <= w * (theta(w) - u)
            for u in (left, right)) for w in winners), d
    print("useful", useful, "B0", B0, "sufficient B", B)
    return result, winners, theta



def log_interval(t):
    u = (t - 1) / (t + 1)
    mid = 2 * sum(u**(2*j+1) / (2*j+1) for j in range(12))
    err = 2 * abs(u)**25 / (25 * (1 - u*u))
    return mid - err, mid + err


def integral(orders, theta, target):
    modulus = lcm(8, *(2*d for d in orders))
    classes = [e for e in range(modulus)
               if gcd(e, modulus) == 1 and e % 8 in (1, 7)]
    assert len(classes) == phi(modulus) // 2
    lines = {d: (d*theta(d), d*(1-theta(d))) for d in orders}
    lines[0] = (F(2), F(0))
    cuts = {F(1, 16), F(1, 8)}
    for (a, b), (c, d) in combinations(lines.values(), 2):
        if b != d and F(1, 16) < (a-c)/(b-d) < F(1, 8):
            cuts.add((a-c)/(b-d))

    # Consecutive intervals can be joined if their counts agree.
    blocks = []
    for v, w in zip(sorted(cuts), sorted(cuts)[1:]):
        s = (v+w)/2
        def best(e):
            return max((d for d in lines if d == 0 or (e-1) % (2*d) == 0),
                       key=lambda d: lines[d][0] - s*lines[d][1])
        counts = Counter(best(e) for e in classes)
        if blocks and counts == blocks[-1][2]:
            blocks[-1][1] = w
        else:
            blocks.append([v, w, counts])

    lower, upper = 0, 0
    for v, w, counts in blocks:
        print(v, w, 'counts by order', dict(sorted(counts.items())))
        for d, count in counts.items():
            if not d:
                continue
            a, b = lines[d]
            part = 2 / (a+b)
            assert 0 <= part <= 1
            first = log_interval((1+w)/(1+v))
            last = log_interval((a-b*w)/(a-b*v))
            lower += count * ((1-part)*first[0] + part*last[0])
            upper += count * ((1-part)*first[1] + part*last[1])
    jlo, jhi = log_interval(F(18, 17))
    lower /= len(classes) * jhi
    upper /= len(classes) * jlo
    assert F(target, 10**14) < lower <= upper < F(target+1, 10**14)
    print(f'{modulus}: 0.{target} < integral < 0.{target+1}')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions by running without -O.')
    for reduced, expected, target in [
        (True, (53, 283, 53, 607, 120, F(1, 17)), 26616253201138),
        (False, (43, 151, 43, 370, 60, F(1, 17)), 10942963101034),
    ]:
        result, orders, theta = verify_pairs(reduced)
        assert result == expected
        integral(orders, theta, target)
