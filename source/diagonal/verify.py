"""Finite examples of diagonal changes. Python 3.9 or later, standard library."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import gcd, isqrt, lcm, prod


def check(test):
    if not test:
        raise ArithmeticError("Verification failed")


def v2(n):
    check(n > 0)
    return (n & -n).bit_length() - 1


def primes(lo, hi):
    """Yield primes with a certificate from the 2-part of n-1."""
    step = 1 << ((hi.bit_length() + 1) // 2 + 1)
    for n in range((lo - 2) // step * step + step + 1, hi + 1, step):
        for a in (3, 5, 7, 11, 13, 17):
            u = pow(a, (n - 1) // 2, n)
            if u == n - 1:
                check(step > isqrt(n) and (n - 1) % step == 0 and lo <= n <= hi)
                yield n
                break
            if u != 1:
                # Euler's criterion rules out a prime at this base.
                check(n > 17)
                break


def candidate(p, k, M):
    q = k*p + 1
    check(k % 24 == 0 and M < 3*k and 3000*k <= 1001*M)
    check(M**8 < p <= 2*M**8 and p**17 < q**16 and q**8 <= p**9)
    if pow(2, k*p, q) != 1 or gcd(pow(2, k, q) - 1, q) != 1:
        return None
    check(p*p > q)
    if pow(2, (q - 1) // 24, q) != 1:
        return q


def inverse_root(q):
    """Tonelli-Shanks, followed by an exact check."""
    s = v2(q - 1)
    d = (q - 1) >> s
    z = 2
    while pow(z, (q - 1) // 2, q) != q - 1:
        z += 1
    x, t, c = pow(2, (d + 1) // 2, q), pow(2, d, q), pow(z, d, q)
    while t != 1:
        i, y = 0, t
        while y != 1:
            i += 1
            check(i < s)
            y = y*y % q
        b = pow(c, 1 << (s - i - 1), q)
        x, c, s = x*b % q, b*b % q, i
        t = t*c % q
    check(x*x % q == 2)
    return pow(x, -1, q)


def table(p, q, labels):
    powers = [pow(r, 2*p, q) for r in labels]
    inv = [pow(r, -2, q) for r in powers]
    return [x*y*z % q for x, y, z in product(powers, powers, inv)]


def verify_subsets(pairs, labels, retained, masks):
    n = len(labels)
    diagonal = [int(i == j == h) for i, j, h in product(range(n), repeat=3)]
    columns = []
    F = Fraction()
    check(len(set(q for p, q in pairs)) == len(pairs))
    for pos, (p, q) in enumerate(pairs):
        values = table(p, q, labels)
        check([int(z == 1) for z in values] == diagonal)
        initial = pow(2, p, q)
        check(all(initial*z % q != 1 for z in values))
        if pos < retained:
            F += Fraction(1, (q - 1) // (2*p))
        columns.append((p, q, values, inverse_root(q)))
    local, scaled = 0, 0
    for mask in masks:
        check(0 <= mask < 1 << retained)
        v, modulus = 1, 2
        for pos, (p, q, values, root) in enumerate(columns):
            residue = root if mask >> pos & 1 else 1
            v += modulus * ((residue - v) * pow(modulus, -1, q) % q)
            modulus *= q
        check(0 < v < modulus and v % 2 == 1 and gcd(v, modulus) == 1)
        counts = [0] * len(diagonal)
        for pos, (p, q, values, root) in enumerate(columns):
            changed = mask >> pos & 1
            check(v % q == (root if changed else 1))
            scalar = pow(2*v*v % q, p, q)
            for j, z in enumerate(values):
                hit = int(scalar*z % q == 1)
                check(hit == changed * diagonal[j])
                counts[j] += hit
                local += 1
        size = bin(mask).count("1")
        check(counts == [size * a for a in diagonal])
        if retained < len(pairs) and size:
            factor = Fraction(F.denominator, 1 << v2(size))
            for count, expected in zip(counts, diagonal):
                entry = factor * (count - F)
                check(entry.denominator == 1 and entry.numerator % 2 == expected)
                scaled += 1
    print("Side, local entries, integral entries:", n, local, scaled)
    return F


def layer():
    X, M = 1 << 576, 1 << 72
    x = Fraction(1, 3)
    lo = 1152*sum(x**(2*i + 1)/(2*i + 1) for i in range(16))
    hi = lo + 1152*x**33/33/(1-x*x)
    check(12**5*(3*hi)**5 <= M < 12**6*(3*lo)**5)
    stream = primes(int((3*hi)**12)+1, int(2*(3*lo)**12))
    bases = [next(stream) for _ in range(5)]
    vectors = list(product(range(3), repeat=5))
    norms = [sum(i*i for i in row) for row in vectors]
    check(Counter(norms)[6] == max(Counter(norms).values()) == 30)
    labels = [prod(u**(12*i) for u, i in zip(bases, row))
              for row, norm in zip(vectors, norms) if norm == 6]
    print("Label primes:", bases)
    pairs = []
    stream = primes(X + 1, 2*X)
    for p in (next(stream), next(stream)):
        start = len(pairs)
        for k in range(24*(M//72 + 1), 1001*M//3000 + 1, 24):
            q = candidate(p, k, M)
            if q is not None:
                pairs.append((p, q))
                print("p, k:", p, k)
                powers = [[pow(u, 24*p*a, q) for a in range(-4, 5)] for u in bases]
                check(sum(prod(row) % q == 1 for row in product(*powers)) == 1)
                if len(pairs) == start + 2:
                    break
        check(len(pairs) == start + 2)
    check(len(set(labels)) == 30)
    verify_subsets(pairs, labels, 4, [0b1101])


def balanced():
    M = 4608000
    X = M**8
    labels = [3**12, 5**12, 7**12]
    offsets = (1, 3, 5, 7, 57, 59, 61, 63, 9, 11)
    wanted = set(offsets)
    found = {}
    for p in primes(X + 1, 2*X):
        for i in sorted(wanted):
            q = candidate(p, 24*(64000+i), M)
            if q and sum(z == 1 for z in table(p, q, labels)) == 3:
                found[i] = (p, q)
                wanted.remove(i)
        if not wanted:
            break
    check(not wanted)
    print("Offset and exponent:", [(i, found[i][0]) for i in offsets])
    F = verify_subsets([found[i] for i in offsets], labels, 8, range(256))
    check(v2(F.numerator)-v2(F.denominator) == 6)
    print("Retained weight:", F)


def deletion(ms, z):
    D = lcm(*ms)
    check(len(ms)*D <= z <= (len(ms)+1)*D)
    remain = z
    e = [0]*len(ms)
    for i in range(len(ms)-1, 0, -1):
        d = lcm(*ms[:i+1])
        mod = d//lcm(*ms[:i])
        check(remain % (D//d) == 0)
        e[i] = (remain//(D//d))*pow(d//ms[i], -1, mod) % mod
        remain -= e[i]*(D//ms[i])
    e[0] = remain//(D//ms[0])
    check(0 <= e[0] <= (len(ms)+1)*max(ms))
    check(all(0 <= c < m for c, m in zip(e[1:], ms[1:])))
    check(sum(c*(D//m) for m, c in zip(ms, e)) == z)
    return e


def multiplicities():
    for ms in permutations((4, 6, 10, 12, 15, 20)):
        for z in range(360, 421):
            deletion(ms, z)
    ms = (12, 24, 36, 48, 60, 84, 108, 132, 156, 204, 228, 276, 348, 372, 444)
    ns = [800 + 13*i for i in range(len(ms))]
    D = lcm(*ms)
    raw = sum(n*(D//m) for n, m in zip(ns, ms))
    z = len(ms)*D + (raw-len(ms)*D) % (1 << (D.bit_length()-1))
    e = deletion(ms, z)
    kept = [n-c for n, c in zip(ns, e)]
    check(min(kept) > 0 and sum(kept) == 13073)
    F = sum(Fraction(n, m) for n, m in zip(kept, ms))
    check(F == Fraction(raw-z, D) and v2(F.numerator)-v2(F.denominator) == 44)
    for size in range(1, sum(kept)+1):
        factor = Fraction(F.denominator, 1 << v2(size))
        check((factor*F) % 2 == 0 and (factor*(size-F)) % 2 == 1)
    print("Abstract multiplicities, remaining count and valuation:", sum(kept), 44)


def other_denominators():
    """Retain blocks of odd denominator and correct the selected groups."""
    ms, ns = (5, 7, 11), (190, 170, 160)
    D = lcm(*ms)
    power = 1 << (D.bit_length()-1)
    raw = sum(n*(D//m) for n, m in zip(ns, ms))
    checked = 0
    for others in product((3, 4, 6), repeat=8):
        U = lcm(*others)
        P = 1 << v2(U)
        pool, kept = list(others), []
        while len(pool) >= P:
            seen, r = {0: 0}, 0
            for j, m in enumerate(pool[:P], 1):
                r = (r + U//m) % P
                if r in seen:
                    i = seen[r]
                    kept.extend(pool[i:j])
                    del pool[i:j]
                    break
                seen[r] = j
            else:
                raise ArithmeticError("No repeated partial sum")
        check(len(pool) < P and Counter(pool + kept) == Counter(others))
        weight = sum((Fraction(1, m) for m in kept), Fraction())
        A, B = weight.numerator, weight.denominator
        check(B % 2 == 1)
        start = len(ms)*D
        z = start + (raw + A*D*pow(B, -1, power) - start) % power
        e = deletion(ms, z)
        check(all(c < n for c, n in zip(e, ns)))
        check(len(pool) + sum(e) <= (2*len(ms)+1)*max(ms))
        F = weight + sum(Fraction(n-c, m) for n, c, m in zip(ns, e, ms))
        check(F == weight + Fraction(raw-z, D))
        check(v2(F.numerator)-v2(F.denominator) >= v2(power)-v2(D))
        checked += 1
    print("Lists of other denominators checked:", checked)


if __name__ == "__main__":
    layer()
    balanced()
    multiplicities()
    other_denominators()
    print("All checks passed.")
