"""Exact checks for divisibility tests, class counts, and forbidden classes.

The period checks use small prime model groups. The actual window is tested
separately. No finite computation certifies the asymptotic character-sum bound.
Only the Python standard library is used. All assertions use exact arithmetic.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, prod


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def unit_classes(p, q):
    assert prime(p) and prime(q) and (q - 1) % (2 * p) == 0
    hist = Counter(pow(x, 2 * p, q) for x in range(1, q))
    assert set(hist.values()) == {2 * p} and len(hist) == (q - 1) // (2 * p)
    return tuple(sorted(hist))


def period_checks():
    groups = [(5, 31), (5, 41), (13, 79)]
    classes = [unit_classes(p, q) for p, q in groups]
    period = prod(q for p, q in groups)

    def pattern(x):
        # Class is encoded by x^(2p), so identity is 1 and nonunit is 0.
        return tuple(pow(x, 2 * p, q) for p, q in groups)

    hist = Counter(pattern(2 * n + 1) for n in range(period))
    assert len(hist) == prod(len(c) + 1 for c in classes)
    for pat, count in hist.items():
        assert count == prod(2 * p if v else 1 for v, (p, q) in zip(pat, groups))

    # A singleton target, or a forbidden set always containing the nonunit.
    options = []
    for (p, q), c in zip(groups, classes):
        opts = [(y, ()) for y in c]
        opts += [(None, (0,) + forbidden) for k in range(len(c) + 1)
                 if 2 * (1 + 2 * p * k) <= q for forbidden in combinations(c, k)]
        options.append(opts)
    tests = 0
    for opt in product(*options):
        dP = prod(F(2 * p, q) for (target, _), (p, q) in zip(opt, groups)
                  if target is not None)
        rates = [F(1 + 2 * p * (len(bad) - 1), q)
                 for (_, bad), (p, q) in zip(opt, groups) if bad]
        counts = Counter()
        for pat, count in hist.items():
            if all(target is None or x == target for (target, _), x in zip(opt, pat)):
                counts[sum(x in bad for (_, bad), x in zip(opt, pat))] += count
        assert counts[0] == period * dP * prod(1 - a for a in rates)
        partial = 0
        for j in range(len(rates) + 2):
            moment = sum(comb(k, j) * n for k, n in counts.items())
            expected = sum(prod(a) for a in combinations(rates, j))
            assert moment == period * dP * expected
            assert expected * factorial(j) <= sum(rates) ** j
            partial += (-1) ** j * moment
            assert (-1) ** j * (partial - counts[0]) >= 0
        assert partial == counts[0]
        tests += 1
    print(f"Odd cycle {period}: {tests} target/forbidden configurations, all orders.")

    # Atom None means no restriction. Atom 0 means divisibility by q.
    atoms = list(product(*[(None, 0) + c for c in classes]))
    for start, length in [(-17, 29), (-213, 314), (2043, 73)]:
        hist = Counter(pattern(start + 2 * n) for n in range(length))
        for atom in atoms:
            count = sum(n for pat, n in hist.items()
                        if all(y is None or x == y for x, y in zip(pat, atom)))
            c = prod(q for y, (_, q) in zip(atom, groups) if y == 0)
            constraints = [(p, q, y * pow(c, -2 * p, q) % q)
                           for y, (p, q) in zip(atom, groups) if y]
            D = prod(q for p, q, y in constraints)
            dD = prod(F(2 * p, q) for p, q, y in constraints)
            first = (-start * pow(2, -1, c)) % c
            u0 = (start + 2 * first) // c
            size = len(range(first, length, c))
            assert u0 % 2 and abs(c * size - length) < c
            assert count == sum(all(pow(u0 + 2 * t, 2 * p, q) == y
                                    for p, q, y in constraints) for t in range(size))
            assert abs(count - F(length, c) * dD) <= D * dD
    print(f"Short odd intervals: {3 * len(atoms)} atom translations and remainders.")


def window_checks():
    counts = [sum(pow(2*i + 1, 718, 719) == 1 for i in range(719))]
    assert counts == [718]
    assert F(2*359,719) == F(counts[0],719) != 1
    for X, p_list, k in [(300, [359], 2),
                         (6**8, [1679653, 1679857, 1679981, 1680121], 6)]:
        for p in p_list:
            q = k * p + 1
            assert X < p <= 2 * X and prime(p) and prime(q)
            assert q % 8 in (1, 7) and q**16 > p**17 and q**8 <= p**9
            target = pow(2, -p, q)
            assert pow(target, k // 2, q) == 1
            for x in range(-301, 302, 2):
                assert (pow(x, 2 * p, q) == target) == (pow(2 * x * x, p, q) == 1)
    print("Five true window candidates: target identity on 302 odd inputs each.")


def signature(a, prime_mod, checks):
    return tuple(sum(x * pow(i, j, prime_mod) for i, x in enumerate(a, 1)) % prime_mod
                 for j in range(checks))


def check_box(d, H, prime_mod, checks):
    assert 4 * d < prime_mod < 8 * d and prime(prime_mod) and H < prime_mod
    boxes = defaultdict(list)
    for a in product(range(d), repeat=H):
        key = (sum(x * x for x in a), signature(a, prime_mod, checks))
        boxes[key].append(a)
    support = Counter()
    for box in boxes.values():
        for a, b, h in product(box, repeat=3):
            u = sum(x + y != 2 * z for x, y, z in zip(a, b, h))
            assert (a == b == h and u == 0) or u > checks
            support[u] += 1
    total = sum(support.values()) - support[0]
    assert total > 0 and support[0] == d**H
    print(f"d={d}, H={H}, P0={prime_mod}, {checks} checks: {total} off-diagonal triples.")


def sharp_support():
    # A finite algebraic test. No claim that the following bin is largest.
    P, d, H = 953, 238, 28
    assert prime(P) and 4 * d < P < 8 * d and H < P
    for u in range(1, 28):
        # Vandermonde determinant for consecutive positions 1,...,u.
        assert prod(factorial(i) for i in range(u)) % P != 0
    z = [((41 * (-1) ** i * comb(27, i) + P // 2) % P) - P // 2 for i in range(H)]
    assert all(0 < abs(x) < d for x in z) and z == [-x for x in reversed(z)]
    a, b = [max(0, x) for x in z], [max(0, -x) for x in z]
    assert sum(x*x for x in a) == sum(x*x for x in b)
    assert signature(a, P, 27) == signature(b, P, 27)
    assert signature(a, P, 28) != signature(b, P, 28)
    for x, y, h in product((a, b), repeat=3):
        u = sum(r + s != 2 * t for r, s, t in zip(x, y, h))
        assert u == (0 if x == y == h else 28)
    print("P0=953, d=238, H=28: two equal-norm words with exact support 28.")


def scalar_checks():
    # For t=sqrt(L)>=100/sigma and 0<sigma<=1/8 we have t>=800,
    # t<=log(4d)<=t+2, H<=t/8. Lower bound log N by subtracting:
    # 8t + (t+2) + H log(4) + log(1+H) + 2t + 27(t+3).
    assert F(92, 1) / (1 + F(2, 800)) - 1 > 90
    assert 8 + 1 + F(2, 8) + F(1, 8) + 2 + 27 + F(83, 800) < 39
    # e<3 from the exponential series, hence e/12 < 1/4 < 1/e.
    assert F(3, 12) < F(1, 3)
    # T=Q^(1/7) and Q=(2X)^(9/8). The exponent in T^14 is 2 in Q.
    assert F(14, 7) == 2 and 2 * 14 == 28 and F(9, 8 * 7) < 1
    print("Scalar checks: H>90 and log N >= sigma L - 39 sqrt(L) in stated range.")


def subsets(n, d):
    return [s for r in range(min(n, d)+1) for s in combinations(range(n), r)]


def marginals_error(counts, alphabets, d):
    """Maximum relative atom error, counting missing cells as zero."""
    total = sum(counts.values())
    err = F(0)
    for s in subsets(len(alphabets), d):
        table = Counter()
        for x, h in counts.items():
            table[tuple(x[j] for j in s)] += h
        expected = prod(len(alphabets[j]) for j in s)
        if len(table) != expected:
            err = max(err, F(1))
        for v in table.values():
            err = max(err, abs(F(v*expected, total)-1))
    return err


def solve(A, b):
    """Gaussian elimination on Q. The Gram matrix must be positive definite."""
    rows = [list(map(F, row))+[F(y)] for row, y in zip(A, b)]
    n = len(rows)
    for j in range(n):
        a = rows[j][j]
        assert a > 0
        rows[j] = [x/a for x in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                v = rows[i][j]
                rows[i] = [x-v*y for x, y in zip(rows[i], rows[j])]
    assert all(rows[i][j] == int(i == j) for i, j in product(range(n), repeat=2))
    return [row[-1] for row in rows]


def correction(counts, alphabets, d):
    # Basis: one constant; on each coordinate use differences between an
    # atom and the first atom; take products over at most d coordinates.
    n = len(alphabets)
    H = sum(2**s*comb(n, s) for s in range(min(n, d)+1))
    eps = marginals_error(counts, alphabets, 2*d)
    assert 0 <= eps*H < F(1, 2)
    tests = [(s, a) for s in subsets(n, d)
             for a in product(*(alphabets[i][1:] for i in s))]
    D = len(tests)
    assert D == sum(prod(len(alphabets[i])-1 for i in s) for s in subsets(n, d))
    states = list(product(*alphabets))
    phi = {x: [prod(int(x[i] == y)-int(x[i] == alphabets[i][0]) for i, y in zip(s, a))
               for s, a in tests] for x in states}
    gram = [[sum(counts[x]*phi[x][i]*phi[x][j] for x in counts)
             for j in range(D)] for i in range(D)]
    coeffs = solve(gram, [sum(counts.values())] + [0]*(D-1))
    w = {x: sum(u*v for u, v in zip(coeffs, row)) for x, row in phi.items()}
    change = max(abs(v-1) for v in w.values())
    assert change <= eps*H/(1-eps*H) and min(w.values()) > 0
    exact = Counter({x: h*w[x] for x, h in counts.items()})
    assert sum(exact.values()) == sum(counts.values())
    assert marginals_error(exact, alphabets, d) == 0
    print("  inputs", sum(counts.values()), "support", len(counts), "of", len(states),
          "basis", D, "H", H, "eps", eps, "max change", float(change))
    return exact, w


def parity():
    alphabets = [(0, 1)]*6
    counts = Counter({x: 100 for x in product(*alphabets) if sum(x) % 2 == 0})
    counts[(0,)*6] += 1
    exact, w = correction(counts, alphabets, 2)
    assert marginals_error(counts, alphabets, 4) == F(15, 3201)
    for x, v in w.items():
        a = 6-2*sum(x)
        K = 1+a+(a*a-6)//2
        assert v == F(3201, 3200)*(1-F(K, 3222))
    assert marginals_error(exact, alphabets, 3) > 0
    assert len(exact) == 32
    # One set of weights simultaneously permits all fixed-coordinate choices.
    for i, val in product(range(6), range(2)):
        subset = Counter({x[:i]+x[i+1:]: h for x, h in exact.items() if x[i] == val})
        assert sum(subset.values()) == F(3201, 2)
        assert marginals_error(subset, alphabets[1:], 1) == 0
    print("  support weights by Hamming weight:",
          [(a, w[(1,)*a+(0,)*(6-a)]) for a in range(0, 7, 2)])
    print("  all 12 one-coordinate conditions preserve degree one.",
          "degree-three relative error", marginals_error(exact, alphabets, 3))


def class_table(p, q, keep_off_diagonal):
    """Use x -> x^(2p). Zero in the quotient is encoded by 1, nonunits by 0."""
    m = (q-1)//(2*p)
    assert q == 2*p*m+1 and prime(p) and prime(q) and q % 8 in (1, 7)
    z = 2
    c = pow(2, -p, q)
    labels = (1, 3**12)
    ts = [a*b*pow(h, -2, q) % q for a, b, h in product(labels, repeat=3)
          if not a == b == h]
    y = [0]+[c*pow(v, -2*p, q) % q for v in range(1, q)]
    assert Counter(y[1:]) == {a: 2*p for a in set(y[1:])}
    assert len(set(y[1:])) == m
    result = [0]
    for v in range(1, q):
        # The j-th character has order m/gcd(j,m).
        keep = all(pow(y[v], j, q) == pow(c, j, q)
                   for j in range(m) if m//gcd(j, m) <= z)
        if keep_off_diagonal:
            keep &= all((pow(2*(v*t)**2, p, q) == 1) == (pow(2*t*t, p, q) == 1)
                        for t in ts)
        result.append(y[v] if keep else 0)
    return result, tuple(sorted(set(result)-{0}))


def odd_segment(keep_off_diagonal):
    pairs = ((5, 41), (13, 79), (17, 103), (11, 353))
    tables, alphabets = zip(*(class_table(p, q, keep_off_diagonal) for p, q in pairs))
    size = 200003
    assert size < prod(q for p, q in pairs)
    counts = Counter()
    for j in range(size):
        x = tuple(row[(2*j+1) % len(row)] for row in tables)
        if all(x):
            counts[x] += 1
    print("CRT model, off-diagonal fixed =", keep_off_diagonal,
          "alphabets", [len(a) for a in alphabets])
    correction(counts, alphabets, 1)
    # Preselect the first target and insist the final coordinate be a miss.
    assert 9 in alphabets[0] and 1 in alphabets[-1]
    allowed = alphabets[1:-1]+(tuple(x for x in alphabets[-1] if x != 1),)
    conditioned = Counter({x[1:]: n for x, n in counts.items() if x[0] == 9 and x[-1] != 1})
    print("  recomputing after one full class and one miss:")
    correction(conditioned, allowed, 1)


def clipped():
    """Match the first-hit record AND any single class with one weight."""
    pairs = ((5, 31), (13, 79), (17, 103))
    tables, alphabets = zip(*(class_table(p, q, False) for p, q in pairs))
    period = prod(q for p, q in pairs)
    size = period - 751
    assert all(len(a) == 3 and 1 in a for a in alphabets)
    # Count the prefix by subtracting the omitted suffix from one full CRT
    # period. This avoids making any random independence assumption.
    full = prod(2*p for p, q in pairs)
    counts = Counter({x: full for x in product(*alphabets)})
    for t in range(size, period):
        x = tuple(row[(2*t+1) % len(row)] for row in tables)
        if all(x):
            counts[x] -= 1
    total = sum(counts.values())
    rec = lambda x: next((i for i, v in enumerate(x) if v == 1), 3)
    result = Counter()
    print("Joint first-hit and one-class model:", size, "odd inputs.")
    for j in range(4):
        allowed = tuple(tuple(v for v in vals if (i < j and v != 1) or
                              (i == j and v == 1) or i > j)
                        for i, vals in enumerate(alphabets))
        sub = Counter({x: n for x, n in counts.items() if rec(x) == j})
        assert set(sub) == set(product(*allowed))
        _, w = correction(sub, allowed, 1)
        mass = F(prod(map(len, allowed)), prod(map(len, alphabets)))
        ratio = mass*total/sum(sub.values())
        for x, n in sub.items():
            result[x] = n * w[x]*ratio
    assert sum(result.values()) == total and min(result.values()) > 0
    for j in range(4):
        for i, vals in enumerate(alphabets):
            for a in vals:
                got = sum(n for x, n in result.items() if rec(x) == j and x[i] == a)
                want = F(sum(rec(x) == j and x[i] == a for x in product(*alphabets)), 27)
                assert got / total == want
    print("  All 36 joint atoms exact, max change",
          float(max(abs(result[x]/counts[x]-1) for x in result)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required. Omit -O.")
    period_checks()
    window_checks()
    check_box(2, 10, 11, 3)
    check_box(3, 7, 13, 3)
    sharp_support()
    scalar_checks()
    parity()
    odd_segment(False)
    odd_segment(True)
    clipped()
