"""Exact arithmetic for the finite inequalities in the paper on product sets."""
from fractions import Fraction as F


def log_bracket(x):
    y = (x - 1) / (x + 1)
    lower = 2 * sum(y ** (2*j + 1) / (2*j + 1) for j in range(30))
    return lower, lower + 2*y**61 / (61 * (1-y*y))


LOG2 = log_bracket(F(2))


def neg_p_log_p(p, scale):
    assert 0 < p <= 1
    x, j = p, 0
    while x < 1:
        x *= 2
        j -= 1
    low, high = log_bracket(x)
    low, high = -p*(high + j*LOG2[0]), -p*(low + j*LOG2[1])
    return (low*scale).__floor__(), (high*scale).__ceil__()


def entropy(masses):
    assert sum(masses) == 1
    scale = 10**26
    bounds = [neg_p_log_p(p, scale) for p in masses if p]
    return tuple(F(sum(row[j] for row in bounds), scale) for j in (0, 1))


def check_convolution(weights, t, low, high):
    denominator = weights[0] + 2 * sum(weights[1:])
    assert denominator == 10**17
    p = [F(v, denominator) for v in weights[:0:-1] + weights]
    r = [F(0) for _ in range(2*len(p)-1)]
    for i, x in enumerate(p):
        for j, y in enumerate(p):
            r[i+j] += x*y
    t = F(t)
    assert 2*sum(abs(i-len(p)//2)*v for i,v in enumerate(p)) == t
    a,b = entropy(p)
    c,d = entropy(r)
    assert F(low) < 4*(2*a-d)/t <= 4*(2*b-c)/t < F(high)
    print("The normalized entropy for this law lies in", (low, high))


def check_finite_cases():
    for m, expected in enumerate([1,F(10,27),F(101,432),F(9213,50000)], start=2):
        t = F(2,m-1)
        assert min((m-r)*t - (1+r*t/m)**m + (1+t)**r for r in range(1,m)) == expected
    check_convolution(
        [73747897680643112,12270858380254152,821384390567748,32872148556416,
         916585634377,19325644220,324472757,4495485,52749,535,5],
        "0.56064034226197192","3.41114841212828447","3.41114841212828448")
    # The entropy increase required in the example for the threshold.
    p = [F(i, 6) for i in (1, 4, 1)]
    r = [F(0) for _ in range(5)]
    for i, x in enumerate(p):
        for j, y in enumerate(p):
            r[i+j] += x*y
    assert r == [F(i, 36) for i in (1, 8, 18, 8, 1)]
    # Exponentiate 36 times the proposed identity
    # 2 H(p) - H(r) - (2/3) log 2 = (1/2) log (9/8).
    ratio = F(1, 2**24)
    for x in p:
        ratio /= x**int(72*x)
    for x in r:
        ratio *= x**int(36*x)
    assert ratio == F(9, 8)**18
    print("The threshold example and all small cases are exact.")


if __name__ == "__main__":
    check_finite_cases()
