"""Integer block counts and rational enclosures for the entropy bound.

Run with Python 3.10 or later. No floating-point arithmetic is used.
"""

from fractions import Fraction as F
from math import comb, factorial, prod


def require(test):
    if not test:
        raise ArithmeticError("failed inequality")


def blocks():
    for j, (k, ell, count) in enumerate(((1, 0, 2), (2, 0, 4), (0, 1, 9),
                                        (0, 1, 12), (1, 1, 28), (1, 1, 34),
                                        (2, 1, 76), (0, 2, 276))):
        require(2**j < count == 2**k * comb(3*j + 3 - k, ell))
        require(2*k + 4*ell <= j + 3)
    for a, b, ell in ((24, 8, 2), (238, 85, 17), (1800, 650, 125)):
        require(prod(a-i for i in range(ell)) >= 2**b * factorial(ell))
        print(f"choose({a},{ell}) >= 2^{b}")


def log_interval(x):
    z = (x-1) / (x+1)
    require(abs(z) <= F(1, 3))
    value = 2 * sum(z**(2*j+1)/(2*j+1) for j in range(20))
    error = 2 * F(1, 3)**41 / (41 * (1-F(1, 9)))
    require(error < F(2, 10**21))
    return value-error, value+error


def difference(t):
    # (H_2(t) - (1-2t)^2/2) log 2
    low, high = F(0), F(0)
    for factor, x in ((4*t-(1-2*t)**2/2, F(2)), (-t, 16*t), (t-1, 1-t)):
        a, b = log_interval(x)
        low += min(factor*a, factor*b)
        high += max(factor*a, factor*b)
    return low, high


def entropy():
    left, right = F("0.0707122352817"), F("0.0707122352818")
    require(difference(left)[1] < -F(145, 10**15))
    require(difference(right)[0] > F(231, 10**15))
    require(F("0.42219460668316") < 1/(2+(1-2*left)**2/2))
    require(1/(2+(1-2*right)**2/2) < F("0.42219460668320"))
    print("0.0707122352817 < rho < 0.0707122352818")
    print("0.42219460668316 < 1/(2+alpha) < 0.42219460668320")


def binary_entropy(t, j):
    # H_2(t) = j*t - (t log(2^j*t) + (1-t) log(1-t))/log(2)
    a, b = log_interval(t * 2**j)
    c, d = log_interval(1-t)
    e, f = log_interval(F(2))
    lo, hi = -t*b - (1-t)*d, -t*a - (1-t)*c
    require(lo > 0 and e > 0)
    return j*t + lo/f, j*t + hi/e


def linear_programming():
    delta, u = F("0.1270562"), F("0.158")
    require(0 < u < 1-2*delta)
    x, y = u**2, u**2 + 2*delta*(1+u)
    p, q = F("0.006280444"), F("0.087454899")
    require(x == F("0.024964") < 4*p*(1-p))
    require(4*q*(1-q) < y == F("0.3192261592"))
    upper, lower = F("0.054973185"), F("0.427917057")
    require(binary_entropy(p, 7)[1] < upper)
    require(binary_entropy(q, 4)[0] > lower)
    require(1 + upper - lower == F("0.627056128") < F(1, 2) + delta)
    require(1/(F(5, 2) - delta) == F(5000000, 11864719) < F("0.42141749"))
    print("MRRW bound < 0.627056128, subrank slope <= 5000000/11864719 < 0.42141749")


if __name__ == "__main__":
    blocks()
    entropy()
    linear_programming()
