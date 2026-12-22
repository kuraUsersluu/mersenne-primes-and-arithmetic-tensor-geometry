"""Verify the finite counts of Mersenne primes by exact integer arithmetic.

    python recheck.py             check the divisors and a short set of tests
    python recheck.py --listed    also test all 30 positive entries
    python recheck.py --full      recompute all 2469 remaining residues
    python recheck.py --range 3 65536   check every remaining p in [3,65536)

All modes check every row of divisors.csv, regardless of the current directory.
Only --full certifies the complete table in one run. It can take many hours.
The optional gmpy2 package speeds up the recurrence. No network access is used.
"""
import argparse
import csv
from math import isqrt
from pathlib import Path

try:
    from gmpy2 import mpz
except ImportError:
    mpz = int


ENDPOINTS = (3, 4, 16, 256, 65536, 132050, 163794, 216092)
# Odd primes p, exponents with a known proper divisor, remaining tests, zeros.
COUNTS = ((1, 0, 1, 1), (4, 0, 4, 3), (48, 0, 48, 7),
          (6488, 5898, 590, 15), (5789, 5018, 771, 3),
          (2666, 2268, 398, 0), (4295, 3638, 657, 1))
LISTED = {3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279, 2203,
          2281, 3217, 4253, 4423, 9689, 9941, 11213, 19937, 21701, 23209,
          44497, 86243, 110503, 132049, 216091}


def odd_primes(limit):
    flags = bytearray([1]) * limit
    for d in range(2, isqrt(limit - 1) + 1):
        if flags[d]:
            for n in range(d * d, limit, d):
                flags[n] = 0
    return {p for p in range(3, limit, 2) if flags[p]}


def proper_divisors(primes):
    seen = set()
    with Path(__file__).with_name('divisors.csv').open(encoding='ascii', newline='') as stream:
        rows = csv.reader(stream)
        if next(rows) != ['p', 'q']:
            raise ValueError('Unexpected column headings')
        for row in rows:
            p, q = map(int, row)
            if p in seen or p not in primes:
                raise ValueError(f'Unexpected or repeated exponent {p}')
            if not (1 < q < (1 << p) - 1 and pow(2, p, q) == 1):
                raise ArithmeticError(f'Invalid proper divisor at p = {p}')
            seen.add(p)
    return seen


def lucas_lehmer(p):
    m = (mpz(1) << p) - 1
    s = mpz(4)
    for _ in range(p - 2):
        t = s * s - 2
        # Write t as a multiple of 2^p plus a remainder. Since 2^p = 1
        # modulo m and -2 <= t < m^2, one final subtraction suffices.
        s = (t & m) + (t >> p)
        if s >= m:
            s -= m
    if not 0 <= s < m:
        raise ArithmeticError(f'Residue out of range at p = {p}')
    return int(s)


def verify():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--full', action='store_true')
    modes.add_argument('--listed', action='store_true')
    modes.add_argument('--range', type=int, nargs=2, metavar=('LOW', 'HIGH'))
    args = parser.parse_args()
    primes = odd_primes(ENDPOINTS[-1])
    covered = proper_divisors(primes)
    remaining = primes - covered
    if not LISTED <= remaining:
        raise ArithmeticError('Listed exponents conflict with the witnesses or the prime sieve')
    print(f'Verified {len(covered)} proper divisors. {len(remaining)} residues remain.')
    for low, high, expected in zip(ENDPOINTS, ENDPOINTS[1:], COUNTS):
        sub = {p for p in primes if low <= p < high}
        tally = len(sub), len(sub & covered), len(sub & remaining), len(sub & LISTED)
        if tally != expected:
            raise ArithmeticError((low, high, tally, expected))
    tests = {p for p in remaining if p < 256 or p == 23209}
    if args.full:
        tests = remaining
    elif args.listed:
        tests |= LISTED
    elif args.range:
        low, high = args.range
        if not 3 <= low < high <= ENDPOINTS[-1]:
            parser.error('Use an interval with 3 <= LOW < HIGH <= 216092')
        tests = {p for p in remaining if low <= p < high}

    zeros = []
    for i, p in enumerate(sorted(tests), 1):
        zero = lucas_lehmer(p) == 0
        if zero:
            zeros.append(p)
        if zero != (p in LISTED):
            raise ArithmeticError(f'Unexpected Lucas-Lehmer result at p = {p}')
        if i % 50 == 0 or i == len(tests):
            print(f'{i}/{len(tests)} residues checked through p = {p}', flush=True)
    print('Zeros in this run:', zeros)
    if tests == remaining:
        print('All exponents checked. Counts:', [row[-1] for row in COUNTS])
    else:
        print(f'Partial run. {len(remaining - tests)} residues were not recomputed.')
        print('Use --full to verify all intervals.')


if __name__ == '__main__':
    verify()
