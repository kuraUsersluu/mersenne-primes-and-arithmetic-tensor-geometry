// Count prime exponents p for which we find a proper divisor kp+1
// of 2^p-1 with even k from 2 through 8192. No factor table is required.
// A C++17 compiler suffices. Example: c++ -O3 -std=c++17 bound.cpp -o bound
// Use -DPORTABLE to select ordinary 64-bit arithmetic explicitly.
// Run: bound LOW HIGH on [LOW,HIGH), or bound for [65536,4294967296).
// The output is: LOW HIGH number_of_primes number_with_proper_divisors.

#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

using U = unsigned long long;
static_assert(ULLONG_MAX == 18446744073709551615ULL);
#if defined(__SIZEOF_INT128__) && !defined(PORTABLE)
#define USE_WIDE_PRODUCT
#endif
constexpr U first = 65536, last = 1ULL << 32;
constexpr U width = 1ULL << 20;
static bool composite[width], small[first];

// The prefix e of p is represented by r = 2^e B mod q.
// Use Montgomery reduction with B = 2^64 when double-width products
// are available. Otherwise set B = 1 and use ordinary residues.
static bool divides(U p, U top, U q) {
#ifdef USE_WIDE_PRODUCT
    using Wide = unsigned __int128;
    // Replacing v by v*(2-q*v) squares 1-q*v. Since q is odd,
    // six iterations starting at 1 give q*inverse = 1 mod B.
    U inverse = 1;
    for (int i=0; i<6; ++i) inverse *= 2 - q*inverse;
    U one = (0-q) % q;   // B mod q, by unsigned wraparound
#else
    U one = 1;
#endif
    U r = one;
    for (U bit = top; bit; bit /= 2) {
#ifdef USE_WIDE_PRODUCT
        // Choose 0 <= u < B so that t + u*q is a multiple of B.
        // Since r < q < 2^45 and u < B, the quotient is less than 2q.
        Wide t = Wide(r)*r;
        U u = (0-U(t))*inverse;
        r = U((t + Wide(u)*q) >> 64);
        if (r >= q) r -= q;
#else
        // Expand (a*2^15+b)^2 using only 64-bit integers.
        U a = r >> 15, b = r % 32768;
        U s = ((a*a % q)*32768 + 2*a*b) % q;
        r = (s*32768 + b*b) % q;
#endif
        if (p & bit) r = (r+r < q ? r+r : r+r-q);
    }
    return r == one;
}

static bool witness(U p) {
    U top = 1;
    while (2*top <= p) top *= 2;
    // Retain q = kp+1 congruent to 1 or -1 mod 8, and discard q
    // divisible by a small odd prime. Only a successful power test counts.
    U offsets[] = {p%4 == 1 ? 6ULL : 2ULL, 8};
    for (U a = 0; a < 8192; a += 8) {
        for (U d : offsets) {
            U q = (a+d)*p + 1;
            if (q%3 == 0 || q%5 == 0 || q%7 == 0 || q%11 == 0 ||
                q%13 == 0 || q%17 == 0 || q%19 == 0 || q%23 == 0 ||
                q%29 == 0 || q%31 == 0 || q%37 == 0 || q%41 == 0 ||
                q%43 == 0 || q%47 == 0) continue;
            if (divides(p, top, q)) return true;
        }
    }
    return false;
}

int main(int argc, char **argv) {
    U lo = first, hi = last;
    if (argc == 3) {
        for (int i = 1; i <= 2; ++i)
            if (argv[i][strspn(argv[i], "0123456789")]) return 2;
        lo = strtoull(argv[1], nullptr, 10);
        hi = strtoull(argv[2], nullptr, 10);
    }
    if ((argc != 1 && argc != 3) || lo < first || lo >= hi || hi > last) {
        fprintf(stderr, "Use bound [LOW HIGH] with 65536 <= LOW < HIGH <= 4294967296.\n");
        return 2;
    }
    // All prime divisors needed for the sieve are below first.
    // Each multiple marked in [lo,hi) is greater than the prime itself.
    for (U d = 2; d*d < first; ++d)
        if (!small[d])
            for (U j = d*d; j < first; j += d) small[j] = true;
    U primes = 0, hits = 0;
    for (U a = lo; a < hi; a += width) {
        U b = a+width < hi ? a+width : hi;
        memset(composite, 0, sizeof composite);
        for (U d = 2; d*d < b; ++d)
            if (!small[d])
                for (U j = (a+d-1)/d*d; j < b; j += d) composite[j-a] = true;
        for (U p = a; p < b; ++p) {
            if (composite[p-a]) continue;
            ++primes;
            if (witness(p)) ++hits;
        }
    }
    printf("%llu %llu %llu %llu\n", lo, hi, primes, hits);
    if (lo == first && hi == last)
        return primes == 203273679 && hits >= 54707975 ? 0 : 1;
    return 0;
}
