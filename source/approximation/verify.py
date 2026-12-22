"""Finite rational checks for the optimal errors for nonzero queries.

All examples are finite products of cyclic groups, not prime samples.
Python >= 3.9, standard library, run without -O.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, isqrt, prod


M, z = 72, 2
ms_B = (13, 17)
ms_D = (5, 9, 11)
ms_ext = (3,)*5
ms = ms_B+ms_D+ms_ext
F0 = sum(F(1,m) for m in ms)


def projections(m, labels):
    return {(a+b-2*h) % m for a,b,h in product(labels, repeat=3) if not a == b == h}


U_B = tuple(projections(m, (0,1,3)) for m in ms_B)


def check_sets():
    assert len(ms_D) > len(ms_B)
    assert all(M < 6*m and 4*m <= M for m in ms_B)
    assert all(M < 24*m and 6*m <= M for m in ms_D)
    assert all(m % 2 and z == 2 for m in ms)
    for m, U in zip(ms_B, U_B):
        assert len(U) >= 3 and 0 not in U and len(U) < m-1 and 5 not in U
    for m, t in zip(ms_B, ms_D):
        assert F(1, t-1) > F(1, m-1)
    print(f"B={ms_B}, D={ms_D}, allowed on B with off-diagonal tests:",
          [sorted(set(range(m))-U) for m,U in zip(ms_B,U_B)])


def response(c, labels):
    assert len(c) == len(labels) == len(ms)
    assert all(0 < t < m for m,t in zip(ms,labels))
    return sum(x == t for x,t in zip(c,labels))-F0


def recover(c, i, excluded):
    # A total read is always taken before differencing. No single-coordinate
    # response enters the estimator. The common reference 1 is forbidden
    # under the off-diagonal tests on each of the two B-coordinates.
    base = [1]*len(ms)
    if excluded:
        assert 1 in U_B[i] and c[i] not in U_B[i]
    ref = response(c, base)
    D = []
    for t in range(1, ms[i]):
        s = list(base)
        s[i] = t
        D.append(response(c,s)-ref)
    k = ms[i]-1
    if excluded:
        return sum(D)
    return (k*sum(x*x for x in D)-sum(D)**2)/(k-1)


def check_recovery():
    checks = [0,0]
    for i,m in enumerate(ms_B):
        # With the reference equal to 1, all possible contributions from the
        # other coordinates are exhausted by counts from 0 to len(ms)-1.
        for t, count in product(range(m),range(len(ms))):
            c = [1]*count+[0]*(len(ms)-1-count)
            c.insert(i,t)
            assert recover(c,i,False) == int(t != 0)
            checks[0] += 1
            if t not in U_B[i]:
                assert recover(c,i,True) == int(t != 0)
                checks[1] += 1
    print(f"Strict summed reads: quadratic={checks[0]}, linear={checks[1]}.")


def patterns(d, limit, prefix=()):
    # Restricted growth strings encode set partitions. Moment values depend
    # only on these partitions by uniformity of the nonzero class.
    if len(prefix) == d:
        yield prefix
    else:
        for t in range(1, min(limit,1+max(prefix, default=0))+1):
            yield from patterns(d,limit,prefix+(t,))


def pair_law(m,t,b):
    w, wt = F(1,m-1), F(1,t-1)
    p = 1-b*w/wt
    assert 0 <= p <= 1
    law = {}
    for x,y in product(range(m),range(t)):
        px = (b*w if x else 1-b)
        py = (p*wt if y else 1-p)
        if px*py:
            law[x,y] = px*py
    assert sum(law.values()) == 1 and all(int(x != 0) == b for x,y in law)
    return law


def check_moments():
    # For each d, save all pairs of moment values (at b=0 and b=1).
    pair_moments = []
    for m,t in zip(ms_B,ms_D):
        laws = [pair_law(m,t,b) for b in (0,1)]
        moments, counts = [], []
        for d in range(5):
            seen = set()
            count = 0
            for labels in product(patterns(d,m-1),patterns(d,t-1)):
                S = tuple(zip(*labels))
                def moment(law):
                    return sum(p*prod(int(x == a)+int(y == c) for a,c in S)
                               for (x,y),p in law.items())
                v = tuple(moment(law) for law in laws)
                seen.add(v)
                if d < 2:
                    assert v[0] == v[1] == (1 if d == 0 else F(1,t-1))
                count += 1
            moments.append(seen)
            counts.append(count)
        assert counts == [1,1,4,25,225]
        assert any(x != y for x,y in moments[2])
        pair_moments.append(moments)
    tests = 0
    for d1,d2 in product(range(5),repeat=2):
        if d1+d2 > 4:
            continue
        for u,v in product(pair_moments[0][d1],pair_moments[1][d2]):
            values = [u[b]*v[c] for b,c in product((0,1),repeat=2)]
            if d1+d2 <= 1:
                assert len(set(values)) == 1
            if d1+d2 <= 3:
                assert values[0]-values[1]-values[2]+values[3] == 0
            tests += 1
    print("Moments: 512 local equality-pattern tests,", tests, "joint value tests.")


def check_conditional_design():
    # The fifth remaining coordinate is determined by the first four and
    # the specified classes in B,D. Its full conditional support changes.
    for phase in range(3):
        support = [x for x in product(range(3), repeat=5) if sum(x) % 3 == phase]
        assert len(support) == 81
        for d in range(5):
            for I in combinations(range(5),d):
                cnt = Counter(tuple(x[i] for i in I) for x in support)
                assert len(cnt) == 3**d and set(cnt.values()) == {3**(4-d)}
    print("Three distinct conditional supports of 81 classes share all marginals through order 4.")


def affine_minimax(f):
    delta = f[0]-f[1]-f[2]+f[3]
    a = [y - F(delta*s,4) for y,s in zip(f,(1,-1,-1,1))]
    assert a[0]-a[1]-a[2]+a[3] == 0
    return max(abs(x-y) for x,y in zip(f,a))


def check_functions():
    for f in product(range(-2,3),repeat=4):
        mid = F(max(f)+min(f),2)
        assert max(abs(mid-y) for y in f) == F(max(f)-min(f),2)
        assert affine_minimax(f) == F(abs(f[0]-f[1]-f[2]+f[3]),4)
    for name, f in (("A_B",(2,1,1,0)), ("H_B",(1,1,1,0))):
        E = (F(max(f)-min(f),2),affine_minimax(f),F(0))
        low = tuple(E[d//2] for d in range(5))
        excluded = tuple(E[min(d,2)] for d in range(5))
        print(name, "d=0..4, low:", *low, "with off-diagonal tests:", *excluded)
    assert affine_minimax((2,1,1,0)) == 0
    assert affine_minimax((1,1,1,0)) == F(1,4)


def check_disjoint_groups():
    # Lower witness on each group: a uniform singleton hit versus a mixture
    # of the empty and full hit sets with the same marginal means.
    masks = [(1,), (2,), (1,2,3), (2,3,4), (0,1,4,2)]
    for sizes in masks:
        active = [d for d in sizes if d]
        target = sum(F(d-1,2*d) for d in active)
        errs = []
        for bits in product((0,1),repeat=sum(sizes)):
            at, value, approx = 0,0,F(0)
            for d in active:
                hits = d-sum(bits[at:at+d])
                at += d
                value += int(hits>0)
                approx += F(d-1,2*d)+F(hits,d)
            errs.append(value-approx)
        assert min(errs) == -target and max(errs) == target
        split = F(0)
        for d in active:
            singleton = [tuple(int(i == j) for j in range(d)) for i in range(d)]
            for j in range(d):
                assert sum(F(x[j],d) for x in singleton) == F(1,d)
            split += 1-F(1,d)
        assert split == 2*target
    print("Affine H_B lower and upper witnesses agree on", len(masks), "group partitions.")


def lagrange(nodes,x):
    return [prod((F(x-v,t-v) for v in nodes if t != v),start=F(1)) for t in nodes]


def best_OR(s,r):
    if r >= s:
        return F(0), [F(int(t != 0)) for t in range(s+1)], [F(1)]+[F(0)]*s, [F(1)]+[F(0)]*s
    best = None
    for T in combinations(range(1,s+1),r+1):
        coeff = lagrange(T,0)
        M = sum(map(abs,coeff))
        if best is None or M < best[0]:
            best = (M,T,coeff)
    M,T,coeff = best
    signs = [1 if v > 0 else -1 for v in coeff]
    P = [sum(a*b for a,b in zip(signs,lagrange(T,t))) for t in range(s+1)]
    assert P[0] == M and all(abs(v) <= 1 for v in P[1:])
    E = 1/(1+M)
    approx = [1-E*v for v in P]
    assert max(abs(v-int(t > 0)) for t,v in enumerate(approx)) == E
    dual = [F(-1)] + [F(0)]*s
    for t,v in zip(T,coeff):
        dual[t] = v
    plus  = [2*E*max(F(0), v) for v in dual]
    minus = [2*E*max(F(0),-v) for v in dual]
    assert sum(plus) == sum(minus) == 1 and minus[0]-plus[0] == 2*E
    for k in range(r+1):
        assert sum(comb(t,k)*(plus[t]-minus[t]) for t in range(s+1)) == 0
    return E,approx,plus,minus


def check_all_degrees():
    rows = 0
    for s in range(1,11):
        for r in range(s+1):
            E,_,_,_ = best_OR(s,r)
            if r == 0:
                assert E == F(1,2)
            if r == 1:
                assert E == F(s-1,2*s)
            if r == s-1:
                assert E == F(1,2**s)
            rows += 1
    sizes = (2,3,4)
    for r in range(max(sizes)+1):
        block = [best_OR(s,r) for s in sizes]
        optimum = sum(row[0] for row in block)
        plus,minus = {},{}
        errors = []
        for counts in product(*(range(s+1) for s in sizes)):
            plus[counts] = prod(row[2][t] for t,row in zip(counts,block))
            minus[counts] = prod(row[3][t] for t,row in zip(counts,block))
            f = sum(t>0 for t in counts)
            approx = sum(row[1][t] for t,row in zip(counts,block))
            errors.append(f-approx)
        assert max(map(abs,errors)) == optimum
        assert sum((plus[C]-minus[C])*sum(t>0 for t in C) for C in plus) == 2*optimum
        for powers in product(*(range(s+1) for s in sizes)):
            if sum(powers) <= r:
                # Under uniform conditional hit sets the moment is divided
                # by a fixed product of binomial coefficients on both sides.
                assert sum((plus[C]-minus[C])*prod(comb(t,k) for t,k in zip(C,powers))
                           for C in plus) == 0
        print("H_B with block sizes (2,3,4), r=",r,"error",optimum)
    print("Exact OR upper/dual witnesses:",rows,"pairs (s,r).")


def kernel_squares(D):
    # Orthonormalization without radicals. An array stores the values of
    # one basis polynomial at 0..D, using 1..D for the inner product.
    orthogonal, values = [], []
    val = F(0)
    for r in range(D):
        P = [F(comb(x,r)) for x in range(D+1)]
        for Q,norm in orthogonal:
            c = sum(a*b for a,b in zip(P[1:],Q[1:]))/norm
            P = [a-c*b for a,b in zip(P,Q)]
        norm = sum(a*a for a in P[1:])
        assert norm > 0
        orthogonal.append((P,norm))
        val += P[0]**2/norm
        assert val == F(factorial(D-r-1)*factorial(D+r+1),factorial(D)**2)-1
        values.append(val)
    return values


def check_kernel_bounds():
    rows, bounds, estimates = 0, 0, 0
    for D in range(1,21):
        K2 = kernel_squares(D)
        rows += D
        for r in range(D):
            n = r+1
            N2 = max(n*n,D)
            t = isqrt(D*D//(16*N2))
            assert r+t < D
            assert K2[t] > F(D,16*N2)
            assert (1+K2[r+t]) <= 4*(1+K2[r])
            assert K2[r+t]/K2[t] <= 64*F(N2,D)*(1+K2[r])
            estimates += 1
        if D > 10:
            continue
        for r in range(D):
            E,_,_,_ = best_OR(D,r)
            M = 1/E-1
            assert K2[r] <= M*M
            assert 1+K2[r] <= 1/E**2 <= 81*F(max((r+1)**2,D),D)*(1+K2[r])
            for t in range(D-r):
                assert M*M*K2[t] <= K2[r+t]
                bounds += 1
    print("Kernel squares:", rows, "exact values,",bounds,"checks of the shifted upper bounds.")
    print("Uniform kernel comparison:",estimates,"degree-size pairs.")


def check_ordered():
    errors = {(D,r): best_OR(D,r)[0] for D in range(1,9) for r in range(9)}
    for D in range(1,8):
        for r in range(9):
            assert errors[D,r] <= errors[D+1,r]
    assert [sum(errors[D,r] for D in (2,3,3)) for r in range(4)] == [
        F(3,2), F(11,12), F(1,4), F(0)]
    cases = 0
    for N in range(1,6):
        h = sum(F(1,i) for i in range(1,N+1))
        for sizes in combinations_with_replacement(range(1,9), N):
            for r in range(9):
                e = [errors[D,r] for D in reversed(sizes)]
                lower = max(i*x for i,x in enumerate(e,1))
                assert lower <= sum(e) <= h*lower
                cases += 1
    print("Ordered error bounds:",cases,"lists and degrees.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    check_sets()
    check_recovery()
    check_moments()
    check_conditional_design()
    check_functions()
    check_disjoint_groups()
    check_all_degrees()
    check_kernel_bounds()
    check_ordered()
