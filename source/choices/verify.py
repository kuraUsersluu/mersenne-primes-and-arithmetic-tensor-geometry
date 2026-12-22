"""Check the ordered choices and the matching examples in the article."""
from itertools import combinations, permutations, product
ORDERS = range(1, 8)
D = 9 * 2**22


def multiply(left, right):
    coefficients = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            coefficients[i + j] += x * y
    return coefficients


def evaluate(a, x):
    return sum(c * x**i for i, c in enumerate(a))


def moment(a, i):
    return sum(x * 2**(i*j) for j, x in enumerate(a))


def four_orders():
    """Verify the witnesses at every sequence of four orders, including repeats."""
    base = [0, 37978112, 100864, 0, 15991, 0, 1]
    initial = 38094968
    top = {4, 5, 6, 7}

    def reply_source(prefix):
        used = set()
        for a in prefix[:3]:
            if a in top:
                used.add(a)
                continue
            # Add the largest unused orders until two have been chosen.
            rest = sorted(top - used, reverse=True)
            j, k = sorted(list(used) + rest[:2-len(used)])
            delta = multiply(multiply([0, -7, 0, 7], [2**j, -1]), [2**k, -1])
            return [u + v for u, v in zip(base, delta + [0])]
        return base

    checked = 0
    for orders in product(ORDERS, repeat=4):
        F = reply_source(orders)
        assert F[0] == 0 and min(F) >= 0 and sum(F) == initial
        chosen = set(orders)
        for i in reversed(ORDERS):
            if len(chosen) == 4:
                break
            chosen.add(i)
        H = [9,-8,-1]
        for i in chosen:
            H = multiply(H, [2**i, -1])
        G = [x+y for x,y in zip(F,H)]
        assert min(G) >= 0 and sum(G) == initial and G[0] > 0 and G[0] % 36 == 0
        for k, i in enumerate(orders, 1):
            assert moment(F,i) == moment(reply_source(orders[:k]),i) == moment(G,i)
        checked += 1
    assert checked == 2401
    print("Verified all 2401 sequences of orders, including repetitions.")

    def expand(roots, a):
        for u in roots:
            a = multiply(a, [u,-1])
        return a
    J = (16, 32, 64, 128)
    q = [9, -3, -2, -1, -2, -1]
    assert 3*D-1+346000*128**3+232*128**5 < 2**43 < 128**7
    assert expand(J, [9,-8,-1]) == [D,-37978112,-100864,346000,-15991,232,-1]
    for r, h2, h5 in [([9,-9,0],3536640,-9), ([0,-1,1],2473984,-233)]:
        h = expand((8,32,64,128),r)
        assert (h[2],h[5]) == (h2,h5)
    assert 466-45 > 255 and 3536640-2473984 == 1062656 > 346232
    corners = product((2,8), (4,32), (8,64), (16,128))
    assert [sum(max(0,x) for x in expand(a,q)[1:]) for a in corners] == [
        4481,30465,25603,170419,17063,102295,68191,315663,
        4361,20132,10996,83796,8700,62684,52716,345036]
    checked = 0
    for a in combinations([2**i for i in range(1,8)],4):
        h = expand(a, [9,-8,-1] if a == J else q)
        E = sum(max(0,x) for x in h[1:])
        assert E <= 346232 and (a == J or E <= 345036)
        F = [D] + [max(0,x) for x in h[1:]]
        F[1] += 346232-E
        G = [x-y for x,y in zip(F,h)]
        assert min(F) >= 0 and min(G) >= 0 and sum(F) == sum(G) == D+346232
        assert F[0] == D > G[0] and (F[0]-G[0])%36 == 0
        assert all(evaluate(F,x) == evaluate(G,x) for x in a)
        checked += 1
    assert checked == 35
    print("Verified the sixteen corners and all 35 fixed choices.")


def expand(orders, v):
    """Multiply a polynomial by the factors 2^i - X."""
    for i in orders:
        v = multiply(v, [2**i, -1])
    return v


def inequalities():
    """Check the coefficient identities and numerical inequalities in the proof."""
    top = (4, 5, 6, 7)
    K = expand(top, [1])
    T = expand((5, 6, 7), [1])
    L = expand((4, 5, 7), [1])
    assert K == [4194304, -491520, 17920, -240, 1]
    assert T == [262144, -14336, 224, -1]
    assert L == [65536, -6656, 176, -1]
    assert (sum(K), sum(T), sum(L)) == (3720465, 248031, 59055)
    assert D + 360753 < 11*sum(K)
    assert 2*D + 348625 < 21*sum(K)
    assert 491520 - 7*17920 - 241*20 == 361260 > 360753
    assert -3702784 + 9*473600 - 10*17680 - 20*240 == 378016 > 360753
    for d, r, n, w in [
        (3, [9,-8,-1], 346000, 14521),
        (4, [9,0,-8,-1], 348169, 12352),
        (5, [9,1,-1,-8,-1], 348401, 12120),
        (6, [9,1,0,-1,-8,-1], 348400, 12121),
    ]:
        h = multiply(K, r)
        assert sum(h) == 0 and h[d] == n and h[d+2] == 232
        assert all(x <= 0 for j, x in enumerate(h) if j not in (0, d, d+2))
        assert 360753 - n - 232 == w
    assert multiply(K, [18,2,0,-1,-1,-1,-7,-1,-8,-1])[10:] == [348393,-16001,232,-1]
    assert 360753 < 2*sum(T)
    assert 414*262144 + 360753 < 460*sum(T)
    assert 270*262144 + 360753 < 306*sum(T)
    assert 135*14753 + 128*560*414 < 128*262144
    assert 14753 + 14336 + 225*460 < 262144
    assert 360753 + 14336 + 225*460 < 2*262144
    assert multiply(T,[64,1]) == [16777216,-655360,0,160,-1]
    assert 14336*73 + 224*72 == 1062656
    assert 16777216 + 655360*2 - 161*306 > 84049 + 64*276673
    assert -262144 + 37*14336 - 225*306 > 84049
    assert 16777216 + 655360 - 161*306 > 14753 + 64*262900
    assert 2*655360 - 161*306 > 98833 + 64*14753
    assert 63*7 > 306
    assert 655360 - 161*460 > 65*2625
    assert 32*2625*24 + 348625 < 348393*30
    assert 348625 < 6*sum(L)
    assert multiply(L, [1,-1]) == [65536,-72192,6832,-177,1]
    assert 1727*65536 + 348625 < 2000*sum(L)
    assert 348625 + (6656+176+1)*2000 < 221*65536
    assert multiply(L, [16384,1664,125]) == [2**30,0,0,-555520,20336,-125]
    assert 555520*1727 + 20461*2000 < 2**30
    assert 16384*6832 + 1789*348625 + 555520*220 + 20461*2000 < 2**30
    assert 1048*65536 + 348625 < 1175*sum(L)
    assert multiply(L, [416,11]) == [27262976,-2048000,0,1520,-11]
    assert 2048000 > 1531*1175
    assert -65536 + 11*6656 + 18*176 == 10848
    print("Checked the coefficient identities and bounds.")


def short_vectors(m, a0):
    """Independently enumerate the nonpositive coefficients below degree m."""
    def fill(j, n, v):
        if j == 1:
            if n == 0:
                yield [a0, -a0-1+sum(v)] + [-c for c in reversed(v)] + [1]
            return
        weight = 2**j - 2
        for c in range(n//weight+1):
            yield from fill(j-1, n-c*weight, v+[c])
    yield from fill(m-1, 2**m-2-a0, [])


def short_check():
    results = []
    for m in (5, 6):
        for a0 in range(18, 2**m-1, 18):
            vectors = list(short_vectors(m, a0))
            for v in vectors:
                assert sum(v) == evaluate(v, 2) == 0
            least = min(sum(max(0, x) for x in expand((5, 6, 7), v)[1:m])
                        for v in vectors)
            results.append((m, a0, len(vectors), least))
    assert results == [(5,18,3,13679), (6,18,22,13443), (6,36,8,12122), (6,54,2,45870)]
    print("Checked 35 short vectors. Minimum positive mass below m is 12122.")


def corrected(t, seq):
    """Supply replies using only requests seen so far, preserving earlier replies."""
    if t == D:
        F = [D, 0, 0, 0, 12122, 0, 348400, 0, 232, 0]
        r = 5
    else:
        F = [2*D] + [0]*10 + [348394, 0, 232, 0]
        r = 10
    earlier = set()
    for i in seq[:3]:
        if t == D:
            if i in (3, 4):
                break
            keep = i in (5, 6, 7)
        else:
            requests = earlier | {i}
            keep = requests <= {4, 5, 6, 7} or requests <= {3, 5, 6, 7}
        if keep:
            earlier.add(i)
            continue
        for j in (7, 6):
            if len(earlier) < 2:
                earlier.add(j)
        a, b = sorted(earlier)
        n = 2 if t == D else 11 if a == 3 else 6 if a == 4 else 4
        for k, c in enumerate(expand((a, b), [n, -n]), r):
            F[k] += c
        break
    return F


def row(t, I):
    code = int(''.join(map(str, sorted(I))))
    if t == D:
        if code == 4567:
            return [9,1,0,-1,-8,-1]
        if code == 1567:
            return [18,-4,-7,-4,-2,-1]
        if code in (1257,1267):
            return [9,0,-3,-3,-2,-1]
        if code in (1347,1356,1357,1367,1456,1457,1467):
            return [9,-2,-3,-2,-1,-1]
        return [9,1,-3,-4,-2,-1]
    if code == 4567:
        return [18,2,0,-1,-1,-1,-1,-6,-1,-8,-1]
    if code in (1234,1235,1236,1237):
        return [9,7,4,2,0,-6,-6,-4,-3,-2,-1]
    if code in (1245,1246,1247,1256,1257,1267,1345,1346,3567):
        return [9,1,-1,-1,-1,-1,-1,-1,-1,-2,-1]
    return [9,0,-1,-1,-1,-1,-1,-1,-1,-1,-1]


def adaptive(t, M):
    uses = {}
    minima = {}
    for I in combinations(ORDERS, 4):
        R = row(t, I)
        key = tuple(R)
        uses[key] = uses.get(key, 0) + 1
        H = expand(I, R)
        low = list(map(min, zip(*(corrected(t, pi) for pi in permutations(I)))))
        assert len(H) == len(low)
        slack = min(x-max(y, 0) for x, y in zip(low, H))
        assert slack >= 0
        positive = min(x-y for j, (x,y) in enumerate(zip(low,H)) if j > 0 and y > 0)
        minima[key] = min(minima.get(key, positive), positive)
    assert sorted(uses.values()) == ([1,1,2,7,24] if t == D else [1,4,9,21])
    examples = (4567,1567,1257,1347,1234) if t == D else (4567,1234,1245,1356)
    reported = [minima[tuple(row(t, map(int, str(code))))] for code in examples]
    assert reported == ([0,0,34,21,2] if t == D else [0,81,2,1])
    count = 0
    distinct = 0
    for seq in product(ORDERS, repeat=4):
        I = set(seq)
        distinct += len(I) == 4
        for i in reversed(ORDERS):
            if len(I) < 4:
                I.add(i)
        F = corrected(t, seq)
        H = expand(I, row(t, I))
        assert len(F) == len(H) and 0 < H[0] <= t and H[0] % 36 == 0
        G = [x-y for x, y in zip(F, H)]
        assert min(F) >= 0 and min(G) >= 0 and sum(F) == sum(G) == t + M
        assert F[0] == t > G[0] and F[0] % 36 == G[0] % 36
        for k, i in enumerate(seq, 1):
            assert moment(F, i) == moment(corrected(t, seq[:k]), i) == moment(G, i)
        count += 1
    assert count == 2401 and distinct == 840
    print(f"t={t}, M={M}. Checked {count} sequences, {distinct} without repetition.")


def higher():
    for t, M, main in [(3*D,333584,[27,3,-7,-13,-9,-1]),
                       (4*D,333577,[36,1,-14,-13,-9,-1])]:
        maxima = [0, 0, 0]
        for I in combinations(ORDERS, 4):
            R = (main if I == (4,5,6,7) else [18,-11,-6,-1] if I == (3,5,6,7)
                 else [9,-3,-2,-1,-2,-1])
            H = expand(I, R)
            E = sum(max(0, x) for x in H[1:])
            assert sum(H) == 0 and 0 < H[0] <= t and H[0] % 36 == 0 and E <= M
            F = [t] + [max(0, x) for x in H[1:]]
            F[1] += M - E
            G = [x-y for x,y in zip(F,H)]
            assert min(G) >= 0 and sum(G) == sum(F) == t+M
            assert all(moment(F,i) == moment(G,i) for i in I)
            if I == (4,5,6,7):
                assert E == M and (H[6], H[8]) == (M-231, 231)
            elif I == (3,5,6,7):
                assert E == 282860
            else:
                maxima[I[0]-1] = max(maxima[I[0]-1], E)
        assert maxima == [315663, 289476, 195756]
        print(f"t={t}, M={M}. Checked all 35 fixed choices.")


if __name__ == "__main__":
    four_orders()
    inequalities()
    short_check()
    adaptive(D, 360754)
    adaptive(2*D, 348626)
    higher()
