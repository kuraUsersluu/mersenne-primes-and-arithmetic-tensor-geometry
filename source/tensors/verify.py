"""Necessary support test for the monomial matrix construction in the proposition on three singleton blocks.

No external dependencies. Run python verify.py.
The two common entries of A and B are translated to 0,v and scaled by a
unit so v is a proper positive divisor of m. Simultaneous translation by
h shifts F by -h and G by h, leaving E, P and Q unchanged. Unit scaling
permutes every frequency, preserving all set tests. There is no symmetry
reduction on F,G. For each F we allow the entire largest admissible G.
"""
from itertools import combinations
from collections import Counter

def check(m):
    whole=set(range(m))
    nLists=nF=nCovers=0
    for v in range(1,m):
        if m%v: continue
        for x in whole-{0,v}:
            A=(0,v,x)
            for y in whole-{0,v,x}:
                B=(0,v,y)
                E={(a-b)%m for a in A for b in B}
                if len(E)!=8: continue
                nLists+=1
                possibleF=whole-{(e-a)%m for e in E for a in A}
                possibleG=whole-{(e+b)%m for e in E for b in B}
                # Q cannot meet P. For each f in F this forbids a+f+b.
                forbidden={f:{(a+f+b)%m for a in A for b in B} for f in possibleF}
                for size in range(1,len(possibleF)+1):
                    for F in combinations(possibleF,size):
                        nF+=1
                        G=possibleG.difference(*(forbidden[f] for f in F))
                        if len(G)*len(F)<8: continue
                        if E.issubset({(f+g)%m for f in F for g in G}):
                            nCovers+=1
    return nLists,nF,nCovers

def witness(m=None):
    red=(lambda x:x) if m is None else (lambda x:x%m)
    A=(0,2,5)
    B=(0,2,1)
    F=(6,8)
    G=(-8,-7,-4,-3)
    E=Counter(red(a-b) for a in A for b in B)
    P={red(a+f) for a in A for f in F}
    Q={red(g-b) for b in B for g in G}
    assert E[0]==2 and len(E)==8
    assert P.isdisjoint(E) and Q.isdisjoint(E) and P.isdisjoint(Q)
    assert Counter(red(g+f) for g in G for f in F)==Counter(E.keys())
    return sorted(E),sorted(P),sorted(Q)

if __name__=='__main__':
    total=[0,0,0]
    print('m   list pairs   F sets   covers')
    for m in range(8,24):
        num=check(m)
        print(m,*num,flush=True)
        assert num[2]==0
        total=[a+b for a,b in zip(total,num)]
    if total != [3504, 431924, 0]:
        raise ArithmeticError(total)
    print('Total',*total)
    for m in [None,24,25,26,27,28,29,30]:
        print(m,witness(m))
