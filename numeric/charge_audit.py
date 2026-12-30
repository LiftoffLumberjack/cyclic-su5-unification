"""Finite, additive SU(5) charge labels. Independent translation of the Physlib
predicates listed in the study, using only the Python standard library.
Run python3 charge_audit.py from this directory. No network access.
"""
import csv
from itertools import product, combinations
from math import gcd
from collections import Counter

def sums(n, *sets):
    return {sum(c) % n for c in product(*sets)}

def terms(n, d, u, F, T):
    # Each occurrence is an independent selection, with repetition allowed.
    s = lambda *xs: sums(n, *xs)
    goals = {'mu':s([d-u]), 'beta':s([-u],F), 'Lambda':s(F,F,T),
             'W1':s(F,T,T,T), 'W2':s([d],T,T,T), 'W4':s([d-2*u],F)}
    K = s([-f for f in F],T,T) | s([d+u],T)
    Y = s([-u],T,T) | s([d],F,T)
    return goals,K,Y

def evaluate(n,d,u,F,T):
    assert F and T
    goals,K,Y = terms(n,d,u,F,T)
    S = set.union(*goals.values())
    if 0 in K|S:
        return 0, ()
    # Method 1. Sum actual sets until the first hit or stabilization.
    reach = {0}
    hit = ()
    for depth in range(1,n+1):
        follow = reach | sums(n,reach,Y)
        if follow==reach:
            depth=None
            break
        reach = follow
        if not S.isdisjoint(reach):
            hit = tuple(term for term,g in goals.items() if g & reach)
            break
    else:
        raise RuntimeError("finite closure bound failed")
    # Method 2. Compare to quotient conditions, including K1/K2 implications.
    m = gcd(n,*Y)
    f,t = F[0],T[0]
    assert (u-2*t)%m==0 and (d+f+t)%m==0
    assert all((v-f)%m==0 for v in F) and all((v-t)%m==0 for v in T)
    safe = all(v%m for v in (f+3*t, f-2*t, 2*f+t, 5*t))
    assert safe == (depth is None)
    assert safe == all(x%m != 0 for x in S)
    return depth, hit

def subsets(xs):
    for i in range(1,len(xs)+1):
        yield from combinations(sorted(xs),i)

def scan(n, prune=True):
    # For fixed Higgs labels, a surviving rectangle F x T has every singleton
    # corner surviving. Adding labels cannot remove a violation. Recheck full
    # rectangles to catch mixed terms. No restriction on set sizes.
    R = range(n)
    for d,u in product(R,repeat=2):
        if prune:
            neighbors = {f:{t for t in R if evaluate(n,d,u,(f,),(t,))[0]
                         not in (0,1,2,3,4)} for f in R}
            fs = [f for f in R if neighbors[f]]
        else:
            fs = R
        for F in subsets(fs):
            ts = set.intersection(*(neighbors[f] for f in F)) if prune else R
            for T in subsets(ts):
                depth, hit = evaluate(n,d,u,F,T)
                if depth is None or depth>4:
                    yield (d,u,F,T), (depth,hit)

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]

def base(m):
    g=gcd(5,m)
    return (m-g)*(m-3)+g*(gcd(m,2)-1)

def exact_count(n):
    # Möbius inversion by divisor subtraction.
    primitive={}
    total=0
    for h in divisors(n):
        primitive[h]=(2**h-1)**2-sum(primitive[k] for k in divisors(h) if k<h)
        total+=base(n//h)*h**2*primitive[h]
    return total

def delayed(k):
    n=10*k+2
    return (n,(-3-2*k)%n,8*k,((1-2*k)%n,),(4*k,))

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run without -O so checks remain enabled")
    for k in range(1,41):
        assert evaluate(*delayed(k))==(5*k,('Lambda','W4'))
    for depth in range(1,41):
        n=10*(depth+1)
        assert evaluate(n,13,8,(n-7,),(4,))==(depth,('Lambda','W4'))
    for n in range(1,121):
        ok = (n==4 or n>=6)
        assert (exact_count(n)>0) == ok
        if ok:
            assert evaluate(n,n-1,2,(0,),(1,))[0] is None
        # Count singleton quotient assignments also allowing W3 directly.
        w=sum(all(v%n for v in (f+3*t, f-2*t, 2*f+t, 5*t))
              and (2*f-4*t)%n==0 for f,t in product(range(n),repeat=2))
        assert (w>0)==(n%2==0 and n not in (2,10))
    with open('counts.csv','w',newline='') as out, open('survivors.csv','w',newline='') as detailed:
        totals=csv.writer(out)
        rows=csv.writer(detailed)
        totals.writerow(['n','complete_spectra','pass_depth_4','safe_all_depths','formula','delayed'])
        rows.writerow(['n','d','u','F','T','first_failure_or_safe','terms_at_first_failure'])
        for n in range(1,13):
            survivors=dict(scan(n))
            if n<=6:
                assert survivors==dict(scan(n,False))
            if n==4 or n==6:
                with open('physlib_small.csv') as inp:
                    ref={(int(a['d']),int(a['u']),(int(a['f']),),(int(a['t']),)) for a in csv.DictReader(inp) if int(a['n'])==n}
                assert set(survivors)==ref
            if n in (1,2,3,5):
                assert not survivors
            hist=Counter(v[0] for v in survivors.values())
            assert hist[None]==exact_count(n)
            for (d,u,F,T),(depth,hit) in sorted(survivors.items()):
                rows.writerow([n,d,u,' '.join(map(str,F)),' '.join(map(str,T)),depth or 'safe',' '.join(hit)])
            summary=[n,n*n*(2**n-1)**2,len(survivors),hist[None],exact_count(n),len(survivors)-hist[None]]
            totals.writerow(summary)
            print(summary,dict(hist),flush=True)
    print("Checks passed")
