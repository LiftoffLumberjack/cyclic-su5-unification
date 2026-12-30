"""Check both implementations and closed counts, including W3. Run after charge_audit.py and exhaustive.cpp."""
import csv
from math import gcd
from functools import lru_cache
from charge_audit import terms,sums,exact_count,divisors
@lru_cache(None)
def mob(j):
    return 1 if j==1 else -sum(mob(d) for d in divisors(j) if d<j)
def w_counts(n):
    direct=reachable=0
    for m in divisors(n):
        if m%2: continue
        c=m-2*gcd(5,m)
        h=n//m
        for j in divisors(h):
            k=h//j
            reachable+=c*h*h*mob(j)*(2**k-1)**2
            if j%2:
                direct+=c*j*k*k*mob(j)*(2**k-1)*(2**k-3**(k//2))
    return direct,reachable
def rows(file):
    with open(file) as f:
        for a in csv.DictReader(f):
            key=tuple(int(a[k]) for k in ('n','d','u'))+tuple(tuple(map(int,a[k].split())) for k in ('F','T'))
            yield key,a
if __name__=='__main__':
    if not __debug__: raise SystemExit("Do not disable Python checks")
    python={}
    for key,a in rows('survivors.csv'):
        n,d,u,F,T=key
        step=a['first_failure_or_safe']
        w=sums(n,F,F,[-2*u])
        m=gcd(n,*terms(*key)[2])
        assert key not in python
        python[key]=(-1 if step=='safe' else int(step), int(0 in w),int(step=='safe' and any(v%m==0 for v in w)))
    cpp={}
    for key,a in rows('direct.csv'):
        assert key not in cpp
        cpp[key]=tuple(int(a[k]) for k in ('depth','w3direct','w3reachable'))
    assert python==cpp
    print('Record-by-record agreement for',len(cpp),'depth-four survivors')
    with open('w3.csv','w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['n','all_order_safe','W3_direct','W3_reachable_including_direct'])
        for n in range(1,13):
            safe=[row for key,row in cpp.items() if key[0]==n and row[0]==-1]
            direct=sum(x[1] for x in safe)
            reachable=sum(x[2] for x in safe)
            assert (direct,reachable)==w_counts(n)
            assert len(safe)==exact_count(n)
            out.writerow([n,len(safe),direct,reachable])
    print('W3 counts verified through 12')
