#!/usr/bin/env python3
"""Independent finite reconstruction of the ordinary cyclic spectrum test.
Run with python3 check.py. No project code or third-party dependency is imported.
Use --write DIR for CSV outputs or --compare DIR to compare a supplied numeric/ folder.
"""
import argparse
import csv
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from pathlib import Path

def require(condition, message):
    if not condition:
        raise SystemExit('Verification failed: '+str(message))

@lru_cache(maxsize=8192)
def distances(n, sources):
    """Distances for cancellation by repeated additions of physical charges -s.
    Reverse the edges and search once from zero, giving all distances to zero.
    None means unreachable.
    """
    dist = [None] * n
    dist[0] = 0
    todo = deque([0])
    while todo:
        a = todo.popleft()
        for step in sources:
            b = (a + step) % n
            if dist[b] is None:
                dist[b] = dist[a] + 1
                todo.append(b)
    return tuple(dist)

def first(dist, charges):
    return min((dist[q] for q in charges if dist[q] is not None),default=None)

def good(dist, charges, cutoff):
    return all(dist[q] is None or dist[q] > cutoff for q in charges)

def check_n(n, cutoff=4):
    """Enumerate T first, then the physical up-Higgs charge h and down charge d,
    then grow F along increasing prefixes. Every cut is a witness already present.
    """
    R = range(n)
    for size in range(1,n+1):
        for T in combinations(R,size):
            doubles = {(i+j)%n for i,j in product(T,T)}
            triples = {(i+j)%n for i,j in product(T,doubles)}
            if len(triples)==n:
                continue  # W2 appears directly for every d
            for h in R:
                top = frozenset((h+a)%n for a in doubles)
                z = distances(n,top)
                if all(a is not None and a <= cutoff for a in z):
                    continue  # mu necessarily appears
                for d in R:
                    if (h-d)%n in T:  # direct K2
                        continue
                    fixed = {'mu':{(d+h)%n}, 'W2':{(d+a)%n for a in triples}}
                    if not all(good(z,s,cutoff) for s in fixed.values()):
                        continue
                    options = [a for a in R if a not in doubles] # direct K1
                    def grow(F,start,y,goals):
                        for j in range(start,len(options)):
                            f = options[j]
                            G = F+(f,)
                            Y = y.union((d+f+a)%n for a in T)
                            dist = distances(n,Y)
                            if not all(good(dist,s,cutoff) for s in goals.values()):
                                continue
                            added = {'beta':{(h+f)%n},
                                     'W4':{(d+2*h+f)%n},
                                     'W1':{(f+a)%n for a in triples},
                                     'Lambda':{(f+b+a)%n for b in G for a in T}}
                            if not all(good(dist,s,cutoff) for s in added.values()):
                                continue
                            targets = {t:s | added.get(t,set()) for t,s in goals.items()}
                            k = first(dist,set.union(*targets.values()))
                            why = () if k is None else tuple(sorted(t for t,s in targets.items()
                                                                if first(dist,s)==k))
                            w = first(dist,{(2*h+a+b)%n for a,b in product(G,G)})
                            yield (n,d,(-h)%n,G,T),(k,why,w)
                            yield from grow(G,j+1,Y,targets)
                    fixed.update({t:set() for t in ('beta','W4','W1','Lambda')})
                    yield from grow((),0,top,fixed)

def divisors(n):
    return [m for m in range(1,n+1) if n % m == 0]

def formulas(n):
    """Check published formulas independently of the enumeration.
    Calculate inversion weights by factoring each j instead of recursive subtraction.
    """
    def moebius(j):
        result=1
        prime=2
        while prime*prime<=j:
            if j%prime==0:
                j//=prime
                if j%prime==0:
                    return 0
                result=-result
            prime+=1
        return result if j==1 else -result
    protected=reachable=direct=0
    for m in divisors(n):
        h=n//m
        g=gcd(m,5)
        B=(m-g)*(m-2)-m+g*gcd(m,2)
        C=m-2*g if m%2==0 else 0
        for j in divisors(h):
            k=h//j
            M=moebius(j)
            both=h*h*M*((1<<k)-1)**2
            protected+=both*B
            reachable+=both*C
            if j%2:
                direct+=M*C*j*k*k*((1<<k)-1)*((1<<k)-3**(k//2))
    return protected,reachable,direct

# Direct transcription of the twelve tuples in CyclicDelay.rows of Twelve.lean.
twelve = {(1,6,9,4),(1,7,2,9),(1,8,5,4),(5,4,1,8),(5,6,9,8),(5,11,10,9),
          (7,1,2,3),(7,6,3,4),(7,8,11,4),(11,4,7,8),(11,5,10,3),(11,6,3,8)}

def compare(folder,rows):
    for file in ('survivors.csv','direct.csv'):
        seen=set()
        with (folder/file).open(newline='') as stream:
            for r in csv.DictReader(stream):
                key=tuple(int(r[x]) for x in ('n','d','u'))+tuple(
                    tuple(map(int,r[x].split())) for x in ('F','T'))
                require(key not in seen and key in rows,(file,key))
                seen.add(key)
                k,why,w=rows[key]
                if file=='survivors.csv':
                    actual=(r['first_failure_or_safe'],tuple(sorted(r['terms_at_first_failure'].split())))
                    expected=('safe' if k is None else str(k),why)
                else:
                    actual=tuple(int(r[x]) for x in ('depth','w3direct','w3reachable'))
                    expected=(-1 if k is None else k,int(w==0),int(k is None and w is not None))
                require(actual==expected,(file,key,actual,expected))
        require(seen==set(rows),file+' missing records')
        print(file,'agrees on',len(seen),'records.',flush=True)

def write(folder,name,table):
    folder.mkdir(exist_ok=True,parents=True)
    with (folder/name).open('w',newline='') as out:
        csv.writer(out,lineterminator='\n').writerows(table)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--through',type=int,default=12,help='largest order to enumerate, at least 12')
    ap.add_argument('--write',type=Path,help='directory for tables')
    ap.add_argument('--compare',type=Path,help='optional directory containing survivors.csv and direct.csv')
    args=ap.parse_args()
    require(args.through>=12,'use --through 12 or greater')
    all12={}
    head=['n','pass4','protected','protected_W3_reachable','protected_W3_direct','delayed','max_delay_if_any']
    totals=[head]
    print(*head,flush=True)
    for n in range(1,args.through+1):
        total=protected=reach=direct=0
        hist=Counter()
        for key,value in check_n(n):
            if n<=12:
                require(key not in all12,'duplicate '+str(key))
                all12[key]=value
            k,_,w=value
            total+=1
            if k is None:
                protected+=1
                reach+=int(w is not None)
                direct+=int(w==0)
            else:
                hist[k]+=1
        line=[n,total,protected,reach,direct,total-protected,max(hist,default='-')]
        print(*line,flush=True)
        totals.append(line)
        require((protected,reach,direct)==formulas(n),('formula mismatch',line,formulas(n)))
        if n<12:
            require(not hist,('early discrepancy',n,hist))
    found=set()
    table=[['n','d','u','f','t','top','bottom','first_failure','operators','W3_charge','W3_first_depth']]
    for (n,d,u,F,T),(k,why,w) in sorted(all12.items()):
        if k is None:
            continue
        require(n==12 and k==5 and len(F)==len(T)==1,(n,d,u,F,T))
        f,t=F[0],T[0]
        found.add((d,u,f,t))
        table.append([n,d,u,f,t,(2*t-u)%n,(d+f+t)%n,k,' '.join(why),(2*f-2*u)%n,
                      'unreachable' if w is None else w])
    require(found==twelve,found.symmetric_difference(twelve))
    print('All 12 exceptional tuples match the Lean list.')
    for line in table:
        print(*line)
    print('W3 first depth among the exceptions',dict(Counter(x[-1] for x in table[1:])))
    print('W3 first depth among protected size-12 records',
          dict(Counter(v[2] for key,v in all12.items() if key[0]==12 and v[0] is None)))
    if args.compare:
        compare(args.compare,all12)
    if args.write:
        write(args.write,'totals.csv',totals)
        write(args.write,'exceptions.csv',table)
    print('All checks passed.')

if __name__=='__main__':
    main()
