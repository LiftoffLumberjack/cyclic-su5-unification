#!/usr/bin/env python3
"""Test the witnesses to the hand bound. Uses no external package."""
from check import check_n, require
from csv import DictReader
from pathlib import Path

def expected(n):
    return n//2 - 1 - int(n%5==0)

def verify(n,d,u,f,t,direct):
    # Compute from field monomials without using the x, y, s identities.
    a,b=(2*t-u)%n,(d+f+t)%n
    bad=[d-u,f-u,2*f+t,f+3*t,d+3*t,d-2*u+f]
    require((2*t-f)%n != 0 and (d+u+t)%n != 0,('Kaehler',n))
    if direct and n%2==0:
        require((a,b)==(0,2),('direct top',n))
        possible=[(v%n)//2 for v in bad if v%2==0]
    else:
        require((a,b)==((0,1) if direct else (1,0)),('direct bottom',n))
        possible=[v%n for v in bad]
    require(min(possible)==expected(n),('witness',n,d,u,f,t,direct))

def main():
    count=direct=0
    for n in range(10,100001):
        m=n//2
        if n%5==0:
            t,x,y=1,n-m-1,m-2
        else:
            t,x,y=(3-2*m)*pow(5,-1,n)%n,m,m-1
        u=2*t-1
        verify(n,u+x,u,u+y,t,False)
        count+=1
        if n%5 and n%2==0:
            t=4*pow(5,-1,n)%n
            u=2*t
            f=u-3
            verify(n,2-f-t,u,f,t,True)
            direct+=1
        elif n%5:
            t=2*pow(5,-1,n)%n
            u=2*t
            verify(n,u+m+1,u,u+m-1,t,True)
            direct+=1
    print('Direct bottom witnesses checked:',count)
    print('Direct top alternatives checked:',direct)
    # The ordinary four-step output omits first hits at 3 or 4. Re-enumerate
    # orders 10 and 11 with a smaller threshold. Use totals.csv for n>=12.
    tested={}
    for n in (10,11):
        tested[n]=max(k for _,(k,_,_) in check_n(n,cutoff=2) if k is not None)
    with Path(__file__).with_name('totals.csv').open(newline='') as f:
        for r in DictReader(f):
            n=int(r['n'])
            if n>=12:
                tested[n]=int(r['max_delay_if_any'])
    require(set(tested)==set(range(10,max(tested)+1)),'gap')
    for n,v in tested.items():
        require(v==expected(n),('extremum',n,v))
        print('n',n,'maximal finite first hit',v)
    print('Finite checks passed.')
if __name__=='__main__':
    main()
