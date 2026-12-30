"""Compute the physical examples with explicit physical Higgs charges and finite sums."""
from itertools import permutations, combinations, product
from math import gcd
from csv import writer,DictReader
from collections import Counter
from compare import w_counts,divisors

# arXiv:1102.3595, Tables 2.1, 2.2. Physical qHu is h, NOT the stored u.
rows = [(4,1,1,0,0),(6,5,3,4,0),(8,1,5,0,4),(12,5,9,4,0),(24,5,9,16,12),
        (3,2,0,1,0),(6,2,0,4,0)]
def first(q,goal,step,n):
    return next((i for i in range(n) if (q+i*step-goal)%n==0),None)
def check_r():
    with open('r_models.csv','w',newline='') as stream:
        table=writer(stream)
        table.writerow(['Lee_table','n','q10','q5bar','physical_Hu','Hd','passes','allowed_exclusions',
                        'W1_first_extra_plus_two','mu_first_extra_plus_two'])
        for i,(n,t,f,h,d) in enumerate(rows):
            assert all((q-2)%n==0 for q in [h+2*t,d+f+t,2*h+2*f])
            # All Yukawa offsets vanish. Hence direct selection is exact here.
            targets=dict(mu=d+h,beta=h+f,Lambda=2*f+t,W1=f+3*t,W2=d+3*t,W4=d+2*h+f)
            bad=[a for a,q in targets.items() if (q-2)%n==0]
            bad.extend(a for a,q in [('K1',2*t-f),('K2',d-h+t)] if q%n==0)
            assert bad==([] if i<5 else ['Lambda','W4'])
            extra=[first(targets[key],2,2,n) for key in ['W1','mu']]
            if i<5: assert extra==[1,n//2-1]
            table.writerow(['2.1' if i<5 else '2.2',n,t,f,h,d,int(not bad),' '.join(bad),
                            *(extra if i<5 else ('',''))])
    print('Reproduced five positive and two negative R-charge controls.')
def max_rank(p,q):
    # Maximum number of disjoint allowed entries in any partial permutation.
    return max(sum(x==y for x,y in zip(p,perm)) for perm in permutations(q))
def check_models():
    a=(0,1,1)
    b=(1,0,0)
    assert (max_rank(a,a),max_rank(a,b),max_rank(b,a))==(3,2,2)
    # Both charge classes are universal when only Z4R is imposed.
    assert max_rank((1,1,1),(1,1,1))==3
    print('Lee Table 3.2 parity support maxima are 3, 2, 2 in the up, down and charged-lepton sectors.')
    # Krippendorf et al. Table 1, I.1.4.a, physical singlet of charge -2
    for n in range(1,501):
        r=n//gcd(n,2)
        assert first(4,0,-2,n)==(0 if r<=2 else 2)
        assert min(first(w,0,-2,n) for w in (-4,-2))==max(0,r-2)
        d,s=w_counts(n)
        ok=lambda k:k%2==0 and k not in (2,10)
        assert (d>0)==(s>0)==ok(n)
        assert (s>d)==any(ok(k) and k<n for k in divisors(n))
    print('Model I.1.4.a reduction and exact Weinberg count conditions verified through n = 500.')
    with open('survivors.csv') as stream:
        late=[a for a in DictReader(stream) if a['first_failure_or_safe']!='safe']
    assert all(a['n']=='12' and a['first_failure_or_safe']=='5' for a in late)
    assert Counter(a['terms_at_first_failure'] for a in late)=={'beta':4,'Lambda W4':8}
    print('Of the twelve delayed records, four first allow beta and eight allow Lambda and W4.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions.')
    check_r()
    check_models()
