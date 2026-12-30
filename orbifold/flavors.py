"""All QQQL and UUD E flavor classes for the fixed single compensator.
Exhaustive degree lower bounds use the eight Abelian charges. The upper
witnesses also satisfy the residual R condition. No other rules are assumed.
"""
from pathlib import Path
from itertools import product
from collections import Counter
if not __debug__:
    raise SystemExit('Use Python with assertions enabled.')
charges={}
for s in Path(__file__).with_name('charges.dat').read_text().splitlines():
    if s.startswith('#') or not s.strip():continue
    fields,sector,pt,*qs=s.split()
    for field in fields.split(','):
        charges[field]=tuple(map(int,qs))
def total(fields):
    return tuple(map(sum,zip(*(charges[x] for x in fields))))
for prefix in ['q','ub','eb']:
    for i in range(1,4):assert charges[prefix+str(i)]==charges['q'+str(i)]
for i in range(1,4):assert charges['l'+str(i)]==charges['db'+str(i)]
assert charges['q1']==charges['q2'] and charges['l1']==charges['l2']
# Three identical Qs give a vanishing color-antisymmetric product of three
# doublets. Equal up flavors similarly vanish in UUD E. Artifacts count formal
# ordered assignments under just these two exclusions, not independent operators.
modes={}
for i,j,k,l in product([1,2,3],repeat=4):
    for first in ('QQQL','UUDE'):
        if first=='QQQL' and i==j==k:continue
        if first=='UUDE' and i==j:continue
        names=('q','q','q','l') if first=='QQQL' else ('ub','ub','eb','db')
        fields=[a+str(b) for a,b in zip(names,[i,j,k,l])]
        y=total(fields)
        cls=((i,j,k,l).count(3))
        assert cls<=3
        assert y==modes.setdefault(cls,y)
assert set(modes)==set(range(4))
# One charge difference is shared by all the matter representations.
def delta(t):
    return tuple(a-b for a,b in zip(charges[t+'3'],charges[t+'1']))
assert delta('q')==delta('l')==delta('eb')==delta('ub')==delta('db')
# Direct monomials in the selected VEVs. At most twelve factors split 6+6.
atoms={q[:-1] for f,q in charges.items() if f.startswith(('p','x','y'))}
assert len(atoms)==20
sets=[{(0,)*8}]
for j in range(6):
    sets.append({tuple(x+y for x,y in zip(v,w)) for v in sets[j] for w in atoms})
def exists(d,need):
    j=d//2
    return any(tuple(x-y for x,y in zip(need,v)) in sets[d-j] for v in sets[j])
witnesses=[
    ['p12']*5+['p10']*3+['p2','p7','p7','p4','p8'],
    ['p12']*5+['p10']*2+['p7','p7','p4'],
    ['p12']*5+['p10']*3+['p7']*3+['p4','p8'],
    ['p12']*5+['p10']*2+['p7']*3+['p1','p4']]
for k,word in enumerate(witnesses):
    q=modes[k]
    target=tuple(-x-y for x,y in zip(q,(30,0,0,0,0,0,0,0)))
    assert len(word)==(13,10,13,12)[k]
    assert all(x.startswith('p') and charges[x][-1]%4==0 for x in word)
    assert total(word)[:-1]==target and (total(word)[-1]+q[-1]+2)%4==2
    for d in range(len(word)):assert not exists(d,target)
    print('Third-family fields',k,'minimum',len(word),'witness',dict(Counter(word)))
print('All four class minima verified. Flavor contractions and coefficients remain separate.')
