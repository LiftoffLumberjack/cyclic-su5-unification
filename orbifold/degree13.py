"""Independent exhaustive degree test using unordered products and integer packing.
This script shares only charges.dat with verify_orbifold.py. No imports from it.
"""
from itertools import combinations_with_replacement
from pathlib import Path

if not __debug__:
    raise SystemExit('Enable Python assertions.')
data = {}
for raw in Path(__file__).with_name('charges.dat').read_text().splitlines():
    if raw.startswith('#') or not raw.strip():
        continue
    words = raw.split()
    for label in words[0].split(','):
        data[label] = tuple(map(int, words[3:11]))
names = [n for n in data if n.startswith(('p','x','y'))]
assert len(names) == 27
base = 16384
def pack(a):
    return sum(c*base**k for k,c in enumerate(a))
P = {n:pack(q) for n,q in data.items()}
# A true solution must also have exact equality of packed sums by linearity.
# In fact packing is injective on the tested differences. Each coordinate is
# bounded by 17*444+30, below the chosen base.
assert max(abs(a) for q in data.values() for a in q)<=444
assert 17*444+30<base
goal = -(2*P['q1']+P['q2']+P['l1']+30)
# Padding by zero covers every product of at most six fields.
choices = sorted({P[x] for x in names}|{0})
half = set(map(sum,combinations_with_replacement(choices,6)))
assert not any(goal-x in half for x in half)
witness = ['x4','xb5']+['p11']*6+['p4','p7','p7','p9','p9']
assert len(witness)==13 and all(x in names for x in witness)
assert sum(P[x] for x in witness)==goal
print(len(half),'distinct sums of up to six VEVs. No Abelian solution through degree 12.')
print('The displayed degree-13 witness hits the required eight-charge vector.')
