"""Finite tests for the data of arXiv:1012.4574v1. Python standard library only.
Run with python3 verify_orbifold.py. No network, files created, or external calls.
"""
from itertools import combinations, permutations, product
from pathlib import Path
from math import inf

if not __debug__:
    raise SystemExit("Please enable Python assertions.")
Q = {}
for line in Path(__file__).with_name('charges.dat').read_text().splitlines():
    if not line or line.startswith('#'):
        continue
    names, sector, n3, *data = line.split()
    a = tuple(map(int, data))
    assert len(a) == 9
    R2 = {'T10':1, 'T11':1, 'T01':0, 'U1':0, 'U2':2, 'U3':0}[sector]
    assert a[-1] == a[1]+R2+2*int(n3), names  # Eq. 3.11
    for name in names.split(','):
        assert name not in Q
        Q[name] = a

def labels(prefix, n):
    return [prefix+str(i) for i in range(1,n+1)]

def charge(fields):
    return tuple(sum(col) for col in zip(*(Q[x] for x in fields)))

def r(fields):
    return charge(fields)[-1] % 4

def degrees(fields):
    """Minimum number of insertions to cancel all eight continuous Abelian charges.
    This ignores all other constraints and requires nonnegative insertion counts.
    Search through 12. A None result says that the minimum exceeds 12 or is infinite.
    """
    target = tuple(-x for x in charge(fields)[:-1])
    for d in range(13):
        a, b = d//2, d-d//2
        for x in sums[a]:
            if tuple(t-u for t,u in zip(target,x)) in sums[b]:
                return d
    return None

def verify_word(fields, word):
    assert all(x in vev for x in word)
    assert charge(fields+word)[:-1] == zero
    assert r(fields+word) == 2

# VEV multiplets from Eq. 3.2. Components sharing continuous charges can be
# coalesced for the U(1) lower bound. No negative powers are used.
p = labels('p',14)
y = labels('y',6)[2:]
vev = p+labels('x',5)+['xb1','xb3','xb4','xb5']+y
assert len(vev)==len(set(vev))==27
atoms = {Q[x][:-1] for x in vev}
assert len(atoms)==20
# The unbroken residual test applies to hidden gauge invariants.
# App. D.1/D.5 list these nonvanishing invariants on the selected branch.
blocks = [(a,) for a in p]+list(combinations(y,2))
blocks += [(f'x{i}',f'xb{j}') for i,j in
           [(1,1),(2,3),(2,4),(2,5),(4,3),(5,3),(4,4),(4,5),(5,4),(5,5)]]
blocks += [('x1','x2','x3'),('x1','x3','x4'),('x1','x3','x5')]
assert set().union(*map(set,blocks))==set(vev)
assert len(blocks)==33 and all(r(b)==0 for b in blocks)
print('VEV species, distinct Abelian vectors, neutral invariant blocks:',len(vev),len(atoms),len(blocks))
zero = (0,)*8
sums = [{zero}]
for d in range(1,7):
    sums.append({tuple(a+b for a,b in zip(x,y)) for x in sums[-1] for y in atoms})
assert list(map(len,sums))==[1,20,204,1406,7314,30511,106400]
print('Exact-degree sum counts 0..6:',list(map(len,sums)))

# Eqs. 3.3, 3.5. Linear fields carry degree 1 irrespective of their subscript.
# Dots coded as None give zeros to all perturbative orders under the residual R.
H = [[None,1,None,1,None,None], [1,None,1,None,1,1],
     [None,1,None,3,None,None], [None,3,None,5,None,None],
     [3,None,1,None,1,3], [3,None,1,None,3,1]]
T = [[5,None,None], [None,1,3], [None,3,1]]
def check_mat(a,b,M):
    lower = []
    for i,x in enumerate(a):
        row = []
        for j,y in enumerate(b):
            assert (r([x,y])==2)==(M[i][j] is not None)
            z = None if M[i][j] is None else degrees([x,y])
            if M[i][j] is not None:
                assert z is not None and z <= M[i][j]
            row.append(z)
        lower.append(row)
    return lower

def valuations(M):
    # Minimum degree of a product with distinct rows and columns for each
    # minor size. Finite maximum size equals structural rank. Numerical rank
    # can be smaller if actual coefficients cancel.
    result = [0]
    for k in range(1,min(len(M),len(M[0]))+1):
        v = min(sum(M[i][j] if M[i][j] is not None else inf
                    for i,j in zip(I,J))
                for I in combinations(range(len(M)),k)
                for J in permutations(range(len(M[0])),k))
        if v == inf:
            return result
        result.append(v)
    return result

hb,h = labels('hb',6),labels('h',6)
tb,t = labels('tb',3),labels('t',3)
assert all(r([x])==1 for prefix in ['q','l','ub','db','eb'] for x in labels(prefix,3))
A = check_mat(hb,h,H)
B = check_mat(tb,t,T)
assert valuations(H)==[0,1,2,3,4,5]
assert valuations(T)==[0,1,2,7]
print('Higgs structural rank and degree of least maximal minor:',len(valuations(H))-1,valuations(H)[-1])
print('Triplet structural rank and degree of least maximal minor:',len(valuations(T))-1,valuations(T)[-1])
exceptions = [(u[i],v[j],z,m[i][j]) for u,v,m,y in [(hb,h,H,A),(tb,t,T,B)]
              for i,row in enumerate(y) for j,z in enumerate(row) if z!=m[i][j]]
print('Where the U(1) minimum is weaker than the printed degree:',exceptions)
assert len(exceptions)==4
# Cofactors of the 3 by 2 block coupling R-neutral up-Higgs rows to charged columns.
u = [0,2,3]
U = [[A[i][j] for j in (1,3)] for i in u]
assert U==[[1,1],[1,3],[3,5]]
cof = [valuations(U[:i]+U[i+1:])[-1] for i in range(3)]
assert cof==[6,4,2]
# Rows 1 and 3 have a unique least order determinant monomial.
assert U[0][1]+U[1][0] < U[0][0]+U[1][1]
w = [i-min(cof) for i in cof]
print('Up-Higgs mass block degrees, cofactor lower bounds and normalized weights:',U,cof,w)
# Charge lower bounds ignore other string selection rules, including those
# responsible for larger off-diagonal degrees in Eq. 3.7.
ys = [[[degrees([hb[k],q,ub]) for ub in labels('ub',3)] for q in labels('q',3)] for k in u]
assert [v[2][2] for v in ys]==[0,2,4]
print('Up-Yukawa Abelian minima for hb1,hb3,hb4:',ys)
verify_word(['hb1','q3','ub3'],[])
verify_word(['hb3','q3','ub3'],['p1','p7'])
verify_word(['hb4','q3','ub3'],['p7','p8','p9','p11'])
effective = [[min(ys[k][i][j]+w[k] for k in range(3)) for j in range(3)] for i in range(3)]
assert effective==[[2,2,1],[2,2,1],[1,1,4]]
print('Entrywise exponents bounding direct up Yukawas after mixing:',effective)
# Inverse support for diagonal blocks. For a coupling to matter on each side
# of a triplet propagator both triplet R labels must be zero.
lhs = [i for i,x in enumerate(t) if r([x])==0]
rhs = [i for i,x in enumerate(tb) if r([x])==0]
assert lhs==[0] and rhs==[1,2]
for i,j in product(lhs,rhs):
    minor = [[c for col,c in enumerate(row) if col!=i] for a,row in enumerate(T) if a!=j]
    assert len(valuations(minor))<3
print('All unbroken triplet propagator entries between matter-allowed vertices vanish.')
# Eq. 3.8. Test every displayed product in the expansion. Nonperturbative
# compensator charge is INFERRED by requiring neutrality of the printed term.
flavor = ['q1','q1','q2','l1']
Q['NP'] = (30,0,0,0,0,0,0,0,2)
cases = 0
for pair in [['x4','xb5'],['x5','xb4']]:
    for factors in product(['p11','p12'],repeat=3):
        for end in ['p9','p10']:
            word = pair+list(factors)*2+['p4','p7','p7',end,end]
            assert len(word)==13
            assert charge(flavor+word)==(-30,0,0,0,0,0,0,0,8)
            verify_word(flavor+['NP'],word)
            cases+=1
assert degrees(flavor+['NP']) is None
print('Eq. 3.8 expansion paths checked:',cases)
print('Fixed q1 q1 q2 l1 and one (+30,0,...,0) compensator. Abelian minimum: 13.')
other = ['q1','q1','q3','l1','NP']
assert degrees(other)==10
verify_word(other,['p4','p7','p7','p9','p9']+['p11']*5)
print('Different flavor q1 q1 q3 l1 with the same compensator. Abelian minimum: 10.')
print('All checks passed. These are conditional charge, support and scaling tests.')
