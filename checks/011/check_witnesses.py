"""Independent small checks of the witness formula. Run without -O."""
from itertools import product, permutations
from collections import Counter
from math import factorial
from fractions import Fraction

def order(x, p):
    return next(k for k in range(1, p) if pow(x, k, p) == 1)

def lifts(d, n):
    assert n % d == 0
    return d**(n//d)*factorial(n//d)

def explicit(source, target, tests):
    index = {v:i for i,v in enumerate(target)}
    transitions = [[index[t(v)] for v in target] for t in tests]
    return sum(all(perm[source.index(t(v))] == a[perm[i]] for t,a in zip(tests,transitions)
                   for i,v in enumerate(source)) for perm in permutations(range(len(target))))

# Exhaustive centralizer check on cyclic actions in a single twin class.
for p,q,k in [(2,7,3),(3,7,2),(5,3,2),(7,2,1),(7,29,1),(7,3,1)]:
    X=list(product(range(k),range(1,p)))
    for powers in [[q],list(range(1,p))]:
        tests=[lambda v,a=a:(v[0],a*v[1]%p) for a in powers]
        d=order(q,p) if len(powers)==1 else p-1
        assert explicit(X,X,tests)==lifts(d,len(X))
print("12 exhaustive tests on single classes passed")

# Direct comparison on whole groups. C6 and S3 have only 720 permutations each.
def power(x,a):
    y=tuple(range(len(x)))
    for _ in range(a):
        y=tuple(x[i] for i in y)
    return y

def twins(G,p,q):
    X=[a for a in G if power(a,p)==power(a,0) and a!=power(a,0)]
    Y=[b for b in G if power(b,q)==power(b,0) and b!=power(b,0)]
    return Counter(tuple(b for b in Y if tuple(a[i] for i in b)==tuple(b[i] for i in a)) for a in X)
C6=[tuple((i+j)%6 for i in range(6)) for j in range(6)]
S3=list(permutations(range(3)))
for G in [C6,S3]:
    for P in [[2,3],list(range(6))]:
        actual=explicit(G,G,[lambda v,a=a:power(v,a) for a in P])
        # Each side has just one twin class here.
        a,b=twins(G,2,3),twins(G,3,2)
        assert len(a)==len(b)==1 and actual==lifts(1,sum(a.values()))*lifts(2,sum(b.values()))
        assert explicit(G,S3 if G==C6 else C6,[lambda v,a=a:power(v,a) for a in P])==0
print("8 exhaustive tests of full group maps passed")

def check(q,D,Q,p):
    cols=[(1,0,i) for i in range(q)]+[(0,1,i) for i in range(q)]+[(-1,1,d) for d in D]
    n=len(cols)
    normals=Counter()
    for b in product(range(q),repeat=3):
        if not any(b): continue
        mask=sum(1<<i for i,v in enumerate(cols) if sum(x*y for x,y in zip(v,b))%q==0)
        normals[mask]+=1
    m=len(D)
    expected=Counter()
    for size,k in [(q,2),(m,1),(3,q*m),(2,q*(q-m))]: expected[size]+=k
    assert Counter(s.bit_count() for s in normals if s)==expected
    assert normals[0]==(q-2)*(q-1) and all(v==q-1 for s,v in normals.items() if s)
    # Enumerate supports rather than individual field vectors.
    signature=Counter()
    for support in range(1,1<<n):
        signature[tuple(L for L in normals if support & L == support)]+=(Q-1)**support.bit_count()
    left=Counter(signature.values())
    target=Counter({Q-1:n})
    for size,k in expected.items(): target[Q**size-1-size*(Q-1)]+=k
    residual=Q**n-1-sum(k*v for v,k in target.items())
    target[residual]+=1
    assert left==target and signature[()]==residual
    right=Counter(v*Q**(n-L.bit_count()) for L,v in normals.items())
    assert all(z%(p-1)==0 for z in left) and all(z%(q-1)==0 for z in right)
    stab=sum({(a*d+c)%q for d in D}==set(D) for a in range(1,q) for c in range(q))
    print(f"q={q}, Q={Q}, D={D}: incidence factor={2*q*stab}, classes={sum(left.values())}/{sum(right.values())}, pair periods={order(q,p)}/{order(p,q)}, all periods={p-1}/{q-1}")
    return left,right,stab

for Q,p in [(8,2),(29,29)]:
    a,b=check(7,[0,1,2],Q,p),check(7,[0,1,3],Q,p)
    assert a[:2]==b[:2] and Fraction(a[2],b[2])==Fraction(2,3)
for k in range(1,101):
    assert Fraction(lifts(3,6*k),lifts(6,6*k)) == Fraction(3,2)**k * Fraction(factorial(2*k),factorial(k))
    assert lifts(3,6*k) >= 3**k * lifts(6,6*k)
print("100 exact checks of the class ratio and bound passed")
