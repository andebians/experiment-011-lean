"""Finite checks for the bounded branching criterion. No external dependencies."""
from collections import Counter
from itertools import product, combinations_with_replacement
from math import prod

def cyclic_product(moduli):
    return list(product(*(range(m) for m in moduli)))

def mul(t,x,mods):
    return tuple(t*a%m for a,m in zip(x,mods))

def canonical(P, color):
    # Direct rooted tree isomorphism invariant after deleting only the root loop.
    def rec(x):
        return (color[x],tuple(sorted(rec(y) for y,p in enumerate(P) if p==x and y!=x)))
    return rec(0)

def profile(P,color,h,root_width,inner_width):
    # Multiplicities of child types. Closed moments of the assigned integer codes
    # are tested separately against all other child bags in the batch.
    def rec(x,k):
        if not k: return (color[x],())
        cs=Counter(rec(y,k-1) for y,p in enumerate(P) if p==x and not (x==y==0))
        m=prime-1 if x==0 else prime
        assert all(v%m==0 for v in cs.values())
        bag=tuple(sorted((c,n//m) for c,n in cs.items()))
        width=root_width if x==0 else inner_width
        assert sum(n for c,n in bag)<=width
        bags.setdefault((k,width),set()).add(bag)
        return color[x],bag
    return rec(0,h)

def test_signature(P, color, height, width0, width1):
    # Enumerate genuine one-branch test coordinates, including the root loop.
    # Each entry of prev[x] is an indicator or a one-branch test rooted at x.
    marks=[(int(c==0),int(c==1)) for c in color]
    prev=marks
    for k in range(1,height+1):
        width=width0 if k==height else width1
        powers=[indices for j in range(width+1)
                for indices in combinations_with_replacement(range(len(prev[0])),j)]
        new=[]
        for x in (range(len(P)) if k<height else [0]):
            children=[z for z,y in enumerate(P) if y==x]
            sums=tuple(sum(prod(prev[z][i] for i in idx) for z in children) for idx in powers)
            new.append(marks[x]+sums)
        prev=new
    return prev[0]

for prime,mods,h in [(2,[8],3),(3,[9],2),(2,[4,2],2),(2,[4,4],2),(3,[3,3],1),(5,[5],1)]:
    V=prime*(3 if prime==2 else 2)
    B=cyclic_product(mods)
    P=[B.index(mul(V,x,mods)) for x in B]
    d=P.count(0)
    root_width=(d-1)//(prime-1)
    inner_width=d//prime
    # Arbitrary binary colouring constant on generators of the same cyclic subgroup.
    gens=[min(mul(t,x,mods) for t in range(max(mods)) if t%prime) for x in B]
    orbits=sorted(set(gens))
    forward,backward,bags={},{},{}
    test_to_tree,tree_to_test={},{}
    for bits in product([0,1],repeat=len(orbits)):
        labels=dict(zip(orbits,bits))
        color=[labels[x] for x in gens]
        c=canonical(P,color)
        z=profile(P,color,h,root_width,inner_width)
        t=test_signature(P,color,h,root_width,inner_width)
        assert test_to_tree.setdefault(t,c)==c and tree_to_test.setdefault(c,t)==t
        assert forward.setdefault(c,z)==z and backward.setdefault(z,c)==c
    for (k,width),bagset in bags.items():
        types=sorted({c for bag in bagset for c,_ in bag})
        ranks={c:i+1 for i,c in enumerate(types)}
        moments={tuple(sum(n*ranks[c]**j for c,n in bag) for j in range(width+1)) for bag in bagset}
        assert len(moments)==len(bagset)
    print(f"{mods}: {2**len(orbits)} colours, {len(forward)} isomorphism classes, widths {root_width}/{inner_width}")

# Draft's mixed complement C4 x C3. Check every path of at most two edges,
# with the four possible pointwise constraints on the two kernel factors.
B=cyclic_product([4,3])
def fixed(x):
    i,j=x
    return (pow(7,i,25)==1) + 2*(((-1)**i*2**j)%7==1)

def paths(B,h):
    if h==0: return [((0,0),)]
    return [path+(x,) for path in paths(B,h-1) for x in B if mul(6,x,[4,3])==path[-1]]

def part(n,p):
    ans=1
    assert n>0
    while n%p==0: ans*=p; n//=p
    return ans

tests=0
for h in range(3):
    full=paths(B,h)
    for constraints in product(range(4),repeat=h+1):
        def test(path): return all((fixed(x)&s)==s for x,s in zip(path,constraints))
        for r,axis in [(2,1),(3,0)]:
            primary=[path for path in full if all(x[axis]==0 for x in path)]
            assert part(sum(map(test,full)),r)==sum(map(test,primary))
            tests+=1
print(f"C4 x C3: {tests} path/prime checks passed")
