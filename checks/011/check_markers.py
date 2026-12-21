"""Finite checks for the 011 marker construction. Run with Python 3.9+."""
from itertools import combinations
from math import comb


def require(condition, label):
    if not condition:
        raise ValueError(label)


def burnside(q, m):
    # Enumerate multipliers, avoiding a dependency on a totient function.
    total = comb(q, m)
    for a in range(2, q):
        d, x = 1, a
        while x != 1:
            d, x = d + 1, x*a % q
        for k in (m, m - 1):
            if k % d == 0:
                total += q * comb((q - 1)//d, k//d)
    require(total % (q*(q-1)) == 0, "nonintegral orbit count")
    return total // (q*(q-1))


def representatives(q, m):
    remaining = set(combinations(range(q), m))
    while remaining:
        D = remaining.pop()
        remaining.difference_update(
            tuple(sorted((a*x+b) % q for x in D))
            for a in range(1, q) for b in range(q))
        yield D

def profile(q, D):
    P = ([(1,0,i) for i in range(q)] + [(0,1,i) for i in range(q)]
         + [(-1,1,d) for d in D])
    L = ([(1,a,b) for a in range(q) for b in range(q)]
         + [(0,1,b) for b in range(q)] + [(0,0,1)])
    hits = [[i for i,(x,y,z) in enumerate(P) if (a*x+b*y+c*z) % q == 0]
            for a,b,c in L]
    return (tuple(sorted(map(len, hits))),
            tuple(sorted(tuple(sorted(len(h) for h in hits if i in h))
                         for i in range(len(P)))))


def degrees(q, m, Q, signature):
    lines, points = signature
    n = 2*q+m
    require(sorted(lines) == sorted([q,q,m]+[0]*(q-2)+[3]*(q*m)+[2]*(q*(q-m))), "lines")
    def weight(s):
        return (q-1)*Q**(n-s)
    left, right = {}, {}
    def add(hist, key, value):
        hist[key] = hist.get(key, 0) + value
    for sizes in points:
        add(left, sum(map(weight, sizes)), Q-1)
    for s in lines:
        add(right, Q**s-1, weight(s))
        add(left, weight(s), Q**s-1-s*(Q-1))
    add(left, 0, Q**n-1-sum(left.values()))
    require(left[0] >= 0, "support count")
    edges = sum(k*v for k,v in left.items())
    require(edges == sum(k*v for k,v in right.items()), "edge totals")
    require(1+sum(left.values())+sum(right.values())+edges == Q**n*q**3, "order")
    return tuple(sorted(left.items())), tuple(sorted(right.items()))


if __name__ == "__main__":
    for q, Q in [(7,8), (11,23), (13,27), (17,103), (19,191), (23,47)]:
        require((Q-1) % q == 0, "field size")
        sizes = range(3,q) if q <= 13 else [q//2]
        for m in sizes:
            reps = list(representatives(q,m))
            require(len(reps) == burnside(q,m), "Burnside mismatch")
            if q <= 13:
                signatures = {profile(q,D) for D in reps}
                require(len(signatures) == 1, "profile mismatch")
                degrees(q,m,Q,next(iter(signatures)))
        print(q, q//2, burnside(q,q//2), "profiles" if q <= 13 else "orbits only")
