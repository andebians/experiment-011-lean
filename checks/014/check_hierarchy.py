"""Check all integer powers via one full exponent period in two split examples."""
from itertools import product

def check(p,q,z):
    assert q > 1 and z != 1 and pow(z,q,p) == 1
    group=list(product(range(p),range(p),range(q)))
    def mul(x,y,k):
        a,b,t=x
        c,d,u=y
        return ((a+pow(z,t,p)*c)%p,(b+pow(z,k*t,p)*d)%p,(t+u)%q)
    def witness(x):
        # On a nonidentity complement fibre, (1-z^(2t))/(1-z^t) = 1+z^t.
        a,b,t=x
        return (a,b*(1+pow(z,t,p))%p,t) if t else x

    assert set(map(witness,group))==set(group)
    for x in group:
        u=v=(0,0,0)
        for _ in range(p*q):
            assert witness(u)==v
            u,v=mul(u,x,1),mul(v,witness(x),2)
        assert u==v==(0,0,0)

    def invariant(k):
        reps=[(1,b) for b in range(p)]+[(0,1)]
        return sum((a*pow(z,k,p)*b-b*z*a)%p==0 for a,b in reps)
    assert (invariant(1),invariant(2))==(p+1,2)
    print(f'Order {len(group)}: {len(group)} x {p*q} powers, normal lines {p+1} vs 2')

check(7,3,2)
check(11,5,3)
