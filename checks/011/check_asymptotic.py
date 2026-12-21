"""Logarithm of the exact factorial product via lgamma, q=7, m=3."""
from math import lgamma,log
def logJ(d,N):
    assert N%d==0
    return (N//d)*log(d)+lgamma(1+N//d)
def ratio(Q):
    H=Q**17
    sizes=[(1,30*H),(2,6*Q**10),(22,6*Q**14),(28,6*Q**15)]
    actual=sum(k*(logJ(3,N)-logJ(6,N)) for k,N in sizes)
    leading=5*H*(log(30*H)-1)
    assert abs(actual-leading)<40*Q**15*log(Q)*17
    return actual,actual/(H*log(3)),actual/leading
last=2
for Q in (8,64,512,4096):
    value,gain,rel=ratio(Q)
    assert 1<rel<last
    last=rel
    print(f'Q={Q}: log(1/R)={value:.12g}, gain={gain:.8f}, ratio to leading term={rel:.10f}')
