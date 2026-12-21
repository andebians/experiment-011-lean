"""Exact projective and power-map checks. Python 3 standard library."""
from collections import Counter
from itertools import product


def geometry(q, D):
    columns = ([(1, 0, i) for i in range(q)] +
               [(0, 1, i) for i in range(q)] +
               [(-1, 1, d) for d in D])
    rows = [(1, i, j) for i, j in product(range(q), repeat=2)]
    rows += [(0, 1, i) for i in range(q)] + [(0, 0, 1)]
    lines = [frozenset(i for i, c in enumerate(columns)
                       if sum(x*y for x, y in zip(c, b)) % q == 0)
             for b in rows]
    assert Counter(map(len, lines)) == {q: 2, 3: 3*q+1, 2: q*(q-3), 0: q-2}
    for i in range(len(columns)):
        sizes = Counter(len(L) for L in lines if i in L)
        assert sizes == ({q: 1, 3: 3, 2: q-3} if i < 2*q else {3: q+1})
    large = [L for L in lines if len(L) == q]
    assert len(large[0] | large[1]) == 2*q
    z = set(range(2*q+3)) - large[0] - large[1]
    assert frozenset(z) in lines
    for i, d in enumerate(D):
        pairs = {(min(L), sorted(L)[1]-q) for L in lines
                 if 2*q+i in L and len(L) == 3 and L != z}
        assert pairs == {(a, (a+d) % q) for a in range(q)}
    return lines


def profiles(lines, Q, q):
    n = 2*q+3
    # One representative of each direction in B, with all its lifts.
    weights = [(q-1)*Q**(n-len(L)) for L in lines]
    degrees = Counter()
    for L, w in zip(lines, weights):
        degrees[Q**len(L)-1] += w
    other = Counter()
    # Enumerate supports directly, independent of the line counting proof.
    masks = [sum(1 << i for i in L) for L in lines]
    for s in range(1, 1 << n):
        other[sum(w for m, w in zip(masks, weights) if s & m == s)] += (
            Q-1)**s.bit_count()
    assert sum(other.values()) == Q**n-1
    assert sum((k+1)*v for k,v in degrees.items()) + Q**n == q**3*Q**n
    assert sum(k*v for k,v in degrees.items()) == sum(k*v for k,v in other.items())
    return degrees, other


def affine(D, q):
    return {frozenset((a*d+b) % q for d in D)
            for a in range(1, q) for b in range(q)}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    A, B = (0, 1, 2), (0, 1, 3)
    for q in (7, 11, 13):
        L, M = geometry(q, A), geometry(q, B)
        assert not affine(A, q) & affine(B, q)
        print(q, Counter(map(len, L)), len(affine(A, q)), len(affine(B, q)))
        if q == 7:
            for Q in (8, 29):
                assert profiles(L, Q, q) == profiles(M, Q, q)
                print('equal degree profiles for Q =', Q)
