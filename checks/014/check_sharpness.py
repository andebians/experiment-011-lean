"""Exact checks for the branching lower bounds, using only the standard library."""
from itertools import combinations_with_replacement, product
from random import Random


def rank(rows, p):
    basis = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            x = v[i]
            if x % p == 0:
                continue
            if i not in basis:
                basis[i] = [y * pow(x, -1, p) % p for y in v]
                break
            v = [(y - x*z) % p for y, z in zip(v, basis[i])]
    return len(basis)


def subsets(n):
    return [tuple(i for i in range(n) if mask >> i & 1) for mask in range(1 << n)]


def unit(a, i):
    return tuple(int(j == i) for j in range(a))


def differences(points, test):
    return [tuple(x-y for x, y in zip(points[i], points[s[0]]))
            for s in test for i in s[1:]]


def abstract(a, p):
    basis = [unit(a, i) for i in range(a)]
    tests = subsets(a)
    def profile(bad, test):
        w = basis[:-1] + [tuple([1]*(a-1)+[0])] if bad else basis
        f = basis[-1] if bad else (1,)*a
        constraints = [w[i] for s in test for i in s]
        if any(len(s) >= 2 for s in test):
            constraints.append(f)
        return rank(constraints, p)
    for test in combinations_with_replacement(tests, a-1):
        assert profile(False, test) == profile(True, test)
    sep = [(i,) for i in range(a)]
    assert (profile(False, sep), profile(True, sep)) == (a, a-1)


def characters(good, bad, p):
    a = len(good[0])
    tests = subsets(2*a)
    count = 0
    for test in combinations_with_replacement(tests, a-1):
        count += 1
        x, y = (rank(differences(points, test), p) for points in (good, bad))
        assert x == y, (test, x, y)
    sep = [(2*i, 2*i+1) for i in range(a)]
    assert [rank(differences(b, sep), p) for b in (good, bad)] == [a, a-1]
    print('character pairs', a, 'prime', p, 'narrow multisets with empty padding', count)


def direct(points, p, pure):
    # Count actual preimages in C_(p^2)^2 times C_p or C_(p^2).
    # Each index set represents the coordinates required to be fixed.
    labels = subsets(4)
    modulus = p*p if pure else p
    first = list(product(range(0, p*p, p), range(0, p*p, p), range(0, modulus, modulus//p)))
    def fixed(z):
        return {i for i, (u, v) in enumerate(points)
                if (z[2]+(modulus//p)*(u*z[0]+v*z[1])) % modulus == 0}
    fibres = {x: dict.fromkeys(labels, 0) for x in first}
    for z in product(range(p*p), range(p*p), range(modulus)):
        x = tuple(p*t % m for t, m in zip(z, (p*p, p*p, modulus)))
        marks = fixed(z)
        for s in labels:
            fibres[x][s] += marks.issuperset(s)
    paths = []
    for parent in labels:
        allowed = [x for x in first if fixed(x).issuperset(parent)]
        paths.append(len(allowed))
        paths.extend(sum(fibres[x][s] for x in allowed) for s in labels)
    fork = sum(f[(0, 1)]*f[(2, 3)] for f in fibres.values())
    return paths, fork


if __name__ == '__main__':
    for a in range(1, 5):
        for p in (2, 3, 5):
            abstract(a, p)
    print('abstract ranks 1 through 4, primes 2, 3, 5 passed')
    good = [(0, 0), (1, 0), (0, 1), (1, 2)]
    bad = good[:3]+[(1, 1)]
    for prime in (3, 5):
        characters(good, bad, prime)
        for pure in (False, True):
            x, u = direct(good, prime, pure)
            y, v = direct(bad, prime, pure)
            assert x == y and v == prime*u and u > 0
            print('pure' if pure else 'mixed', len(x), 'path counts agree, fork counts', u, v)
    rng = Random(14011)
    p = 65537
    pts = [tuple(rng.randrange(p) for _ in range(3)) for _ in range(6)]
    dep = tuple((c+7*(v-u)+11*(y-x)) % p for u, v, x, y, c in zip(*pts[:5]))
    characters(pts, pts[:5]+[dep], p)
