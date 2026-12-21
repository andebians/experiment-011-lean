"""Test the tree quotient and primary factorisation on a split group of order 2100."""
from collections import Counter, defaultdict
from itertools import product
from math import prod

# (a mod 25, c mod 7, i mod 4, j mod 3)
A = list(product(range(25), range(7)))
B = list(product(range(4), range(3)))
one = (0, 0, 0, 0)
U, V = 35, 6


def mul(x, y):
    a, c, i, j = x
    b, d, k, l = y
    return ((a + 7**i*b) % 25, (c + (-1)**i * 2**j*d) % 7,
            (i+k) % 4, (j+l) % 3)


def power(x, t):
    r = one
    while t:
        if t % 2:
            r = mul(r, x)
        t //= 2
        x = mul(x, x)
    return r


def fixed(x):
    return tuple(a for a in A if mul(a+(0, 0), x) == mul(x, a+(0, 0)))


def hist(nodes, root, parent, colour, shape):
    # Each entry after the root refers to an earlier parent.
    children = defaultdict(list)
    for x in nodes:
        children[parent(x)].append(x)
    out = Counter()
    path = [root]

    def visit():
        if len(path) > len(shape):
            out[tuple(colour[x] for x in path)] += 1
            return
        for x in children[path[shape[len(path)-1]]]:
            path.append(x)
            visit()
            path.pop()
    visit()
    return out


def constrained(h, restrictions):
    return sum(n for labels, n in h.items()
               if all(a in X for a, X in zip(restrictions, labels)))


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    group = [a+b for a in A for b in B]
    lifts = [x for x in group if power(x, 12) == one]
    assert {x for x in group if power(x, 175) == one} == {a+(0, 0) for a in A}
    for x in group:
        a = power(x, V**60)
        b = power(x, U**2)
        assert a[2:] == (0, 0) and b in lifts and mul(a, b) == x
    colour = {x: fixed(x) for x in lifts}
    assert len(set(colour.values())) == 4
    bare = [(0, 0)+b for b in B]
    parts = [[x for x in bare if x[j] == 0] for j in (2, 3)]
    for shape in ((0,), (0, 1), (0, 1, 1), (0, 1, 2)):
        def count(nodes):
            return hist(nodes, one, lambda x: power(x, V), colour, shape)
        # Count lifted assignments by pushing leaf counts upwards.
        children = defaultdict(list)
        for x in lifts:
            children[power(x, V)].append(x)

        def local(i, x):
            h = Counter({((i, colour[x]),): 1})
            for j, par in enumerate(shape, 1):
                if par != i:
                    continue
                child = Counter()
                for y in children[x]:
                    child.update(local(j, y))
                merged = Counter()
                for a, m in h.items():
                    for b, n in child.items():
                        merged[a+b] += m*n
                h = merged
            return h
        raw = local(0, one)
        decoded = Counter()
        for seq, n in raw.items():
            labels = tuple(X for _, X in sorted(seq))
            factor = prod(len(labels[par])//len(labels[j])
                          for j, par in enumerate(shape, 1))
            assert n % factor == 0
            decoded[labels] += n//factor
        assert decoded == count(bare)
        pieces = [count(part) for part in parts]
        for R in product([(0, 0), (1, 0), (0, 1), (1, 1)], repeat=len(shape)+1):
            factors = [constrained(h, R) for h in pieces]
            assert constrained(decoded, R) == prod(factors)
            for n, p in zip(factors, (3, 2)):
                assert n > 0
                while n % p == 0:
                    n //= p
                assert n == 1
        print(shape, sum(raw.values()), 'lifted,', sum(decoded.values()), 'base')
    print(len(group), 'elements,', len(lifts), 'Hall-side elements, OK')


if __name__ == '__main__':
    main()
