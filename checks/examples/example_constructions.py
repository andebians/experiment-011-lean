"""Worked examples for the lower bound (r = 3) and for the exponent-four formula (r = 2).

Each example has four characters b_1, ..., b_4.  The group P = (C_{r^2})^2 x C_r consists of
triples (z1, z2, t), and label j is fixed by (z1, z2, t) when t + b_j(z1, z2) = 0 mod r.
All counts are obtained by listing P, without using the formulas they are compared with.

Python standard library only.  Exit status 0 if every check passes.
"""
from itertools import combinations, permutations, product


def require(condition, label):
    if not condition:
        raise ValueError(label)


def subsets(n):
    return [frozenset(c) for k in range(n+1) for c in combinations(range(n), k)]


class Example:
    def __init__(self, r, forms):
        self.r, self.forms = r, forms
        self.P = list(product(range(r*r), range(r*r), range(r)))
        self.colour = {p: frozenset(j for j, (u, v) in enumerate(forms)
                                    if (p[2]+u*p[0]+v*p[1]) % r == 0) for p in self.P}
        self.fibre = {}
        for p in self.P:
            self.fibre.setdefault(self.parent(p), []).append(p)
        self.first = self.fibre[(0, 0, 0)]

    def parent(self, p):
        q = self.r*self.r
        return (self.r*p[0] % q, self.r*p[1] % q, 0)

    def leaf(self, x, mark):
        return sum(1 for y in self.fibre.get(x, []) if mark <= self.colour[y])

    def count(self, parent_mark, leaves):
        total = 0
        for x in self.first:
            if parent_mark <= self.colour[x]:
                term = 1
                for mark in leaves:
                    term *= self.leaf(x, mark)
                total += term
        return total

    def paths(self):
        labels = subsets(len(self.forms))
        return ([self.count(M, []) for M in labels]
                + [self.count(M, [S]) for M in labels for S in labels])


def truncation():
    left = Example(3, [(0, 0), (1, 0), (0, 1), (1, 2)])
    right = Example(3, [(0, 0), (1, 0), (0, 1), (1, 1)])
    a, b = left.paths(), right.paths()
    require(len(a) == 16+256 and a == b, "path counts")
    print("r = 3:", len(a), "path counts agree on the two sides")
    pairs = [frozenset({0, 1}), frozenset({2, 3})]
    u, v = left.count(frozenset(), pairs), right.count(frozenset(), pairs)
    print("r = 3: fork with leaves marked {1,2} and {3,4}:", u, "and", v)
    require((u, v) == (81, 243), "fork counts")
    # Relabelling: some permutation of the four labels turns one side into the other.
    good, bad = left.forms, right.forms
    found = []
    for perm in permutations(range(4)):
        for m in product(range(3), repeat=4):
            if (m[0]*m[3]-m[1]*m[2]) % 3 == 0:
                continue
            for c in product(range(3), repeat=2):
                image = [((m[0]*x+m[1]*y+c[0]) % 3, (m[2]*x+m[3]*y+c[1]) % 3) for x, y in good]
                if all(image[perm[i]] == bad[i] for i in range(4)):
                    found.append(perm)
    require(found and (0, 1, 2, 3) not in found, "relabelling")
    print("r = 3: affine maps with a nontrivial permutation of the labels:", len(found),
          "; with the identity permutation: 0")


def dim(space):
    return len(space).bit_length()-1


def span(vectors):
    out = {(0, 0, 0, 0)}
    for v in vectors:
        out |= {tuple((x+y) % 2 for x, y in zip(v, w)) for w in out}
    return out


def binary():
    side = Example(2, [(0, 0), (1, 0), (0, 1), (1, 1)])
    P, T = side.P, side.first
    leaves = [frozenset({0, 1}), frozenset({2, 3})]
    everything = frozenset(range(4))
    M = {p for p in P if everything <= side.colour[p]}
    Y = [p for p in P if side.parent(p) in M]
    require(M == {(2*i, 2*j, 0) for i in range(2) for j in range(2)}, "common subgroup")
    require((len(Y), len(T)) == (32, 8), "Y and T")
    value = lambda j, p: 0 if j in side.colour[p] else 1
    vectors = list(product(range(2), repeat=4))
    ker = lambda S: {c for c in vectors if all(sum(c[j]*value(j, p) for j in range(4)) % 2 == 0 for p in S)}
    kA, kB = ker(Y), ker(T)
    require(kA == {(0, 0, 0, 0), (1, 1, 1, 1)}, "ker A")
    require(kB == {c for c in vectors if sum(c) % 2 == 0}, "ker B")
    D = span(c for c in kB for I in leaves if all(c[j] == 0 for j in range(4) if j not in I))
    require(D == {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)}, "D")
    choices = [sum(1 for p in T if I <= side.colour[p]) for I in leaves]
    formula = len(Y)//len(T)*choices[0]*choices[1]*2**dim(D & kA)//2**dim(D)
    direct = side.count(frozenset(), leaves)
    print("r = 2: |Y| =", len(Y), " |T| =", len(T), " dim D =", dim(D),
          " dim(D & ker A) =", dim(D & kA), " choices per leaf =", choices)
    print("r = 2: formula", formula, " direct count", direct)
    require(choices == [4, 4] and formula == direct == 32, "binary fork count")


if __name__ == "__main__":
    truncation()
    binary()
    print("OK")
