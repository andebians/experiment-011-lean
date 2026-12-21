"""Exhaustive labelled cyclic-quotient triples, comparing paths to full trees."""
from itertools import product


def check(moduli):
    points = list(product(*(range(m) for m in moduli)))
    index = {x: i for i, x in enumerate(points)}
    parent = [index[tuple(2*t % m for t, m in zip(x, moduli))] for x in points]
    torsion = [i for i, v in enumerate(parent) if v == 0]
    fibres = {i: [k for k, j in enumerate(parent) if j == i] for i in torsion}
    # All homomorphisms to C4, retaining each distinct kernel once.
    kernels = sorted({tuple(sum(a*b*(4//m) for a, b, m in zip(x, y, moduli)) % 4 == 0
                            for x in points) for y in points})
    seen = {}
    for a, b, c in product(kernels, repeat=3):
        marks = [i+2*j+4*k for i, j, k in zip(a, b, c)]
        # Record exact colours. Boolean inclusion-exclusion is invertible.
        one = [0]*8
        two = [0]*64
        tree = []
        for i in torsion:
            one[marks[i]] += 1
            for k in fibres[i]:
                two[8*marks[i]+marks[k]] += 1
            if i:
                tree.append((marks[i], tuple(sorted(marks[k] for k in fibres[i]))))
        key = (tuple(one), tuple(two))
        value = tuple(sorted(tree))
        assert seen.setdefault(key, value) == value
    print(moduli, len(kernels), 'kernels,', len(kernels)**3, 'triples,',
          len(seen), 'path signatures, each determines one tree')


if __name__ == '__main__':
    for shape in [(4, 4), (4, 4, 2), (4, 4, 4)]:
        check(shape)
