"""Exhaust the reduced row-preserving incidence isomorphisms over F7."""
from itertools import permutations


def count(D, E):
    total = 0
    for g in permutations(range(7)):
        for h in permutations(E):
            # Both source sets contain 0 as their first marker, fixing f.
            f = [(v-h[0]) % 7 for v in g]
            if all(g[(i+d) % 7] == (f[i]+z) % 7
                   for d, z in zip(D, h) for i in range(7)):
                total += 1
    return total


if __name__ == "__main__":
    markers = [(0, 1, 2), (0, 1, 3)]
    counts = [[count(D, E) for E in markers] for D in markers]
    if counts != [[14, 0], [0, 21]]:
        raise ValueError(counts)
    print("row-preserving matching counts:", counts)
