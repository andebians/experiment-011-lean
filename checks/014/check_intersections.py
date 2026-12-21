"""Experiment 014. Exhaust the complement permutations for the sign example."""
from itertools import combinations, permutations, product

# Low two bits flip the two F3 coordinates. The high bit acts trivially.
A = list(product(range(3), repeat=2))
B = range(8)
F = [{x for x in A if all(not (b >> i & 1) or x[i] == 0 for i in (0, 1))}
     for b in B]


def size(S):
    return len(set(A).intersection(*(F[b] for b in S)))


def main():
    subsets = [S for k in range(9) for S in combinations(B, k)]
    sizes = {S: size(S) for S in subsets}
    for S in subsets:
        if sizes[S] != min(sizes[T] for k in range(3) for T in combinations(S, k)):
            raise ValueError(("minimum formula", S))
    single = pairs = full = 0
    for tail in permutations(range(1, 8)):
        # Every zero-fixing permutation preserves all integer powers of C2^3.
        beta = (0,) + tail
        def agrees(S):
            return sizes[S] == sizes[tuple(sorted(beta[b] for b in S))]
        if not all(agrees((b,)) for b in B):
            continue
        single += 1
        small = all(agrees(S) for S in combinations(B, 2))
        complete = all(agrees(S) for S in subsets)
        if small != complete:
            raise ValueError(("bound", beta))
        pairs += small
        full += complete
    if size((1, 2)) != 1 or size((1, 5)) != 3 or size((2,)) != size((5,)):
        raise ValueError("transposition example")
    if (single, pairs, full) != (48, 16, 16):
        raise ValueError((single, pairs, full))
    print("5040 permutations, 256 subsets")
    print("singletons:", single, "through pairs:", pairs, "all subsets:", full)


if __name__ == "__main__":
    main()
