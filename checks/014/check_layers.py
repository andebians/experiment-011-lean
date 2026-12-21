"""Check binary rows for a diagonal example with cyclic factors of unequal orders."""
from itertools import combinations, product
from math import prod

# B = C2^3 acts by coordinate signs on C3 x C9 x C27 x C5 x C25.
factors = [(3, 1, 1), (3, 2, 3), (3, 3, 4), (5, 1, 2), (5, 2, 5)]
subsets = [s for k in range(9) for s in combinations(range(8), k)]


def fixed(mask, b):
    return bin(mask & b).count("1") % 2 == 0


def valuation(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def main():
    for s in subsets:
        last = 1
        for h in range(1, 4):
            size = prod(sum((15**h * x) % (p**a) == 0 and
                            all(fixed(mask, b) or (2*x) % (p**a) == 0 for b in s)
                            for x in range(p**a)) for p, a, mask in factors)
            for prime in (3, 5):
                rows = sum(p == prime and a >= h and all(fixed(m, b) for b in s)
                           for p, a, m in factors)
                if rows != valuation(size, prime)-valuation(last, prime):
                    raise ValueError((s, h, prime))
            last = size
    print("256 subsets, 3 layers, 2 primes: all 1536 differences agree")
    # The even/odd example is a binary trade, not a group sharpness claim.
    for k in range(1, 7):
        rows = list(product((0, 1), repeat=k+1))
        for j in range(k+2):
            for s in combinations(range(k+1), j):
                gap = sum((-1)**sum(row) for row in rows if all(row[i] for i in s))
                if (gap == 0) != (j <= k):
                    raise ValueError((k, s))
    print("parity trades attain the binary bound for k = 1 through 6")


if __name__ == "__main__":
    main()
