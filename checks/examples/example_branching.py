"""Worked example for the image-rank branching bound (Example "one path instead of a fork").

P = C_9 x C_3, written additively as pairs (z, t); the parent map is multiplication by 3.
Every number quoted in the example is recomputed by listing all assignments.  Afterwards the
sufficiency statement is tested on small labelled families: for all ordered triples of
subgroups with cyclic quotient, the counts of paths of length at most two determine the whole
coloured rooted tree.  That is a finite test and is not used in any proof.

Python standard library only.  Exit status 0 if every check passes.
"""
from itertools import product


def require(condition, label):
    if not condition:
        raise ValueError(label)


P = list(product(range(9), range(3)))
ZERO = (0, 0)


def parent(x):
    return (3*x[0] % 9, 0)


def fork(root_child_mark, leaf_marks):
    """Assignments: a root child x with 3x = 0 and leaves y_i with 3y_i = x, all marks obeyed."""
    total = 0
    for x in P:
        if parent(x) != ZERO or not root_child_mark(x):
            continue
        term = 1
        for mark in leaf_marks:
            term *= sum(1 for y in P if parent(y) == x and mark(y))
        total += term
    return total


def worked_example():
    everything = lambda x: True
    M = lambda x: x[0] == 0                  # kernel of a character of order 9
    S1 = lambda x: x[1] == 0                 # kernel of the character t
    S2 = lambda x: x[0] % 3 == 0             # kernel of the character z mod 3
    for name, mark in (("M", M), ("S1", S1), ("S2", S2)):
        members = [x for x in P if mark(x)]
        require(all(mark(((a[0]+b[0]) % 9, (a[1]+b[1]) % 3)) for a in members for b in members),
                name + " is a subgroup")
    K = {parent(x) for x in P}
    require(K == {(0, 0), (3, 0), (6, 0)}, "power image")

    # (a) Two unequal branches: the branch S1 contributes a constant factor on K.
    full, kept, omitted = fork(everything, [S1, S2]), fork(everything, [S2]), fork(everything, [S1])
    at_identity = sum(1 for y in P if parent(y) == ZERO and S1(y))
    print("fork (S1, S2):", full, " path S2:", kept, " value of S1 at the identity:", at_identity)
    require((full, kept, omitted, at_identity) == (27, 9, 9, 3), "case (a)")
    require(full == at_identity*kept, "case (a), reduction")

    # (b) A mark can carry the whole intersection inside K; a branch must then be retained.
    full, one, none = fork(M, [S1, S1]), fork(M, [S1]), fork(M, [])
    print("mark M with two branches S1:", full, " with one:", one, " with none:", none)
    require((full, one, none) == (9, 3, 3), "case (b)")
    require(full == at_identity*one, "one branch retained")
    wrong = at_identity**2*none
    print("dropping both branches would predict", wrong, "instead of", full)
    require(wrong == 27, "case (b), wrong prediction")

    # Vertex bounds of the three successive statements, with r = 3, h = 2, |P[3]| = 9.
    r, h, D, rank, image_rank = 3, 2, 9, 2, 1
    b0, b1 = (D-1)//(r-1), D//r
    first = 2+b0*sum(b1**i for i in range(h-1))
    second = 1+sum(rank**i for i in range(h))
    third = 1+sum(image_rank**i for i in range(h))
    print("vertex bounds:", first, second, third)
    require((first, second, third) == (6, 4, 3), "vertex bounds")


def paths_determine_tree(moduli, r, exponent):
    points = list(product(*(range(m) for m in moduli)))
    index = {x: i for i, x in enumerate(points)}
    par = [index[tuple(r*c % m for c, m in zip(x, moduli))] for x in points]
    first = [i for i, v in enumerate(par) if v == 0]
    fibre = {i: [k for k, j in enumerate(par) if j == i] for i in first}
    kernels = sorted({tuple(sum(a*b*(exponent//m) for a, b, m in zip(x, y, moduli)) % exponent == 0
                            for x in points) for y in points})
    seen, trees = {}, set()
    for triple in product(kernels, repeat=3):
        colour = [a+2*b+4*c for a, b, c in zip(*triple)]
        one, two, tree = [0]*8, [0]*64, []
        for i in first:
            one[colour[i]] += 1
            for k in fibre[i]:
                two[8*colour[i]+colour[k]] += 1
            if i:
                tree.append((colour[i], tuple(sorted(colour[k] for k in fibre[i]))))
        key, value = (tuple(one), tuple(two)), tuple(sorted(tree))
        require(seen.setdefault(key, value) == value, (moduli, triple))
        trees.add(value)
    print("moduli", moduli, ":", len(kernels), "kernels,", len(kernels)**3, "triples,",
          len(seen), "path signatures, each determines one tree")


if __name__ == "__main__":
    worked_example()
    paths_determine_tree((9, 3), 3, 9)      # image rank 1
    paths_determine_tree((9, 9), 3, 9)      # pure product of image rank 2
    paths_determine_tree((25, 5), 5, 25)    # image rank 1
    print("OK")
