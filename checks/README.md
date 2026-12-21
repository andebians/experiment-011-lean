# Finite checks

Fourteen programs compare statements of the paper with direct enumeration on small groups. They are **tests, not
proofs**: no proof in the paper or in the Lean project uses them, and they say nothing beyond the listed parameters.

```sh
python3 checks/run_checks.py                 # all
python3 checks/run_checks.py 011             # or 014, or examples
```

Python 3.10 or later, standard library only, no network, no files written. Do not use `python -O`, since some
scripts rely on `assert`. The runner compares each output with the recorded text in `expected/`, except for the
floating-point digits of `check_asymptotic.py`. The last line is `ALL 14 SCRIPTS PASSED`, and any failure gives a nonzero exit
status. All scripts together take a few seconds. `check_markers.py` needs about 360 MB of memory, the others less than 20 MB.

| Script | Statement (version 2) | Exact scope |
| --- | --- | --- |
| `011/check_markers.py` | Corollary 21, Theorem 18(i) | orbit enumeration against the formula for `q = 7, 11, 13, 17, 19, 23` at `m = floor(q/2)`; line profiles for every admissible `m` for `q <= 13` |
| `011/check_abelian.py` | Theorem 18(i) | line sizes and stabilisers for `q = 7, 11, 13`; equal degree counts for the two groups of Example 19 at `Q = 8, 29` |
| `011/check_matchings.py` | Proposition 22 | all row-preserving matchings over `F_7` for the marker sets `{0,1,2}` and `{0,1,3}` |
| `011/check_witnesses.py` | Proposition 23 | exhaustive counts on single classes and on small complete groups; class sizes and unit orders for `q = 7`, `Q = 8, 29`; exact checks of a ratio bound |
| `011/check_asymptotic.py` | Proposition 24 | floating-point evaluation of the exact products for `q = 7`, `m = 3`, `Q = 8, 64, 512, 4096` |
| `014/check_hall.py` | Sections 2.2 and 2.3 | lifted and base tree counts in one split group of order 2100 |
| `014/check_intersections.py` | Example 4, Corollary 6 | all 5040 permutations fixing the identity of the complement in the sign example |
| `014/check_layers.py` | Corollary 6, Lemma 5 | one diagonal action with cyclic factors of different orders; parity rows for `k = 1..6` |
| `014/check_branching.py` | Proposition 7, Section 2.3 | all two-valued colourings constant on generators of cyclic subgroups, for `C8, C9, C4 x C2, C4^2, C3^2, C5`, with the widths of Proposition 7; separation of primes for paths in `C4 x C3` |
| `014/check_sharpness.py` | Theorem 12, Corollary 14 | rank patterns for ranks 1 to 4 at `r = 2, 3, 5`; character examples of rank 2 at `r = 3, 5` and one of rank 3 at `r = 65537` |
| `014/check_binary_paths.py` | Theorem 16 | all ordered triples of subgroups with cyclic quotient in `C4^2`, `C4^2 x C2`, `C4^3` |
| `014/check_hierarchy.py` | Section 9 | all powers for the pair of order 147 and an analogous pair of order 605 |
| `examples/example_branching.py` | Example 11, Theorem 10 | every number in Example 11; paths against full trees for all ordered triples of subgroups with cyclic quotient in `C9 x C3`, `C9^2`, `C25 x C5` |
| `examples/example_constructions.py` | Examples 15 and 17 | every count in the two examples, by listing the group; the affine maps between the two sets of points |

Passing does not show that two power digraphs are isomorphic for the large marker groups. That follows from the proof of
Theorem 18.

The twelve programs in `011/` and `014/` are unchanged copies from the directories
[011](https://github.com/andebians/math-experiments/tree/b6325ee85d94f165707df73e33a3151801e186479cd1eedf28325ae15b2be5a7/experiments/011)
and [014](https://github.com/andebians/math-experiments/tree/b6325ee85d94f165707df73e33a3151801e186479cd1eedf28325ae15b2be5a7/experiments/014)
of andebians/math-experiments. The two programs in `examples/` were written for version 2. `logs/run_2026-12-21.log` is the
output of a complete run with Python 3.15.2, with the hashes of the programs.
