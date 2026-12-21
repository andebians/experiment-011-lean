# Reconstruction from two power maps in finite groups: Lean project, checks and manuscript

This repository accompanies version 2 of the paper *Reconstruction from two power maps in finite
groups. Coprime abelian factors, affine classification and exact witness counts*
([PDF](paper/PowerMaps.pdf), [source](paper/PowerMaps.tex)).

## Claims and evidence

| Result of the paper | Evidence | Where |
| --- | --- | --- |
| Theorem 1. For split extensions of abelian groups with matching coprime orders, one bijection respecting the powers rad\|A\| and rad\|B\| implies one respecting all integer powers | written proof and Lean | [TwoPowers](PowerMaps/TwoPowers.lean) |
| Theorems 9 and 10. Rank and image-rank bounds for the branching of the tree tests | written proof and Lean | [Uniform](PowerMaps/Uniform.lean), [PowerRank](PowerMaps/PowerRank.lean), [PowerWidth](PowerMaps/PowerWidth.lean) |
| Theorem 18. Marker family: single powers see nothing, the pair {p, q} recognises affine equivalence | written proof and Lean | [Individual](PowerMaps/Individual.lean), [AffineIso](PowerMaps/AffineIso.lean), [Lines](PowerMaps/Lines.lean) |
| Propositions 22 and 23. Exact numbers of witnesses | written proof and Lean | [RowCount](PowerMaps/RowCount.lean), [ClosedCount](PowerMaps/ClosedCount.lean) |
| Proposition 24. Asymptotics of the witness ratio | written proof; Lean for the products without the common factor | [LogXY](PowerMaps/LogXY.lean), [Expansion](PowerMaps/Expansion.lean), [Growth](PowerMaps/Growth.lean) |
| Corollary 2, Proposition 3, Corollary 6 (reduction to rows), Theorem 12 (lower bounds, pure products), Lemma 13, Corollary 14, Theorem 16 (exponent four), Corollary 21 (number of classes), relations (1) | **written proof only** | [paper](paper/PowerMaps.pdf) |

The formalisation is partial. [STATEMENTS.md](STATEMENTS.md) reproduces the main formal statements with
all definitions specific to this project that they use, and states each difference from the text. The finite computations in
[checks/](checks/README.md) are tests on small groups. No proof uses them.

## Reproduce

Requirements: [elan](https://github.com/leanprover/elan), Git, Python 3.10 or later. The project pins Lean 4.34.1
([lean-toolchain](lean-toolchain)) and all nine dependencies, including Mathlib
([lake-manifest.json](lake-manifest.json)).

```sh
lake exe cache get               # prebuilt Mathlib files
lake build                       # all 76 proof modules, the statement audit and the root
python3 checks/run_checks.py     # 14 finite checks, a few seconds
```

`lake build` ends with `Build completed successfully` and prints the axioms of 25 named statements. Each line
must list only `propext`, `Classical.choice` and `Quot.sound` or a subset of them. `run_checks.py` ends with
`ALL 14 SCRIPTS PASSED`.

The full verification is

```sh
./verify.sh                                          # or, with dependencies installed:
SKIP_CACHE=1 LEAN_NUM_THREADS=3 ./verify.sh
```

It checks the dependency revisions, hashes and scans the sources, builds, checks the axiom reports and replays all
78 project modules with Lean's `leanchecker`. The last line is `== done: all checks passed ==`. It took about 16
minutes with three threads on an Apple silicon laptop. The replay covers the modules of this project against the
pinned dependencies; it does not replay Mathlib.

[certxiv.json](certxiv.json) lists the finite checks for the certXiv replay, in three groups. The Lean project in the top
directory is built there as before.

## Contents

| Path | Content |
| --- | --- |
| `PowerMaps.lean`, `PowerMaps/` | Lean sources; `PowerMaps/Audit/Statements.lean` imports every module and checks the 25 names |
| `STATEMENTS.md` | main formal statements, definitions, differences from the paper |
| `checks/` | finite checks, recorded outputs, log |
| `paper/` | manuscript source, PDF, bibliography |
| `logs/` | records of earlier runs of `verify.sh`; see [logs/README.md](logs/README.md) |
| `verify.sh` | full verification |

## Provenance and status

The Lean sources come from the [011](https://github.com/andebians/math-experiments/tree/b6325ee85d94f165707df73e33a3151801e186479cd1eedf28325ae15b2be5a7/experiments/011/lean)
and [014](https://github.com/andebians/math-experiments/tree/b6325ee85d94f165707df73e33a3151801e186479cd1eedf28325ae15b2be5a7/experiments/014/lean)
directories of andebians/math-experiments, with the prefix `PowerMaps` added to local imports. They are unchanged since
version 1 of the paper. The [first snapshot](https://github.com/andebians/experiment-011-lean/tree/9c5ace4dd561a1ee8901f5a2208dc9e419a5057a) of this
repository covered marker rigidity alone.

This is AI-assisted work. No independent human expert has reviewed it.
