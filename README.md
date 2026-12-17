# Experiment 011 Lean project

Standalone Lean 4 project for [Reconstruction from two power maps in finite groups](https://github.com/andebians/math-experiments/blob/b6325ee85d94f165707df73e33a3151801e186479cd1eedf28325ae15b2be5a7/experiments/011-014/note.pdf), joint working draft 6 of experiments 011 and 014. Prepared for a certXiv TCB-0 replay. The project includes the reconstruction modules from 014, so a single checkout suffices.

## Build and verify

Install [elan](https://github.com/leanprover/elan), Git and Python 3. The project pins Lean 4.34.1 in [lean-toolchain](lean-toolchain) and all nine dependencies in [lake-manifest.json](lake-manifest.json).

Run from the repository root.

```sh
lake exe cache get
lake build
```

The default target [PowerMaps](PowerMaps.lean) imports the [statement audit](PowerMaps/Audit/Statements.lean), which imports all 76 proof modules. The root prints the axiom dependencies of 17 named results. The package name `powerMaps` lets `lake env leanchecker -v` select the entire `PowerMaps` library by default. The verification script compares the replay list against all 78 source paths.

For the full check, run `./verify.sh`. This fetches the prebuilt Mathlib files, checks dependency revisions, hashes and scans the sources, builds the default library, checks the axiom reports and runs Lean's kernel checker on all 78 project modules including the audit and root. Use `SKIP_CACHE=1 ./verify.sh` if the dependencies and cache are already installed. The script defaults to four Lean threads. On a machine with less memory use `LEAN_NUM_THREADS=2 ./verify.sh`. For a direct replay after the build use `LEAN_NUM_THREADS=4 lake env leanchecker -v`. Avoid concurrent replays on the same machine. The script uses a POSIX shell, shasum and Python 3 with its standard library.

The [verification log](logs/verify_fresh.log) and [timing record](logs/verify_fresh_time.txt) record a local run starting without compiled project modules. The [standalone repeat](logs/verify_repeat.log) used the compiled modules and returned exit status zero. The results are independent of any later certXiv replay. The script checks the project modules against the pinned dependencies. A separate replay including imported declarations in the original module layout appears in the [joint verification record](https://github.com/andebians/math-experiments/blob/b6325ee85d94f165707df73e33a3151801e186479cd1eedf28325ae15b2be5a7/experiments/011-014/verification.txt).

## Formal scope

| Result | Entry points |
| --- | --- |
| Affine rigidity and the example over seven elements | [MarkerRigidity](PowerMaps/MarkerRigidity.lean) |
| Classification under the diagonal action hypotheses | [AffineIso](PowerMaps/AffineIso.lean) |
| Degree histograms and a separate witness for each integer power | [DegreeFormula](PowerMaps/DegreeFormula.lean), [Individual](PowerMaps/Individual.lean) |
| Exact witness products and the independent injection bound | [ClosedCount](PowerMaps/ClosedCount.lean), [Abundance](PowerMaps/Abundance.lean) |
| Finite error, log expansion and growth of the difference of log products | [LogXY](PowerMaps/LogXY.lean), [Expansion](PowerMaps/Expansion.lean), [Growth](PowerMaps/Growth.lean) |
| Two radical powers for matched coprime abelian factors | [TwoPowers](PowerMaps/TwoPowers.lean) |
| Width upper bound for the fixed-label complement test and number of vertices | [PowerRank](PowerMaps/PowerRank.lean), [PowerWidth](PowerMaps/PowerWidth.lean) |

The manuscript also contains written proofs. These include the width lower bounds, pure-product and exponent-four refinements, the reduction for unmatched presentations, Burnside enumeration and the assembly of the hierarchy. The witness ratio uses cancellation of a positive common incidence factor. The Lean replay covers the formal statements under their displayed hypotheses.

## Source and history

The proof sources come from the [011](https://github.com/andebians/math-experiments/tree/b6325ee85d94f165707df73e33a3151801e186479cd1eedf28325ae15b2be5a7/experiments/011/lean) and [014](https://github.com/andebians/math-experiments/tree/b6325ee85d94f165707df73e33a3151801e186479cd1eedf28325ae15b2be5a7/experiments/014/lean) directories of andebians/math-experiments at commit `b6325ee85d94f165707df73e33a3151801e186479cd1eedf28325ae15b2be5a7`. Local imports have the PowerMaps prefix and trailing whitespace at the end of files is normalised. The mathematical declarations are unchanged. The root, statement audit and verification script follow the [experiment 001](https://github.com/andebians/experiment-001-lean) layout.

The [earlier snapshot](https://github.com/andebians/experiment-011-lean/tree/9c5ace4dd561a1ee8901f5a2208dc9e419a5057a) covered marker rigidity alone. Its [original log](logs/marker_only.log) is retained for comparison. The [joint project](https://github.com/andebians/math-experiments/tree/b6325ee85d94f165707df73e33a3151801e186479cd1eedf28325ae15b2be5a7/experiments/011-014) contains the manuscript, links to the finite checks, literature comparison and revision history. This work was AI-assisted and awaits independent human review.
