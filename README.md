# 011 · Affine rigidity of marker matchings

Partial Lean 4 formalization for [Experiment 011](https://github.com/andebians/math-experiments/tree/main/experiments/011). AI-assisted, pending independent review. The [source](MarkerRigidity.lean) uses only Std.

## What is proved

- `MarkerRigidity.affine` derives the affine form from the transversal equations for two distinct markers with distinct images. Its explicit hypotheses include the arithmetic and cyclic generation properties in `Laws`.
- `lawsSeven` verifies those hypotheses for Fin 7. `seven` excludes all nonconstant three-term arithmetic progressions in {0,1,3}.
- `noMatchingSeven` combines these facts to rule out the matching equations for {0,1,2} and {0,1,3}. The group construction, incidence recovery, arbitrary prime-field instance and orbit count remain hand arguments.

## Replay

Install the version in [lean-toolchain](lean-toolchain) with elan. Run `sh verify.sh` from a clean checkout. This builds the root module, prints types and axiom dependencies via [Audit.lean](Audit.lean), and runs leanchecker on MarkerRigidity. The [local replay transcript](logs/replay.txt) covers this module with the installed standard library. No Mathlib download or Python package is required.
