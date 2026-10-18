# Relative complex normal index

Two frozen Lean sources, 28 public declarations, namespace `Poincare4D.ComplexNormalIndex`. This batch proves a generic invariant of continuous complex maps with finite regular zero sets. It does not define an immersed-core relative intersection invariant or identify a preferred framing.

`zeroSet r f` is exactly `{z | z ∈ closedBall 0 r ∧ f z = 0}`. `zeroSign f z : ℤ` is the sign of the determinant of the actual real Fréchet derivative. `normalIndex r f` is the `finsum` of these signs over that actual zero-set subtype.

`ComplexNormalCoordinates.lean` (20 public declarations) uses `Complex.orthonormalBasisOneI.repr` as the same linear isometry on source and target. `zeroSetEquiv` is an explicit equivalence of the actual zero subtypes in the two coordinate spaces, including both inverse formulas. The full derivative formula holds by composition with the two continuous linear equivalences, and `det_fderiv_euclideanMap` applies determinant invariance under linear conjugation. The coordinate isometry transports the closed ball, sphere, continuity, differentiability, and the complete sign sum.

`ComplexNormalIndex.lean` (8 public declarations) identifies the transported sign sum with the reference's homological local-degree sum. Its two principal endpoints are:

- `normalIndex_eq_of_eqOn_sphere`: for a positive radius, continuity on the closed disk, finite endpoint zero sets, nonzero boundary values, differentiability with nonzero determinant at every endpoint zero, and equality on the boundary, the two normal indices agree.
- `normalIndex_eq_of_boundaryHomotopy`: the same conclusion follows from an actual jointly continuous homotopy of the two boundary maps through nonzero values. No finiteness or regularity of interior zeros during a homotopy is assumed.

The proof imports the existing genuine finite-puncture additivity and boundary-homotopy results from `DifferentialGeometry.Topology.LocalDegree.FiniteHomotopy`, and the derivative/local-degree comparison from `DifferentialGeometry.Topology.LocalDegree.Determinant`. Those reference modules were built on official Lean 4.35 before this development; see `../relative_normal_index_probe/` for the separate build and interface evidence. No reference or canonical source was changed.

## Author verification

From the project root:

```sh
python3 research/complex_normal_index/verify.py
```

Final author gate: PASS on official Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). Both complete sources were compiled into fresh private objects with empty diagnostics. All 28 public definitions, abbreviations, and theorems were queried: only `Classical.choice`, `Quot.sound`, and `propext` occur. All 4,653 transitive source hashes and nine configuration/checker hashes were unchanged; frozen-source hashes match; forbidden-token and unresolved-import scans are empty. Exact source hashes are in `source-freeze.json`; commands, environment, full queries/logs, and before/after hashes are in `evidence/`. The machine-readable endpoint is `evidence/verification.json`.

These are author checks; independent review is recorded separately by the root agent. The actual cutoff-field example belongs to the separately authored `../corrected_normal_index/` consumer. Neither a single-field computation nor this generic disk-degree invariance supplies the remaining peripheral longitude or relative immersed-intersection comparison.
