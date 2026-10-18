# Independent review: arbitrary-phase circle degree and actual boundary winding

Result: **PASS**, 2026-10-16. No defect or requested source change was found. No author proof, frozen dependency, canonical source, or configuration was modified.

## Reviewed objects and independence

The independent mathematical review covers the complete private/public bodies of the following two root-authored files, including their actual imported definitions:

| Source | Public declarations | SHA-256 |
| --- | ---: | --- |
| `research/circle_degree_winding/CircleDegreeWinding.lean` | 6 | `4c0a1bbf3d086708818d838560c2e485c86724fb991eefc56826809801657312` |
| `research/circle_degree_winding/BoundaryWindingFormula.lean` | 5 | `880a01a6a9a8212b0fb1932845e4731f368b6c8693666cfc0d215ba482d35af8` |

The five `circle_homology_winding` files were authored by this reviewer and previously independently reviewed by `cell_stretching`. They are freshly rebuilt dependencies here, **not** new independent review objects. The other three raw dependencies are `NativeWindingTransport`, `BallBoundaryDegree`, and `ComplexBoundaryDegree`. The manifest records all eight exact dependency hashes. No author batch objects were used: all eight raw dependencies and both reviewed files were compiled to this review's own `objects/` directory, which precedes the canonical environment in `LEAN_PATH`.

## Mathematical review

1. `centeringHomotopy` chooses one real representative of the fixed value `ρ 0` and continuously rotates the target along its scalar multiples. At time zero it is the original map, and at time one it is literally `ρ z - ρ 0`. The proof does not require a continuous representative choice as `ρ` varies and does not assume `ρ 0 = 0`.
2. The conjugated homotopy is an actual sphere-map homotopy. The based degree result is applied only to the centered map, whose zero-basepoint equation is proved. The subsequent native winding comparison uses the explicit endpoint casts and target-translation invariance in their correct directions. This yields the winding of the original positive loop mapped by the original arbitrary-phase map. It does not replace free homotopy by a fixed-basepoint homotopy.
3. The standard positive loop is identified pointwise with `FramingInvariant.baseCircleLoop`. The boundary-degree consumer uses the actual complex/Euclidean sphere coordinate conjugacy and the already proved normal-index-to-boundary-degree theorem, retaining finite zero set, boundary nonvanishing, and regular-zero assumptions.
4. `normalAngle_boundaryMap` proves equality of the entire literal circle maps. Its final proof first applies the common phase-coordinate inverse and then subtype extensionality, so the subsequent radius-three coordinate rewrite does not rewrite dependent nonzero witnesses. The formula evaluates the actual field at the actual outer-circle point; it is not only a winding-number equality or a centre-section statement.
5. The signed-count formula retains continuity and the norm bound on the closed radius-three disk, a nonzero reference normal value, whole-hole constancy, finite zeros, differentiability and nonzero determinants at those zeros, and nonzero values on the whole outer sphere. The finite signed count is the actual count from the imported geometric classification. Its correction term is `-2` for `negative = true` and `+2` otherwise. Integer arithmetic then gives the iff with `CorrectedBoundaryTwist.exponent`, respectively `+2` and `-2`. No positive-real reference value or shared target basepoint is introduced.

## Fresh official kernel and axiom checks

Command: `python3 research/circle_degree_winding_peer_review/verify.py`.

Toolchain: official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, arm64 Apple Darwin. All ten complete-source runs (eight raw dependencies plus two reviewed sources) exited zero with empty diagnostic logs. The separate all-public audit queried exactly **11** distinct declarations, including the named definitions and theorems found by a whitespace-tolerant parser. All axiom sets are contained in `{propext, Classical.choice, Quot.sound}`; the forbidden-token and unresolved-import scans are empty.

Actual recursive import headers resolved **5,394** source files. The before/after ledger tracks **5,439** files in total, including **33** project/package configuration files and the frozen manifests/checkers. Every tracked hash is unchanged, and all two source plus eight raw-dependency freeze hashes match.

Evidence is in `evidence/verification.json`, `evidence/source-hashes-before.json`, `evidence/source-hashes-after.json`, `evidence/declarations.json`, `evidence/environment.json`, the ten source logs, and `evidence/all-public-axioms.log`. The checker itself is `verify.py` in this review directory.

## Exact scope

The batch proves the arbitrary-target-phase degree/native-winding bridge and the complete signed-count/winding formula for the stated bounded whole-hole-constant finite-regular normal-graph class. It does not establish an invariant under arbitrary ambient perturbations, identify a preferred parent framing, prove an ambient isotopy, show Casson-handle standardness, or complete the original four-dimensional Poincaré formalization.
