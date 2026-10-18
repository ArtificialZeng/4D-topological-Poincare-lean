# Ball degree and the actual normalized boundary sphere map

Frozen source: `BallBoundaryDegree.lean`, SHA-256 `a73a1b839bfb8e4d946a834e1915b396e4a8cf1e1f91e802c7cb82795ed01d0b`. Namespace: `Poincare4D.BallBoundaryDegree`. Eleven public declarations.

For every `d : ℕ`, center `a : EuclideanSpace ℝ (Fin (d + 1))`, positive radius `r`, continuous map `f` on `closedBall a r`, and a proof that `f` is nonzero on the entire boundary, the terminal theorem is:

`euclideanBallDegree_eq_normalizedBoundaryDegree a r hr f hb`.

It identifies the existing relative-homology ball degree with the existing sphere degree of `normalizedBoundaryMap a r hr f hb`. No finiteness of the zero set, differentiability, regular-value assumption, or desired degree equality is an input.

The source boundary is parametrized by the actual homeomorphism whose underlying map is `v ↦ a + r • v`. `boundaryPoint` records its value in the closed ball, and `boundaryPoint_mem_sphere` proves that every such point is on the original boundary. `boundaryToPuncture` evaluates the actual `f` there, with nonzero membership supplied by `hb`. The target radial homotopy equivalence gives the actual normalized boundary value `‖f (boundaryPoint v)‖⁻¹ • f (boundaryPoint v)`, proved by `normalizedBoundaryMap_apply`.

The proof first establishes `normalizedBoundaryMap_homology`, an equality of full homology morphisms. It uses the reference's genuine naturality of the relative reduced connecting isomorphism and functoriality of reduced homology. The new explicit `boundaryHomeomorph` agrees definitionally with the private parametrization used inside the reference's public `closedBallBoundaryHomologyIso`; `closedBallBoundaryHomologyIso_inv` proves its public inverse formula by reflexivity. The necessary contractibility of the closed ball is constructed from convexity and the actual center point. It is not an additional input. Finally, applying the morphism identity to the actual sphere generator and taking its integer coordinate gives the numerical theorem.

## Verification

Run from the project root:

```sh
python3 research/ball_boundary_degree/verify.py
```

Final author gate: PASS on official Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). The whole source was compiled to fresh private objects with empty diagnostics. All eleven public declarations were queried; only `Classical.choice`, `Quot.sound`, and `propext` occur. All 4,619 actual import-header source hashes and nine configuration/checker hashes were unchanged. Forbidden-token and unresolved-import scans were empty. Commands, environment, full axiom queries/logs, and before/after hashes are under `evidence/`; the machine-readable endpoint is `evidence/verification.json`.

The two imported reference modules, `LocalDegree.ClosedBall` and `LocalDegree.SphereDegree`, were already available in the official checked dependency environment. No missing object, reference compatibility error, source patch, canonical change, or configuration change was needed. This gate rebuilds this new source, not the entire reference library. The separate earlier reference build probe is under `../relative_normal_index_probe/`.

This resolves the general ball-to-boundary-sphere degree bridge. It does not identify that sphere degree with native circle winding, remove arbitrary-circle basepoint conditions, identify a preferred peripheral longitude, or finish the 4D recognition theorem. Those are separate developments.
