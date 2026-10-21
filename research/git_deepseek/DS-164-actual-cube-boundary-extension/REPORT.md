# DS164 actual cube-boundary extension: author compiled

Mathematical author DeepSeek flash/max, under the DS164 contract. The first
real action wrote the full three-dimensional module from the frozen 2D
`UnitSquareBoundaryExtension` template; the first compile (main001) failed with
two genuine errors in the affine inverse coordinate extraction. The bounded
repair replaced the bulk rewrite by explicit component extraction from the sup
norm, and main002 compiled with exit 0 and an empty log. One final Audit
(Audit001) compiled with exit 0 and scanned all 36 owned declarations of
`ActualCubeBoundaryExtension`.

Module `Poincare4D.ActualCubeBoundaryExtension` imports the built
`ActualQuarterRectangleBoundary` and `UnitSquareBoundaryExtension`. The source
cube is exactly `Poincare4D.ActualQuarterLiftRectangle.Cube = ((J × J) × J)`
with `J = Icc 0 1`; no alternative or reordered clock is introduced. The
ambient space is `V = ((ℝ × ℝ) × ℝ)` with the existing product sup norm.

Proved and supplied:

- `boundary : Set Cube`, the six literal faces.
- `affine q = ((2 q.1.1.val - 1, 2 q.1.2.val - 1), 2 q.2.val - 1)`.
- `cubeBall : Cube ≃ₜ closedBall (0 : V) 1` with the actual componentwise
  inverse `(x+1)/2`, plus `affine_mem_ball` and `affine_norm_eq`.
- `affine_norm_eq_one_iff : ‖affine q‖ = 1 ↔ q ∈ boundary`, using the sup norm,
  recursive `max_lt` for the interior and endpoint `max_eq_left/right`.
- `boundarySphere : boundary ≃ₜ sphere (0 : V) 1` with forward map exactly
  `affine q.val` and the definitional theorem `boundarySphere_val`.
- `extend (f : boundary ≃ₜ boundary) : Cube ≃ₜ Cube`, using only the existing
  `DifferentialGeometry.Topology.closedBallHomeomorphExtension`, and
  `extend_boundary : extend f q.val = (f q).val`.

No homeomorphism of the entire original target cell, no frontier certificate,
no `FullProductExists`, and no desired marked-boundary map is a hypothesis.
The only supplied genuine boundary input is the explicit `f` in `extend`.
Audit rejects owned axioms/unsafe/partial/`implementedBy`; all 36 owned
constants depend only on `propext`, `Classical.choice`, `Quot.sound`, and the
five requested axiom queries print that same standard triple. Failed receipt
main001 and log are preserved. No `sorry`/`admit`/new axiom was used.

Immediate consumer: Codex's actual seven-face 3D assembly, which independently
constructs its difficult `f`. This report makes no full Phi/psi/Casson/DET or
Poincare completion claim. Root owns Git/Engine/UI; this worktree is clean of
objects/caches in the ready list.
