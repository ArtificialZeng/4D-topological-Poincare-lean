# Boundary extension between parameterized closed cells

`formal435/Poincare4D/CellBoundaryExtension.lean` constructs, from actual
parameterizations `eC : closedBall(0,1) ≃ₜ C` and
`eD : closedBall(0,1) ≃ₜ D`, an entire-cell homeomorphism extending any supplied
homeomorphism between their coordinate boundary subspaces.

The coordinate boundary is the actual subspace
`{x | norm (e.symm x) = 1}`. `boundaryCoordinates` constructs its homeomorphism
with the standard unit sphere. The source and target normed real vector spaces
may differ, provided the stated boundary homeomorphism is supplied.

The implementation reuses the reference library's actual radial Alexander cone
extension `DifferentialGeometry.Topology.closedBallHomeomorphExtension` in
`Topology/Homeomorph/SphereExtension.lean`, then conjugates it by the cell
parameterizations. That reference module and its radial-extension dependency
were compiled from existing unmodified source.

## Delivered formulas

- `extendBoundaryHomeomorph` is an actual `C ≃ₜ D`.
- `extendBoundaryHomeomorph_apply_boundary` proves agreement with the prescribed
  boundary homeomorphism at every source boundary point.
- `extendBoundaryHomeomorph_symm_apply_boundary` proves the inverse agreement at
  every target boundary point.
- `exists_localReplacement_cell_homeomorph` constructs the j used in
  `LocalReplacement.lean` together with the exact boundary identity
  `r (j.symm y).val = i (s y.val)` outside the target cell interior. Its explicit
  inputs are the two actual cell parameterizations, the boundary map, the
  target-edge-to-coordinate-boundary identification, and the base identity for
  the prescribed boundary map.

## Remaining geometric input

This does not prove that an arbitrary cell-like or tame inverse-image set is a
closed cell, does not construct parameterizations for such sets, and does not
construct the required base-compatible boundary map. Those are still substantive
geometric inputs. No tame-cell recognition result is assumed as a new axiom.
The original four-dimensional Poincaré theorem remains unproved by this module.

## Verification

Lean 4.35.0-rc3: `lake build Poincare4D.CellBoundaryExtension` exits 0 with no
warnings. Eight definitions/theorems were audited; their transitive axioms are
limited to `propext`, `Classical.choice`, and `Quot.sound`. Source has no `sorry`
or new axiom declaration. See `AxiomAudit.lean`, `axioms.log`, `build.log`, and
`verification.json`. No previously completed source or aggregate file was edited.
