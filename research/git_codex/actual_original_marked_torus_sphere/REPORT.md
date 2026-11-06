# Smooth sphere parametrization of the original marked torus

Author /root/native_pairs_gate. Task CX-ORIGINAL-MARKED-TORUS-SPHERE-PARAMETRIZATION-20261107. Frozen Target and fully expanded Literal at codex-desk b0b0b858634f07fc952780ae3ac46a9559018adc and integration bf807b15f600749a5c6789341a84e3b752af7bf1.

## Result

`Poincare4D.ActualOriginalMarkedTorusSphere.originalMarkedTorusSphereTarget_holds` constructs a smooth map `qT : CellBoundary 3 → ieSet T v` for every original `T, hT, w`. Its range is exactly `(ieMarkedChart T v hT j).toPartialEquiv '' unitTorus` at the original parent `v` and port `j` of `w`. It uses the original charted and smooth structures.

The compact angle square pulls back through the original `planeCoordinates`. The existing `compactDiskSphereCoverTarget_holds` covers it by one globally smooth sphere map. Apply the original `boundaryCircle` to both real coordinates. Their norms are one at every sphere point. Conversely, two angle parameters of any unit-torus point determine one point in the compact square, so the same sphere preimage produces both coordinates. The original `unitTorus_subset_source` allows composition with the marked chart on the whole sphere. The literal consumer applies the proved target using the expanded original torus and source and target models.

## Verification

Target001, Literal001, Core001, Main001 and Audit001 passed official Lean 4.35 with zero warnings, failures or guard hits. The gate checked five owned declarations, one generated declaration, eight actual provider declarations, the exact frozen target and full literal, and a dependency closure of 83,157 names. The axiom set is `propext`, `Classical.choice`, and `Quot.sound`. The binder matches the unchanged raw to both Git pins, all accepted module sources and snapshots to their compiled objects, and the original six named supplier modules to their pinned sources and earlier receipts.

`VERIFICATION.json` SHA-256 `b3881577e7e17e3d7897e0dae6d25a4232ac1b09f507f80ba46bda4d9cf20b5b`. This is author compilation and source binding.

## Downstream boundary

The actual finite fixed-sheet general-position theorem can now use this smooth map as a fixed sheet. Finite torus hit sources still require a simultaneous original-relative perturbation and its mixed-coincidence finiteness proof. This result gives exact surjectivity onto the torus without a rank assertion about the sphere map. It supplies neither fixed collar and foot avoidance nor terminal cap-finger execution.
