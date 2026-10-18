# Relative actual clean-disk move

`ActualArcRelativeDiskMove.lean` adds the source-relative consumer without changing any frozen proof source.

`ActualArcDiskClearing.exists_actual_clean_disk_move_within` has the same actual inputs as the frozen `exists_actual_clean_disk_move`, together with an actual source-open set `U` and `a₀.symm 0 ∈ U`. It first constructs the genuine partial diffeomorphism

- source `a₀.source ∩ U`;
- target `a₀.target ∩ a₀.symm ⁻¹' U`;
- unchanged forward and inverse coordinate maps.

The zero coordinate remains in its target. The original starting-sheet formula and center fiber statement remain literally valid, and the original exit chart is passed to the existing move theorem unchanged.

The output is the same `WholeDiskMoveResult f δ a b E`, with the additional proved containment `a.source ⊆ U`. It retains `a.source ⊆ a₀.source`, the original source-coordinate formula `a = reparamSource a₀ L`, the unchanged exit-coordinate formula and the entire auxiliary zero-normal formula. No relative-support or desired output conclusion is an input assumption.

The compact support in `WholeDiskMoveResult` is contained in the smaller source patch, hence in `a.source` and therefore in `U`. Thus source points outside `U` are fixed at every time by the same returned family `G`.

Two actual protected-boundary facts are also proved:

1. For continuous `δ : ℂ → ℂ²`, the entire unit-circle image is compact and closed. Its complement pulls back under a continuous original map `f` to a genuine source-open set.
2. If an actual auxiliary point lies strictly inside the disk, and its entire closed-disk fiber is a singleton, then its image is absent from that entire unit-circle image. An original source point mapping to it therefore belongs to this source-open set.

These discharge the open-set and center conditions for `U = f ⁻¹' (δ '' sphere 0 1)ᶜ`; they do not assume a desired support or boundary-preservation field.

## Bounded verification

`evidence-actual-relative-disk-move/verification.json` records a fresh whole-source object, zero diagnostics, three selected terminal axiom queries restricted to `propext`, `Classical.choice`, and `Quot.sound`, and unchanged tracked frozen dependencies. `source-freeze-actual-relative-disk-move.json` records the exact new source hash.

This is a bounded research check, not an all-public or recursive-header audit. The result remains within the geometric hypotheses of the frozen actual move; arbitrary-manifold realization and the root's finite-clearing/normal-preservation consumers are separate proofs.
