# Independent review

1. Check the field correspondence of `Row4Design.SubTower` and `TopologicalSubTower`. The revision aliases the latter, so the supplied actual `P` and `J` carry over directly.
2. Check the direction of `CompressedUpper.upper_subset`. Its bounding sets are images of the original child maps composed with the actual closed-strip self-embeddings of their branches. The chart is required to lie at depth zero and over the selected original port.
3. Check `actualChildCollar_map` against `B7BBranch.adjustChild`. It identifies the exact certified seam, strip height and half scale used by `actualPlacement`. `actualUpper_image` uses the placement's exact upper image. `actualUpper_disjoint_boundary` verifies that the whole upper image misses the old rim.
4. Compare `R4XAssembly.lean` directly with the three frozen proofs. `R4XAudit` type-checks all three against the original conclusions.
5. `actualPlacementSmooth h41 G pin` names the exact outstanding clause. `actualPlacement` provides an `InternalTower`, a source pin and agreement. `Graft.whole.smooth` requires that very map to be smooth for `G.smoothStage` and `(B7GraftSource.theorem42Tower h41 G pin).smoothStage`. This requires `ContMDiff` at order `∞` and injectivity of `mfderiv` everywhere. The embedding itself is supplied.
6. Confirm the source hash and official receipts, then review `LEAVES_AFTER.md` for the residual obligations. The repaired universal smooth `graftTarget` still quantifies over arbitrary pinned towers, child families, heights in the tower, and agreement indices.
