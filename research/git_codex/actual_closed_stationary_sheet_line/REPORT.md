# Closed original stationary sheet tangent line

Task: CX-ACTUAL-CLOSED-STATIONARY-SHEET-LINE, integration contract `7589cda9c`.
Author: Codex (`relative_three_stage_next`). Worktree: `codex-desk`; isolated scope `actual_closed_stationary_sheet_line`.

## Proved mathematical content

`Poincare4D.ActualClosedStationarySheetLine.closedStationarySheetLineTarget_holds` discharges the frozen original target. For the SAME original `A`, matched edges `E`, whole collar `W`, and existing `RichBoundaryGeometry W`, the actual disk tangent plane intersects the actual first-sphere tangent plane in the original left-arc tangent line for EVERY `t ∈ [0,1]`, including both corners. No endpoint-intersection or successful rank-three assumption is supplied.

`zero_horizontal_arc_germ` and `one_horizontal_arc_germ` establish two-sided source germs against the SAME original `A.arcs.leftExtension`. They use `W.zero` / `W.one` and the original nonlinear corner patches. In particular, the corner at 1 uses its reversed parameter, and the result restores the original time parameter.

`zero_vertical_normal_derivative` / `one_vertical_normal_derivative` calculate the original ambient-normal derivative along `(0,q)` / `(1,q)`. Both inverse source charts literally read these paths as `(-q,q)`. Nonzero derivatives come from existing `original_zero_normal_data` / `original_one_normal_data`, derived from the original intersecting sphere arcs. No endpoint is inferred by taking a limit of the open-interval intersection property.

`horizontal_line_of_normal_velocity` combines the manifold chain rule, `ambientNormal_ker_eq_slice_range`, and the two actual derivative columns. Its pure linear-algebra input reads the tangent coordinate as zero normal velocity and the inward coordinate as nonzero normal velocity.

## Exact consumer

`protected_closed_stationary_sheet_line W B hRich t ht` transfers the result to

```lean
(mfderiv IPlane (𝓡∂ 4) B.beta (planeCoordinates.symm (diam t))).range ⊓
  originalSheetTangent O T a (gammaL t) =
ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1)
```

for the SAME original `ProtectedGenericDisk B`. It consumes existing `same_beta_native_range` and `map_tangent_cast`, hence the actual proved open equality of `B.beta` and `W.collar.map`; it does not introduce a tangent-space agreement hypothesis. This is the input for root's native-to-Euclidean closed `boundaryColumns` independence proof.

`actual_closed_stationary_sheet_line` is the complete expanded original raw declaration. The gate checks its type is definitionally equal to the frozen target and to the main theorem's type.

## Reused mathematical suppliers

- C1 `same_rich_collar_generic_disk/source/SameRichTarget.lean`: original data and interior `RichBoundaryGeometry`.
- C1 `same_rich_collar_generic_disk/source/SameRichGeometry.lean`: actual protected-disk differential/range transfer.
- C3 `whole_whitney_collar/source/CornerTubeOverlap.lean`: exact original corner normal-coordinate formulas.
- CD `actual_original_collar_sheet_isolation/source/OriginalEdgeIsolation.lean`: actual endpoint normal derivatives and nonvanishing.
- CD `actual_open_edge_whitney_class/source/ActualJoinSheetLine.lean`, `EdgeTangentAlgebra.lean`: existing normal-kernel geometry and the opposite-coordinate pattern for the same elementary chain-rule calculation.

The new proof is an explicit local coordinate/chain-rule calculation; no new external mathematical theorem is postulated. The existing original geometry and its literature provenance are retained.

## Validation and limits

Official Lean 4.35.0. Exact receipts, source snapshots, all failed attempts, and final validation are retained in `build/` and `VERIFICATION.json`. The original target is frozen before the proof. All owned declarations, including generated/private declarations, are scanned transitively; only `propext`, `Classical.choice`, `Quot.sound` are allowed, with explicit rejection of custom axioms, unsafe/partial declarations and implementedBy replacements. No supplier rebuild was performed.

This is author compilation, not a new independent semantic review. It proves the closed disk/sheet tangent intersection and the same-disk consumer. It does not yet produce the adapted 4D stationary chart, a prescribed Whitney frame extension, an embedded Whitney disk, DET, infinite Casson standardness or the final Poincaré theorem. Those remain separate consumers/producers.
