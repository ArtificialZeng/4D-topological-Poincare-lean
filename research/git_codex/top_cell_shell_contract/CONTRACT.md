# Exact independent top-cell shell task

Status: **SPEC_ELABORATED_NOT_PROVED**. `Contract.lean` only defines the proposition `LashofTopCellShellContract.TopCellShellContract E`. It contains no theorem asserting that proposition, no axiom, no `sorry`, and no assumed output chart/homeomorphism. Official Lean 4.35.0 elaborated the complete file with zero diagnostics (`build/elaboration02.*`); `build/api-check.*` confirms the actual existing chart APIs. The first attempt's missing classical `DecidableEq` elaboration is retained; classical decidability is now internal to the definition, not an extra task input. No reference was rebuilt or modified, no old proof was re-audited, and no worker was contacted.

## Exact inputs and outputs

Let `E` be a finite-dimensional real normed space, with `h4 : Module.finrank ℝ E = 4`. Inputs are:

- an actual `R : Geometry.SimplicialComplex ℝ E`, `[Finite R.faces]`, and `IsCombinatorialManifoldWithBoundary 4 R`;
- `s : Finset E`, `s ∈ R.faces`, `s ∉ (boundaryComplex 4 R).faces`, and `s.card = 5`;
- `V : Opens E` containing the **whole actual** `EdwardsKirbyDerivedHandlePair.lowerTrace R s`;
- an arbitrary prescribed `ρ : ℝ`, `0 < ρ < 1/2`.

Write `C := (derivedNeighborhoodCell R s).space`. Produce, rather than receive,
`c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) E` and `H : E ≃ₜ E` such that:

1. `c.source = univ`, `c '' closedBall 0 1 = C`, and `c '' sphere 0 1 = lowerTrace R s`;
2. for the **same** chart, its doubled small-hole carrier `c '' closedBall 0 (2*ρ)` lies in `interior C`;
3. `H '' C = C` and `H '' (C \ c '' closedBall 0 ρ) ⊆ V`;
4. `H x = x` for every `x ∉ interior C`;
5. there is one actual open `O : Opens E`, `lowerTrace R s ⊆ O`, on all of which `H` is pointwise the identity.

Thus the hole is the single output set `B := c '' closedBall 0 ρ`, with its same-chart doubled carrier strictly interior. The contract neither reselects an independently supplied original hole nor asserts that a prior chart is preserved: no prior chart/hole is an input. `H` preserves the original derived **cell**. It is not required to fix or preserve the small hole itself; that would conflict with the intended outward shell move in thin trace neighborhoods. This task is local to one genuine top cell; finite assembly is a separate application.

## Actual source identities and the global-source chart question

All paths below are under `/Users/zeng/Lean4D-worktrees/codex/` unless an absolute reference path is given. The canonical module prefix is `Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.`

- `stable435/formal/.../EdwardsKirby/DerivedHandlePair.lean:16` defines `EdwardsKirbyDerivedHandlePair.lowerTrace R s` as the original cell intersected with the union of cells of proper nonempty original subfaces. The task does not substitute an abstract boundary certificate.
- `.../AllIndexDerivedPair.lean:86`, `EdwardsKirbyExpandedDerivedChart.exists_four_round_pair`, already gives the closed pair `(RoundDisk 4 × RoundDisk 0) ≃ₜ C` and exact sphere/trace matching. **That closed-pair theorem alone is insufficient for an ambient extension.**
- `.../ActualOpenChart.lean:18`, `EdwardsKirbyExpandedDerivedChart.exists_all_index_open_chart`, genuinely produces a globally sourced partial chart for `k=4`: source `univ`, target the actual open star, full core and trace iff formulas, and exact core image. Its coordinate space is `CoordinateProduct 4 = (Fin 4 → ℝ) × (Fin 0 → ℝ)`, with supremum norm; it is not yet the Euclidean-radius chart written in this contract.
- `research/git_codex/lashof_norm_chart_bridge/DerivedChartNormBridge.lean:38`, `LashofNormChartBridge.exists_round_protected_expanded_chart`, is the existing exact round-norm bridge. With `k=4`, `U=univ`, `D=∅` and this original `V`, it supplies source `univ` on `RoundFactors 4` and exact original core/trace images. Remove the zero-dimensional second factor using the inverse of `Homeomorph.prodUnique` to obtain the requested `E4` chart. Its source's actual free half-scaling is already handled inside that producer; do not redo or omit it.

Accordingly **there is no identified global-source-chart obstruction**: a real globally sourced open-star chart already exists; its target need not be all of `E`. The remaining work is its precise Euclidean single-factor specialization and the supported shell homeomorphism, not an ambient Schoenflies assumption. The contract adds no global chart as an input.

## Closest existing theorem and genuine delta

`research/git_codex/original_hole_family_compression/LocalOriginalBallCompression.lean:34`, `OriginalHoleFamilyCompression.exists_local_original_ball_compression`, compresses a whole original chart ball into an arbitrary neighborhood of its **center**. It does not solve this task: `V` need only contain the trace and can exclude the center. Renaming or directly applying that theorem is not a new shell result.

Reusable primitive, original reference source:

`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/ClosedBall/RadialCompression.lean:93`

`DifferentialGeometry.Topology.exists_radial_compression_supported {δ ε R S : ℝ}` takes `0<δ<ε<R<S` and produces a real homeomorphism `e` which fixes `‖x‖≤δ`, maps `closedBall 0 R` into `ball 0 ε`, and fixes `S≤‖x‖`.

The finite-dimensional compact-support extension is already available as `DifferentialGeometry.Topology.exists_homeomorph_extension_of_isOpenEmbedding` in `DifferentialGeometry/Topology/Homeomorph/CompactSupportExtension.lean`; the local original-ball proof above demonstrates its actual use. Reuse these original tools instead of developing another radial-homeomorphism API.

A concrete proof route for the future owner (not proved by this contract):

1. From the full unit-sphere trace image and openness of `c ⁻¹' V`, compactness gives an inner threshold `a<1` such that `a≤‖x‖≤1` lands in `V`. Enlarge `a` if necessary to ensure `ρ<a`; choose `a<b<1`.
2. Use radial compression with `δ=ρ/2`, `ε=ρ`, `R=a`, `S=b`, and take its **inverse** for the desired outward shell move. For `‖x‖>ρ`, the inverse cannot have norm at most `a`, since the forward map sends the closed `a`-ball into the open `ρ`-ball. Do not assume a ball-image equality not supplied by the radial theorem.
3. Extend this inverse through the actual globally sourced `c`, with compact support inside `c '' closedBall 0 b`. The latter lies inside the same cell's interior. The complement of that compact image gives an actual open trace neighborhood on which the extension fixes every point.
4. Prove the literal original-set shell inclusion and `H '' C = C`; derive the doubled-hole containment from `2*ρ<1` and the open chart, without replacing `C` by an abstract ball.

A meaningful proof calibration, if later assigned, is a maximal face in a genuine finite affine 4-simplex complex with a proper thin open neighborhood of its full trace and `ρ=1/8`. A shell point outside that neighborhood must move; `V=univ`, an identity-only example, or empty data is not a substitute for the general theorem.

## Downstream consumer and remaining boundary

This is the independent top-cell item of `comparison_lifting/FiniteHandleConsumer.md §5`, corresponding to Lashof printed p.305, steps 3–4: after the low-index handles, small discs about the centers of top-dimensional handles are omitted. It is not another low-index regular-family extension, finite ordering theorem, or whole-original-hole push-off.

If an old regular family is defined on `V`, precomposing it by this actual `H` gives regular data on the open preimage `H ⁻¹' V`, which contains `C \ B`, and leaves that family unchanged on the produced trace neighborhood. However, retaining the chosen original **formal** datum and the same comparison requires the still-separate formal/source-isotopy compatibility consumer. This contract provides no isotopy or formal-comparison homotopy and does not claim a full Lashof comparison, Theorem B, S2, or Poincare conclusion.

Proposed implementation allocation: a later separately approved DeepSeek task may prove `TopCellShellContract E` (or an equivalent theorem with these exact original inputs and outputs). This document is not a dispatch or an author acceptance receipt.
