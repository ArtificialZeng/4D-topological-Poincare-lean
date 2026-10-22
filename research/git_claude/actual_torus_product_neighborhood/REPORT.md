# CL-ACTUAL-TORUS-PRODUCT-NEIGHBORHOOD: collar, product and open chart of the actual child torus (author report)

Author: Claude proof engineer (LEAD-011 Casson lane), on branch `agent/claude`, in the exclusive scope
`research/git_claude/actual_torus_product_neighborhood/`.
- Contract: integration `4be76998a` (`coord/lead/tasks/CL-ACTUAL-TORUS-PRODUCT-NEIGHBORHOOD/TASK.md`).
- Placement correction accepted at `eeeb4f6f0` (`PLACEMENT-CHECK.md`).

## Status

All six frozen targets are proved (Final), each at its exact frozen type. The gate
`AuditTorusNeighborhood-001` passes:
- 110 owned declarations over 4 modules, all std3, none unsafe, partial or implementedBy;
- two exact raw consumers pass.

The freeze files of this scope, `actual_distinguished_torus_pi1` and `actual_three_stage_meridian`
verify. Nothing has been independently reviewed. Nothing was pushed. The final original theorem
remains INCOMPLETE.

| Target | Proof | Content |
|---|---|---|
| `requestedFormulaDefect` | `requestedFormulaDefect_holds` | The exact defect of the requested full-ball formula |
| `collarTarget` | `collar_holds` | Closed collar; its zero edge is literally `childTor` |
| `innerProductTarget` (CP1) | `innerProduct_holds` | Closed product of the interior torus, and the inward isotopy from `childTor` |
| `innerChartTarget` (CP2) | `innerChart_holds` | Genuinely OPEN product chart in the actual quotient |
| `innerPi1ZeroTarget` | `innerPi1Zero_holds` | π₁-zero transferred through the actual isotopy |
| `torusSurgeryInputTarget` | `torusSurgeryInput_holds` | Exposed Lemma 4.2 input |

## The placement obstruction, and the correction

`childTor` has local realization `(normalRadius·u₁, faceRadius·u₂)`, with
`faceRadius = normalRadius + gap/2 > normalRadius`. Its first radius is exactly `normalRadius`, the edge of
the plumbing arm `{‖z‖ ≤ normalRadius, ‖w‖ ≤ portRadius}`. So `childTor` lies in the physical boundary of
the child kinky handle.

Proved in `requestedFormulaDefect_holds`:
1. `childTor` lies in `FiniteKinkBoundary.boundarySet`.
2. For `s₁ > 0` and `|s₂| < faceRadius − normalRadius`, the requested product point
   `(normalRadius + s₁, faceRadius + s₂)` lies outside `closedCrossSet`. There is no plumbing point
   there.

In the actual model, `CompactHandle n = closedBall(0,R) × closedBall(0,normalRadius) ⊂ ℂ²`. Away from the
depth-2 attaching tube, `childTor` lies in the manifold boundary of the complement. So no `T² × D²` product
with `childTor` as zero section can be an embedding with open image. This last step is invariance of
domain; it is stated, not formalized, and not used.

Following `PLACEMENT-CHECK.md`, no two-sided normal disk is forced at the old boundary torus. Instead:
- **Inward isotopy (`collarHomotopy`).** It starts at the exact `childTor`. Only the first radius moves,
  inward by `δ/2` with `δ = collarWidth = 1/32`; the angles never change. Every slice is a closed
  embedding (`collarHomotopy_slice_isClosedEmbedding`), and every point lies in `T₃ − C₁₋₂`.
- **Endpoint.** The interior Hopf torus `innerTorPoint`, at radii `(normalRadius − δ/2, faceRadius)`, in
  the same local patch, with the same angular marking.
- **Closed collar (`collar_holds`).** Over `(Circle × Circle) × halfSquare`, where
  `halfSquare = {s ∈ closedBall 0 δ | s₁ ≤ 0}`, with zero edge exactly `childTor`. It records what moved.

## CP1: closed product (`TorusCollar.lean`)

- The collar map is continuous and injective from a compact space into `BlockUnion T`, so it is a closed
  embedding.
  - `BlockUnion T` is T2 through the existing `InfiniteCorrected.homeomorph` onto a subspace of the
    compact handle.
  - Injectivity uses the proved `isEmbedding_blockIn`, the closed embedding `localInclusion`, the
    homeomorphism `closedPlumbingHomeomorph`, and positive radii in the realization.
- Membership in `T₃ − C₁₋₂` uses the actual quotient spine, not just the local axes: `child_mem`, from
  `child_point_not_mem_lowSpine`, together with `local_not_core`.
- `innerProduct_holds` gives a closed embedding of `(Circle × Circle) × closedBall 0 (δ/4)` with zero
  section `innerTorPoint`, together with the isotopy from `childTor`. The norm on `ℝ × ℝ` is Mathlib's
  sup norm, so balls are squares (topological 2-disks).

## CP2: the open chart (`InnerChart.lean`)

CP1 does not give openness; it is proved separately.
1. **Realization (`annulusHomeomorph`).** `(Circle × Circle) × ball 0 (δ/2)` is homeomorphic to an OPEN
   product of two annuli, by `(u, t) ↦ ((r₀ + t₁)u₁, (faceRadius + t₂)u₂)` with
   `r₀ = normalRadius − δ/2`. The inverse is the explicit polar readout `annulusInv`. The annuli lie in
   the open cross set, with `‖z‖ < normalRadius`.
2. **Local chart.** The existing `FiniteNormalGerms.isOpenEmbedding_localChart`, proved from the
   adjunction quotient away from the ports.
3. **Quotient openness (`isOpen_blockIn_image`, new).** The `blockIn` image of an open set of child-block
   points off the physical boundary is open in `BlockUnion T`. Through `InfiniteCorrected.homeomorph`
   and `homeomorph_block`, the complement of its image in the root handle is the closed set made of:
   - the root block;
   - the other depth-1 regions;
   - the `nodeBlock` image of the complement;
   - the depth-2 regions under `v`.

   Disjointness comes from three facts:
   - `root_child_coincidence`: corrected marks are boundary points (`correctedMark_mem_boundary`);
   - `disjoint_regions`;
   - `node_overlap`: explicit tubes are boundary points.

   The cover comes from `region_layer_cover`, and the root region is the whole handle
   (`region_root_univ`).
4. The result is an open embedding into `BlockUnion T`.
   - Its range lies in `T₃ − C₁₋₂` and is open there.
   - It comes with the homeomorphism onto the image (`IsEmbedding.toHomeomorph`) and the explicit inverse
     readout `innerReadout`.
   - Its zero section is `innerTorPoint`.

## π₁ and the exposed surgery input (`SurgeryInput.lean`)

`innerPi1Zero_holds` runs the actual isotopy backwards, from the interior torus to `childTor`, and then
uses the already proved `torusPi1Zero_holds` (`443f6f2ca`).

`torusSurgeryInput_holds` bundles four things:
- CP1, with the isotopy;
- CP2;
- π₁-zero of the interior torus;
- π₁-zero of `childTor`.

That is the exact Freedman Lemma 4.2 input available now.

**Not constructed or claimed.**
- Torus surgery and the algebraic dual.
- An oriented smooth Kirby marking or normal framing.
- A tubular neighborhood of the old boundary zero section.
- Weak Lemma 3.1, the Casson reembedding, CH, DET, Poincaré.

## Commits and receipts

| Commit | Content |
|---|---|
| `3c0204cb1` | Scope; targets frozen (`TorusNeighborhoodTarget`) |
| `f93c22de1` | Defect, collar, CP1 (`TorusCollar`); gate over 61 declarations |
| `5c5d87bc8` | CP2 (`InnerChart`), π₁ transfer and surgery input (`SurgeryInput`); gate over 110 declarations |
| this commit | This report |

| Receipt | Exit | Notes |
|---|---|---|
| `TorusNeighborhoodTarget-001` | 0 | Targets frozen. |
| `TorusCollar-001` | 0 | |
| `AuditTorusCollar-001` | 0 | 61 declarations; `INNER_PRODUCT_EXACT_RAW_CONSUMER_PASS`. |
| `InnerChart-001` | 0 | |
| `SurgeryInput-001` | 1 | A `change` in the isotopy endpoint proof failed; kept. |
| `SurgeryInput-002` | 0 | |
| `AuditTorusNeighborhood-001` | 0 | 110 declarations, std3. Prints `DEFECT_COLLAR_CP1_CP2_PI1_SURGERY_INPUT_PROVED_EXACT_FROZEN_TYPES` and `INNER_PRODUCT_INNER_CHART_EXACT_RAW_CONSUMERS_PASS`. |

Development used a scratch probe with the same Lean binary and `LEAN_PATH`, which produced no receipts.
