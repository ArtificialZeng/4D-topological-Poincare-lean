# PROOF_DAG — `SmoothStage T m`

Status: PROVED (official, this scope) / OPEN. "Who": W = a weaker prover can do it from the statement given here;
E = needs an experienced prover; D = the design itself is still open. Line counts are my estimates.

```
smoothStageTarget  (∀ T m, Nonempty (SmoothStage T m))                       OPEN
└─ smoothStage_of_targets                                                    PROVED (conditional)
   ├─ smoothStage_of_seams : smoothStageOfSeamsTarget                        PROVED
   │   ├─ StageInterior   (block interiors open, disjoint, off the boundary) PROVED
   │   ├─ ChartFamily     (Compat, locality, manifold of a chart family)     PROVED
   │   └─ CanonCharts     (canonChart, canon_compat, diffeoOf)               PROVED
   ├─ S  singleSeamRoundingTarget                                            OPEN
   └─ A  stageBaseTarget                                                     OPEN
```

## Proved nodes (this scope)

| Node | Module | Lines | Suppliers used |
|---|---|---:|---|
| `nodeBlock_eq_of_interior`, `isOpenEmbedding_interiorMap`, `disjoint_interiorImage`, `interiorImage_not_blockBoundary` | `StageInterior` | 205 | `evaluation_eq_iff_generated`, `explicitAttachMap_mem_boundary`, `outsideInclusion_mem_iff`, `isClosedEmbedding_nodeBlock` |
| `compat_of_local`, `isManifoldOf`, `boundaryOf`, `AmbientPatch.half_compat` | `ChartFamily` | 232 | Mathlib `StructureGroupoid.locality`; `modelChart_val`, `contDiffOn_logMap` |
| `AmbientPatch.diffeoOf`, `canonChart`, `canon_compat`, `canon_reads` | `CanonCharts` | 184 | `ThreeStageSmoothAtlas.blockFamily` |
| `smoothStageOf`, `smoothStage_of_seams`, `smoothStage_of_targets`, `smoothStage_zero_of_base` | `SmoothStageReduction` | 148 | the three modules above |

## S — `singleSeamRoundingTarget` (model calculus; no block geometry)

Inputs: `B : StageBase T m`, `s`, `C : SeamCollar B s`. Formulas: PLAN section 4.

| Leaf | Statement | Lines | Who | Existing lemmas |
|---|---|---:|---|---|
| S1 | `u ↦ u^{2/3}` is a homeomorphism from `{u = 0 ∨ |arg u| ≤ 3π/4}` onto `{0 ≤ Re w}` with inverse `w ↦ w^{3/2}`; both `ContDiffOn ℝ ∞` on the complement of `0` in `slitPlane` | 150–250 | W | `Complex.contDiffAt_log`, `Complex.cpow_def_of_ne_zero`, `Complex.arg_cpow`-type lemmas, `Complex.continuousAt_cpow_const` |
| S2 | crossing charts: `AmbientPatch` of `Γ` on `{‖ζ‖ < δ} ∩ phaseWindow τ₀`; pairwise `Compat` by integer translation | 100–150 | W | `C.emb`, `C.inj`, `AmbientPatch.half_compat` |
| S3 | rim charts as `OpenPartialHomeomorph`: source, target, continuity of the inverse | 250–350 | E | `C.emb`, S1, `Complex.arg` continuity on `slitPlane` |
| S4 | rim–rim and rim–crossing `Compat` | 150–250 | E | S1, S3 |
| S5 | `Compat` of rim and crossing charts with `C.parentChart`, `C.childChart`, and with the child canonical chart through `C.child_interior` (local inverse of `childCoord`) | 300–400 | E | `C.parentChart_apply`, `C.childChart_apply`, `canonChart_apply` |
| S6 | `RoundedSeam` fields: `cover` (from `C.seam`), `off_others`, `reads` (from `C.boundary`), `base` (`compat_of_local`, `B.off_seams`, `C.off_seams`) | 150–200 | W | `compat_of_local` |

Total 1100–1600 lines. Risk: S5 bookkeeping. No estimate here has been tested by a probe.

## A — `stageBaseTarget` (all block geometry)

| Leaf | Statement | Lines | Who | Existing lemmas |
|---|---|---:|---|---|
| A0 | carrier topology: distinct closed seams are disjoint; a block minus its closed seams is open in the Stage and embeds openly; `seamLocus` is closed | 200–300 | W | method of `StageInterior`; `disjoint_explicitAttachMaps`, `ExplicitFiniteTubeProtection.disjoint_tube_outerCollar`, `adjacent_block_equal_iff` |
| A1 | one block, boundary charts off the tubes: outside normal sheet; plumbing sheets and concave corner torus in the coordinates `(D, σ, α₁, α₂)` of `collarRadius1/2`; root outer face and convex rim; all compatible with `blockFamily` | 900–1500 | E | `collarRadialInv`, `FiniteOrientationTransitions.chartMap_overlap_transition`, coverage as in `FiniteBoundaryRegularCover.every_original_boundary_point` |
| A2 | extended parent collar `Γ⁻` on `{Im x ≤ 0, ‖ζ‖ < δ + ε}`: open embedding, boundary exactly at depth zero, trace `explicitAttachMap` on `‖ζ‖ ≤ δ`, smooth with smooth inverse at negative depth | 1200–2500 | D | for `‖ζ‖ < δ`, depth `1↔2`: `outsideArcSeamChart_holds`, `localArcHalfCollar_holds`, `localArcCollarInj_holds`, `seamJunction_holds`; margins `gammaJacobian_holds` |
| A3 | `Γ⁻` is smooth with boundary against the A1 charts on `δ < ‖ζ‖ < δ + ε` (needs the `D̃` regularisation of PLAN 2.2) | 300–500 | D | — |
| A4 | child collar `Γ⁺ = childCoord`: open embedding near the outer face, normal sheet included; `childChart` compatible with the A1 sheet chart of the child | 200–300 | W | `FiniteChildOuterCollar.collar`, child half of `outsideArcSeamChart_holds`, `correctedMark` formula |
| A5 | transport to `Stage T m` at every `(d, d+1)`: glue `Γ⁻` and `Γ⁺` along `adjacent_block_equal_iff`; fields `periodic`, `inj`, `emb`, `off_seams`, `off_others`, `boundary`; assemble `StageBase` and `SeamCollar` | 400–600 | E | A0, `StageInterior` |

Total 3200–5700 lines. A2 and A3 are not yet a proof plan: the formula with `D̃` is ARGUED only, and I did not
check that the three-stage formulas extend past `‖ζ‖ = δ`.

## Not in this DAG

- A compiled converse (`SmoothStage T m` gives a `StageBase` and rounded seams). Expected true through Mathlib's
  `isBoundaryPoint_iff_of_mem_atlas`; not attempted. Without it, "the reduction loses nothing" is ARGUED.
- Existence of a `SeamCollar` from an arbitrary `SmoothStage` (a collar theorem); not needed.
