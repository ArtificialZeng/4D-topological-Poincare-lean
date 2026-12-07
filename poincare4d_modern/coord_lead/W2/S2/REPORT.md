# W2-S2 — Step 2: CLOSED (adopted V2)

**Acceptance status: CLOSED, 2026-12-05T13:51Z; independently gated by the lead at 13:58Z (decision 12).** The exact adopted target is now proved with no residual hypotheses:
```lean
theorem Poincare4DModern.Accept.step2_closed :
    Poincare4DModern.Outer.BKKPR20Step2Obligation5D_v2
```
Single-target build `Poincare4DModern.Accept.S2` (build-v2-accept-5.log, 3744 jobs) succeeded. Exact output:
```text
'Poincare4DModern.Accept.step2_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```
This is the lead-authorized V2, not the stronger frozen original without prescribed shell paths. No hypotheses remain in acceptance. The mandatory Decision 8 full nonempty `BKKPR20Step2Data5D` model witness is also compiled, independently of the acceptance proof. A5's concrete Fin 4 single-slide witness is a second local non-vacuity check. No additional decision or hypothesis is required.

### Final discharged geometry and product (13:49–13:51 UTC)

- `BKKPR20_Step2_NeckPreparedHalves5D.lean`: `exists_step2_opaque_reparamUpperHalf_5d`, `exists_step2_opaque_shrinkUpperHalf_5d`. Actual constructors with exact tube ranges, bottom and collar marks, chart and belt locality (build-neck-prepared-halves-1).
- `BKKPR20_Step2_NeckBeltSeam5D.lean`, `SeamLocality5D`, `NeckLiftSupport5D`, `NeckLiftEndpoint5D`: exact collar-seam and belt chart evaluation, compact support and peeled lift endpoint (build-belt-seam-1, build-seam-locality-1, build-lift-support-1, build-neck-lift-endpoint-3).
- `BKKPR20_Step2_NeckSlideHalf5D.lean`, `NeckSlideOutside5D`, `NeckSlideOutsideFields5D`, `NeckSlideFinalAssembly5D`: actual slide constructor from the composed isotopy, all outside-collar locality on the same H', exact inverse reparameterization of b, original inactive tubes and full collar values, positive scales, output geometry and signed transverse intersection law (build-neck-slide-half-1, build-neck-slide-outside-1, build-neck-slide-outside-fields-1, build-neck-slide-final-2).
- `BKKPR20_Step2_NeckUpperV2_5D.lean`: **`exists_single_annular_handle_slide_upperHalf_v2_5d`** compiled (build-upper-v2-5, 3727 jobs), exact original A5 interface, using the corrected 7/4 cutoff. Old Part3/Part4 remain untouched and are absent from the transitive import closure. Independent audits confirmed both the corrected cutoff and actual locality (every stage uses real reparam/shrink/slide constructors); all new lemmas have standard three axioms.
- `BKKPR20_Step2_ConcreteProduct5D.lean`, compiled build-concrete-product-1 (3743 jobs):
```lean
theorem step2_singleAnnularHandleSlideUpperHalf5D :
    Step2SingleAnnularHandleSlideUpperHalf5D_A5
theorem step2_realizeControlledPreparedProduct5D :
    Step2RealizeControlledPreparedProduct5D
theorem step2_obligation_v2 : BKKPR20Step2Obligation5D_v2
```
Each depends on exactly [propext, Classical.choice, Quot.sound]. The prepared product theorem is the actual internal chosen-R realization of the controlled block product, not the historical overgeneralized arbitrary triple with no supplied path control. A5's actual finite list iteration and strided locally finite rounds apply to the now-proved slide. The final normalized `R_final` carries both exact half-scale sphere-tube equalities, unchanged marked bottom, slab control, regular framing, finiteness and sign transversality, and the prescribed geometric Kronecker permutation. G then F gives precisely U₃ ∘ (S23 ∘ V₂), not merely algebraic chain equivalence.

## Decision 8 non-vacuity — COMPILED, 13:57 UTC

The actual Euclidean capped-cylinder model on `Euc4 × I` with one compact local 2/3 birth produces nonempty and subsingleton sigma handle index families, not a model with `Empty` indices. All full handle and annular geometry fields of the exact frozen `BKKPR20Step2Data5D` are realized on this model. No shell-path assumption is needed for a rank-one example; its controlled homological pairing is one entry, a unit of ℤ. The genuine initial controlled transverse perturbation and final regularization keep the actual R, give all-v smoothness and exact tube scaling, and the middle orientation is chosen between the canonical one and its opposite so the entry is +1. All fields are witnessed at once, including `hkronecker` at the nonempty pair.

### Rank-one birth and orientation
`BKKPR20_Step2_RankOneBirthNonVacuity5D.lean`: full actual compact birth with the strengthened singleton output, using the compiled S1B source proof, `step2_subsingleton_slabSigma_of_unique_critical` and `w2_exists_rankOne_23_package_of_regular_source_step2`. No S1B source edit, and the earlier request to S1B for a singleton variant is retired.
```lean
theorem bkkpr20_step1B_rankOne_package_step2_nonvacuous :
    ∃ S : BoundedSpreadPure23Data5D isOpen_univ w2ModelCappedEndData
        (Homeomorph.Set.univ Euc4) w2ModelRadius,
      Nonempty (BoundedSpreadCobordismPackage5D S) ∧
      Nonempty (Σ n : ℕ, Fin (S.slabCount 2 n)) ∧
      Nonempty (Σ n : ℕ, Fin (S.slabCount 3 n)) ∧
      Subsingleton (Σ n : ℕ, Fin (S.slabCount 2 n)) ∧
      Subsingleton (Σ n : ℕ, Fin (S.slabCount 3 n))
```
Build-rankone-birth-1.log: 3735 jobs, all three declarations standard axioms.
`BKKPR20_Step2_NonVacuityOrientation5D.lean`: `step2ModelMiddleOrientation5D` via induced regular-level orientation, explicit reflexive `step2ModelL0`, `step2ModelL0_apply`, `step2ModelRadius_small`, `step2ModelL0_track`. Build-nonvacuity-orient-1.log: 3688 jobs, all five declarations standard axioms.

### Full Step 2 data witness

`BKKPR20_Step2_NonVacuity5D.lean`:
```lean
theorem step2_rankOne_pairing_unit {a b : ℕ → ℕ}
    [Subsingleton (Σ n : ℕ, Fin (a n))] [Subsingleton (Σ n : ℕ, Fin (b n))]
    (E : GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ b)
    (x : Σ n : ℕ, Fin (a n)) (y : Σ n : ℕ, Fin (b n)) :
    pairingMatrixEntry E.toLinearMap x y = 1 ∨ pairingMatrixEntry E.toLinearMap x y = -1

theorem bkkpr20_step2_data_nonvacuous :
    ∃ S : BoundedSpreadPure23Data5D isOpen_univ w2ModelCappedEndData
        (Homeomorph.Set.univ Euc4) w2ModelRadius,
      letI : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
        regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
      letI : IsManifold (𝓘(ℝ,Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
        (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
      ∃ (orient : SmoothOrientation4D (BKKPR20MiddleLevel5D S))
        (A : BKKPR20Step2Data5D isOpen_univ S.Wctrl orient),
        Nonempty A.ι ∧ Nonempty A.κ
```

Build-nonvacuity-2.log (3755 jobs):
```text
'Poincare4DModern.Outer.step2_rankOne_pairing_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.bkkpr20_step2_data_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
```
The full model proof is not an extra hypothesis of Accept/S2. It verifies that the inhabited type's geometric requirements are genuinely satisfiable with nonempty indices, beyond A5's earlier Fin 4 exact slide model.

## Lead gate and source audit

Lead decision 12 (13:58 UTC): 200 imported modules, theorem closure 102,718 constants, no nonstandard axioms or proof escapes; S2, A5c, S1B and S3 acceptance files load in one environment (349 modules). S2 and A5c both passed the independent gate. hSlide is removed from the frontier. No further changes to Step2 proof sources after this decision. The local source-closure audit `audit-accept-5.txt` confirms all imported Step2 sources have compiled objects, no forbidden proof tokens, and no old Part3/Part4 module in the source import closure.

## Frozen hash check at closure
All four original files and the adopted V2 definition match:
```text
b4fb7e00045a4703c761c50c736ead8a05bc4482e6e68d47004019de332e4498  Outer/BKKPR20_ActiveEndToEndBridge5D.lean
20ad427b27293a898bc05ec333a6e6634c5a1cbad4661035d106d30c89e51533  Core/TwoScaleDETInterface4D.lean
6d095d9cd33a939e11e4ae883b1181d93912ce4b98c59a5e076e3412c2cc5123  Core/TwoScaleProp16Interface4D.lean
d3df933bac64d736741765b16ab27488594f6736d10cd5112e9478897bd4786a  Final/MasterReduction.lean
1f99e282a6c809f6d427ef5e5f0f84891398674bbac22524ad41b03081b5f8a3  Outer/BKKPR20_Step2_ObligationV2_5D.lean
```

Below are the intermediate compiled reductions and their audit history. Statements of residuals in this history are retired as acceptance hypotheses.

## Continuation 1 — V2 path interface and active geometry repairs

Lead-authorized exact input, published in INTERFACE_NOTES:

```lean
def Step2MiddleShellPaths5D
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    HasControlledPaths (fun m : BKKPR20MiddleLevel5D S => (S.Wctrl.r m.1.1).1) C
```

The NEW module `BKKPR20_Step2_ObligationV2_5D.lean` defines precisely
the old obligation plus that binder. Compiled:
`step2_v2_of_step2`, `HasControlledPaths.of_radius_error` (uniform radius
error E increases shell allowance by 2E), and
`Step2MiddleShellPaths5D.seam_paths` (actual middle agrees exactly with upper
seam by hmid_emb; lower seam differs by at most ctrl.K). The NEW reduction
`BKKPR20_Step2_ObligationReductionV2_5D.lean` uses the supplied shell paths
and thus no longer asks for geometric realization under arbitrary maps that
lack uniform shell control. The first continuation residual
`Step2RealizeControlledBlockProductV2_5D` is the prior exact product realization
with additional supplied C_path, nonnegativity and actual upper-middle path
control. It was subsequently replaced by the actual prepared-product realization, now proved.

### Compiled new geometric lemmas during continuation

- `BKKPR20_Step2_NeckDropV2_4D.lean` — `exists_push2_drop1_min_4d` with the exact original statement; first controlled drop and minimum construction; helper `sphereLocalInv4D_sphereLocalParam4D_self`. Build drop-3.
- `BKKPR20_Step2_NeckNorthPushV2_4D.lean` — `exists_smooth_point_move_avoiding_trace_4d`, `annularNorthRayStep2_eq_framing`, `exists_push_to_north_ray_v2_4d`; direct smooth point push along guiding arc, compact support disjoint from obstacles, exact first hit and positive clearance. Build north-2.
- `BKKPR20_Step2_NeckDentV2_4D.lean` — `dent_beltExpand_exact_geometry_4d_v2`, full corrected simultaneous cap/skirt/upper-noncap classification with support 7/4. Noncap upper points fixed exactly and have radius strictly >3/2. Build dent-v2-1.
- `BKKPR20_Step2_NeckCapIntersectionV2_4D.lean` — `annularSphereAlgInter_single_slide_cap_v2_4d`, exact signed finite intersection sum given cap parametrization and local identity/partition. Proves actual transversality + add/subtract formula (bijection of hit sets and determinant-chain signs), not a postulated matrix action. Build cap-inter-3.
- `BKKPR20_Step2_CoreSlabNeighborhood5D.lean` — `exists_pathConnected_openSlab_avoiding_cores_4d`, `exists_connected_neighborhood_closure_of_finite_cores`, `exists_scaledTube_range_subset_open`. Controlled open slab through active cores avoiding inactive cores, then shrink to a connected region whose closure still avoids inactive cores. Its shell enlargement depends only on the original prescribed C, not on tube oscillation in previously slid blocks. Build core-slab-2.
- `BKKPR20_Step2_SimultaneousTubeClearance5D.lean` — `exists_simultaneous_block_tube_clearance`: choose all positive shrink radii so active tubes fit open zones and inactive tubes avoid closed zones; only finitely many zones meet each compact original tube. Build simultaneous-clearance-1.
- `BKKPR20_Step2_ShrinkSlabControl5D.lean` — `shrinkUpperHalf_5d_radius_displacement`, `topSliceUpperHalf_radius_bound`, `embL5UpperHalf_radius_bound`, `regular23SlabControl_shrinkUpper3Handles_5d`: uniform displacement and exact slab transfer through upper normal shrinking with full extended-tube bounds.
- `BKKPR20_Step2_TightTubeExtension5D.lean` — `extendTightUpperTube`, `exists_extendTightUpperTube_radius_bound`: compactness gives a positive continuous radial compression of the outer annulus, identity on model radius ≤1 and no change of actual collar, H3 or flow, giving uniform extended-tube control from core handle control. Build tight-tube-3.

- `BKKPR20_Step2_NeckPush2V2_4D.lean` — `exists_push2_in_extendedBelt_4d_v2`: the complete second coordinate push into the extended belt, including exact cap/untouched partition and disjointness. Build-push2-4 green after splitting inverse and classification into smaller helper proofs.
- `BKKPR20_Step2_ShrinkLowerSlabControl5D.lean` — `regular23SlabControl_shrinkLower2Handles_5d`, `regular23SlabControl_extendTightLower2Handles_5d`, upper counterpart, `exists_extendTightLower2Handles_radius_bound`, upper counterpart, and exact evaluation at radius ≤1. Lower shrink uses duality with bottom marking preserved; tight extensions retain actual handle and collar data. Green.

- `BKKPR20_Step2_BlockMatrixActions5D.lean`: `step2GOriginalEquiv_radius`, `step2FOriginalEquiv_radius`, `exists_step2GBlockLists`, `exists_step2FBlockLists`. Original indices remain within 2D of block center 2kD. G lists reversed/transposed for right multiplication; F lists direct in dual lower half. Exact sum formula for any linear map, not just final permutation.
- `BKKPR20_Step2_StridedMatrixScheduler5D.lean`: `exists_step2_strided_schedule` processes finitely many colors; compiled invariant keeps future spheres/entries unchanged and completed entries fixed, proving all-block product. Geometry of each color is still to be supplied.
- `BKKPR20_Step2_BlockState5D.lean`: `Step2UpperBlockState`, actual `Step2UpperBlockLocal.trans`, sign generator and right-multiplication algebra with inactive charts/att/scale fixed. build-block-state-2 green.
- `BKKPR20_Step2_BlockStateTransfer5D.lean`: `exists_step2UpperBlockState_shrink`, `exists_step2_finite_belt_cover`, `exists_step2UpperBlockState_of_columns`, exact state shrink and finite relevant opposite-sphere family via compactness. build-block-state-transfer-2 green.
- `BKKPR20_Step2_BlockZoneGeometry5D.lean`: `exists_step2_compatible_topZones`, explicit compact/open top zones from the flow and active H3 belts, pairwise disjoint and locally finite, closed 5D zones locally finite, exact flow and outside-collar premises. build-block-zone-2 green.

- `BKKPR20_Step2_BlockControlTransfer5D.lean`: `pasteDisjointBlocksUpperHalf_5d_local_evaluation`, `step2_blockZoneCl_radius_bound_of_mid_and_H3`, `pasteDisjointBlocksUpperHalf_5d_radius_displacement` prove exact active/inactive chart and collar evaluations with uniform movement from original closed zones. Build block-control-4 green.
- `BKKPR20_Step2_InitialControlledTransversality5D.lean`: `exists_initial_transverse_upperHalf_isotopy_controlled_5d` strengthens the actual transverse producer to give both R_trans and exact-tube R_small with control and the identical ambient upper seam. Build initial-control-2 green.

- `BKKPR20_Step2_NeckMiddleV2_4D.lean`: **`exists_single_slide_mid_map_v2_4d` now PROVED**, build-middle-v2-6 green. This is the complete corrected 4D middle-level slide: two compactly supported pushes, annular chart, corrected 7/4 cap/skirt, glued local smooth diffeomorphism on a neighborhood, a positive shrunken regular framed sphere, exact 2-case belt chart bridge, and signed transverse intersection sum. The 5D transfer subsequently compiled as above.
All named compiled results above have only [propext, Classical.choice,
Quot.sound]. Source declarations are in the named new files; original
Part3/Part4 untouched. Middle consumer compiled on corrected 7/4 support; Upper and A5 block iterations / actual strided rounds are now compiled as above.

**Residual shrunk (12:08 UTC, compiled):**
`BKKPR20_Step2_GenericHalfControl5D.lean` proves
`exists_controlled_shrinkUpperHalf_5d` (exact scaled tube, unchanged
bottom embedding and high collar, uniform real control 9K+4), and actual
slab-control transfers `regular23SlabControl_replaceUpperHalf_of_bounds`,
`regular23SlabControl_replaceLowerHalf_of_bounds`.
`BKKPR20_Step2_FinalRegularization5D.lean` proves
`exists_controlled_shrunk_allV_bij_regular23_5d` (no extra full tube bound
hypotheses: actual regular core sphere tubes at arbitrary positive scales
≤1/2 plus slab control imply same-R normalized tubes, unchanged bottom,
same core and local-core maps, and all-v bijectivity) and
`step2AnnularAlgInter_congr_core` (finite signed sums exactly invariant).
`BKKPR20_Step2_RegularCoreReduction5D.lean` proves
`step2BlockProductV2_of_regularCoreProduct` and
`step2_v2_of_regularCoreProduct` from this new geometry. Accept/S2 now
uses only `Step2RealizeControlledRegularCoreProduct5D`, whose full
statement is in that file. It is strictly smaller: the geometric
output requires core regularity and arbitrary positive scales ≤1/2,
NOT final scale 1/2 or all-v regularity. The still-open part is the actual
block-product realization; initial controlled exact-tube preparation is
being verified separately. Logs build-generic-half-2, build-final-reg-3,
build-regular-core-reduction-1, build-v2-accept-2 all green, standard
axioms only. All lane builds remain serial.

**Residual shrunk again (12:39 UTC, compiled).** 
`BKKPR20_Step2_PreparedProductReduction5D.lean` defines
`Step2RealizeControlledPreparedProduct5D`, a strictly focused geometric
problem on ONE actual slab-controlled R with exact half-scale tube
realizations of the annular regular transverse pair and the prescribed
shell paths. The previous arbitrary triple R₀,R_trans,R_small, algebraic
permutation/diagonal witnesses and tracking assumptions no longer form
the internal geometric hypothesis. The producer now demonstrably builds
the exact controlled input, and `step2_v2_of_preparedProduct5D` uses its
output and final normalization to close the unchanged V2 consumer.
Build-prepared-product-2 and build-v2-accept-3 green, standard axioms.

Cross-lane collaboration: W2-A5 has compiled the exact abstract single-slide interface and finite list iteration over our geometry state, the strided driver and two-half assembler. The verified consumer is in the acceptance import closure, and the only remaining proof is the concrete neck-slide.

**Residual shrunk to the single slide (12:51 UTC, compiled).** W2-A5
completed the exact finite list induction, locally finite strided rounds,
both dual-lower F and upper G factor realizations, and same-R control
transfer in its explicitly named modules. In particular
`step2RealizeControlledPreparedProduct5D_of_singleSlide_A5 :
Step2SingleAnnularHandleSlideUpperHalf5D_A5 →
Step2RealizeControlledPreparedProduct5D` and
`bkkpr20Step2Obligation5D_v2_of_singleSlide_A5` compile with only the
standard axioms (A5/build-step2v2-1.log). Our Accept/S2 imports that
proved consumer and takes ONLY `Step2SingleAnnularHandleSlideUpperHalf5D_A5`
as a residual (build-v2-accept-4 green). This is the exact type of the
concrete `exists_single_annular_handle_slide_upperHalf_v2_5d` being
developed on the corrected 7/4 cutoff. No change to authorized V2.
All earlier drafted duplicate global modules are not in the acceptance
import closure. MiddleV2 build6 is green with the full exact bridge and algebraic law. UpperV2 build1 had an early parser issue and local proof errors; repaired by the final build5 described above.

## Current dependency ledger

| Link / field | Status | Compiler-checked declaration / remaining gap |
|---|---|---|
| Original indices and marked regular cobordism | PROVED | `BoundedSpreadCobordismPackage5D.R`, `pkg.ctrl`, `pkg.bot_eq` |
| Original annular tube equations, scale 1/2 | PROVED | `pkg.beltAnn`, `pkg.attAnn`, `pkg.hloTube_eq`, `pkg.hhiTube_eq`, `pkg.hS_inj`, `pkg.hT_inj`, `pkg.hS_bij`, `pkg.hT_bij`, `pkg.hS_open` |
| Initial transverse same-R exact tubes, slab control and fixed radius at middle | PROVED | `exists_initial_transverse_upperHalf_isotopy_controlled_5d` |
| Prescribed shell paths | INPUT, authorized V2 | `Step2MiddleShellPaths5D S`; `Step2MiddleShellPaths5D.seam_paths`; Step1B V2 producer compiled |
| Controlled integral matrix reduction | PROVED | `exists_regular23_controlled_handle_slides_to_delta_5d` |
| Finite elementary steps and block matrix action | PROVED | `exists_step2GBlockLists`, `exists_step2FBlockLists`, `exists_step2_strided_schedule` |
| Single framed neck slide | PROVED | `exists_single_annular_handle_slide_upperHalf_v2_5d`, `step2_singleAnnularHandleSlideUpperHalf5D`; all corrected 4D and 5D modules compiled. |
| Finite geometric list iteration | PROVED | `exists_step2UpperBlock_list_A5` |
| Locally finite supports and paste | PROVED | `exists_step2_compatible_topZones`, `pasteDisjointBlocksUpperHalf_5d_radius_displacement`, A5 zones |
| Iteration in separated rounds with original core windows, exact F/G product | PROVED | `exists_step2_separated_round_A5`, `exists_step2_strided_block_ops_A5`, `step2RealizeControlledPreparedProduct5D_of_singleSlide_A5` |
| Same-R final all-v regularity, exact half-scale tube realization, unchanged core intersection sums and bottom marking | PROVED | `exists_controlled_shrunk_allV_bij_regular23_5d`, `step2AnnularAlgInter_congr_core` |
| Final reindexing, finiteness, transversality, Kronecker and exact consumer | PROVED | `regular23SlabControl_reindex_refl`, `BKKPR20Step2Data5D.ofSigmaGeometry`, `step2_v2_of_preparedProduct5D`, `bkkpr20Step2Obligation5D_v2_of_singleSlide_A5` |

## Typing audit

The initial package supplies exact lower and upper tubes at scale 1/2.
The original initial-transversality theorem distinguished a controlled R_slid
from a shrunk R_small with exact tube framing, so they could not be silently
identified. The NEW actual producer proves both have control, same upper
seam, and exact geometry on R_small. Final controlled normalization proves
all fields on one actual R_final: both tube scale constants, bottom marking,
all-v bijectivity, unchanged core/local core maps and signed intersection sums.
No frozen statement has been edited.

## Last former residual (now discharged)

The exact named Prop is `Step2SingleAnnularHandleSlideUpperHalf5D_A5`,
declared in `Outer/BKKPR20_Step2_A5_SingleSlideBlockIter5D.lean` (lines 26–111).
It is the statement of the new single slide theorem (the concrete signature
is in NeckUpperV2); the concrete theorem discharges it, so no geometric oracle remains in
Accept/S2. It performs one real annular handle slide in a finite block,
with unchanged botEmb, r₀, inactive charts/tubes/belts, exact collar
locality and same transverse intersection add/subtract law.
The previous general block-product residual is now only a historical
checkpoint and is not an acceptance hypothesis. The historical audit of
the two genuine geometry/typing obstructions is retained below.

### Genuine control-path obstruction to the proposed route

The hypothesis of `exists_controlled_path_middleLevel_of_regular23_5d` is
`HasControlledPaths (regular23TopSeamRadius (Wctrl := Wctrl) R) C₁`.
`exists_proper_control_map_cappedCylinder_with_L0_and_shellPath` constructs
**some** witness with shell paths, not the prescribed S.Wctrl.
`ProperControlMapWitness` only demands properness, homotopy-track control
and pointwise loop-filling closeness. Those do not imply uniform shell
paths. For example, on the ordinary product ℝ⁴×I with vertical deformation
homotopies, let r(x,t)=f(‖x‖²), f(s)=s(2+sin s), δ constant 1/8.
This is a smooth nonnegative proper radius; vertical tracks have zero
change. For any loop the range of ‖x‖² is an interval [a,b]; the compact
radial shell times I (ball if a=0, otherwise S³×[a,b]×I, including a=b)
is simply connected. Fill the loop inside this shell. Every filling radius
value occurs at a point of the loop, so the pointwise loop_fill condition
holds. On the other hand take sₖ=3π/2+2πk and sₖ₊₁=sₖ+2π. These endpoints
have r values sₖ and sₖ₊₁ respectively. Every path between points with
these squared radii must attain squared radius sₖ+π, where f=3(sₖ+π).
The excess over the larger endpoint is 2sₖ+π, unbounded. Thus no finite
C satisfies HasControlledPaths for this radius. This is a precise
mathematical failure of the inference from generic control-map fields,
**not** a counterexample to the frozen Step 2 existential obligation:
the trivial cylinder has a trivial handle decomposition. No frozen
statement is established false. The frozen theorem is not silently changed.

### Original unbuilt modules

Single-target build of `BKKPR20_Step2_FramedNeckSlide4D` traversed compiled
Parts 1 and 2 and failed in Part3 before elaborating Part4. The original
Part3 diagnostic count was 101 Part3 error diagnostics (including repeated
timeouts and the maximum-error-limit diagnostic); see `build-neck-1.log`. Examples:
nonexistent bumpSmooth, sphereLocalParam4D_coord, private
contDiff_sphereLocalParam4D_ann, unknown det_ne_zero_of_bijective,
several type/cast and equality failures, reserved binder λ, and wrong
radial support estimate described below. Merely fixing tactics cannot seal
this manuscript. Neither original source was edited, and neither original
module is claimed rebuilt. Instead, the two coordinate-push lemmas and five
exact locality lemmas have compiled independent replacements (new names,
so no collisions when the full geometry is repaired). The acceptance
reduction does not import either unbuilt source.

### Machine-checked contradiction in Part3 (not frozen)

`BKKPR20_Step2_FramedNeckSlidePart3_4D.lean:2286`,
`dent_beltExpand_exact_geometry_4d`, is **false as typed**. Its first
conjunct fixes every point with radial squared norm greater than (99/64)².
In particular z=(0,0,13/8,0) must be fixed for t=1. Its second conjunct at
u=0 forces the first three coordinates of Φ₃(1,z) to be (3/2)·capRayMap(0).
The compiled `capRayMap_mem_sphere` gives ‖capRayMap(0)‖=1, hence that
radial norm must be 3/2, but z has norm 13/8. (Equivalently the third
coordinate of capRayMap(0) would have to be 13/12 >1.) The contradiction
is now proved by `no_dent_beltExpand_radius_claim_4d` in
`BKKPR20_Step2_DentRadiusObstruction4D.lean`, which negates exactly the
first two conjuncts. This is independent of any proof failure in Part3.
Its compiled axiom output is:

```
'Poincare4DModern.Outer.no_dent_beltExpand_radius_claim_4d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The previously proposed 99/64 cutoff cannot be used unchanged. The dent
support has radial norm at most √((105/64)²+(1/16)²) < 7/4, so a radial
support cutoff 7/4 is compatible with the actual dent and expand motion.
Changing the cutoff alone does **not** prove all remaining geometry:
`exists_push2_in_extendedBelt_4d` and the Part4 middle-slide partition
must be re-audited on the newly included annular region. The frozen
Step 2 statement itself is not refuted by this local counterexample.

The corrected cap-motion subclaim is now compiled as
`exists_dent_beltExpand_cap_radius_seven_fourths_4d` in the same new
module. It proves existence of one smooth ambient isotopy with support
inside the widened radial cutoff 7/4 and the same prescribed cap motion.
It does not prove the skirt/noncap classification or the consumer's
partition. Part4 uses the old cutoff at lines 360, 374, 648–658, 716,
772, 804, 916, 1868 and 1910; in particular K_3_euc/K_3_M and h3_out
must be reconciled with the new partition before rebuilding the full
single-slide theorem. This identifies a concrete repair target, not a
silent weakening of any accepted interface.

## Initial checkpoint: new compiled work (historical)

| New file under Poincare4DModern/Outer | Declarations / verified role |
|---|---|
| BKKPR20_Step2_ObligationReduction5D.lean | `step2HalfDisk`, `Step2RealizeControlledBlockProduct5D`, `step2_of_controlledBlockProduct5D`. Complete proof of the frozen obligation from the named residual. |
| BKKPR20_Step2_ReindexIdentity5D.lean | `regular23SlabControl_reindex_refl` and `BKKPR20Step2Data5D.ofSigmaGeometry`. Completes all final fields from the same actual R, deriving core injectivity and marked bottom. |
| BKKPR20_Step2_NeckCoordinatePush4D.lean | `exists_smoothBoxPush4D_verified`, `exists_smoothSlabPush4D_verified`: corrected compiled coordinate-push primitives from Part3. |
| BKKPR20_Step2_NeckLocality5D.lean | `reparamUpperHalf_5d_H3_eq_local`, `shrinkUpperHalf_5d_H3_not_mem_local`, `shrinkUpperHalf_5d_collarHi_outside_local`, `slideUpperHalf_5d_H3_not_mem_local`, `slideUpperHalf_5d_collarHi_outside_local`: compiled inactive chart and outside collar locality. |
| BKKPR20_Step2_BatchTubeAssembly5D.lean | `Step2AnnularColumnData`, `exists_annular_column_batch_paste_5d`: given compatible local block data/zones, one globally pasted RegularUpper3Half has exact tube scalings, transverse finite annular data and the prescribed per-column matrix, with unchanged botEmb, radius and high collar. |
| BKKPR20_Step2_OrientationSign5D.lean | `exists_sign_change_upperHalf_5d`: a sign generator changes only the chosen actual upper tube's parameterization, preserving handle sets, chart ranges, top collar, scale, tube ranges and transverse finiteness, with exact negation of selected matrix column. Lower sign operation can use dual lower-half formalism. |
| BKKPR20_Step2_DentRadiusObstruction4D.lean | `no_dent_beltExpand_radius_claim_4d`, `exists_dent_beltExpand_cap_radius_seven_fourths_4d`: exact local contradiction and repaired cap support. |

At the initial checkpoint, also new: `Poincare4DModern/Accept/S2.lean` (then conditional, now the exact unconditional V2 theorem); this REPORT
and the build logs in its directory. No imports were added to the root
library file and neither unbuilt original file was altered.

## Builds

Every invocation used the prescribed single-target command, from project root:

```sh
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build <target>
```

Only one of our builds was running at a time. Final results and retained
failed attempts (log names in coord_lead/W2/S2):

| Target (prefix Poincare4DModern.) | Logs | Result |
|---|---|---|
| Outer.BKKPR20_Step2_FramedNeckSlide4D | build-neck-1.log | FAIL, Part3 upstream; Part4 not reached |
| Outer.BKKPR20_Step2_NeckCoordinatePush4D | build-coordinate-1.log, -2.log, -3.log | PASS on 3 |
| Outer.BKKPR20_Step2_ReindexIdentity5D | build-reindex-1.log; rebuilt via Accept.S2 | PASS via acceptance after correcting initial rewrite errors |
| Outer.BKKPR20_Step2_BatchTubeAssembly5D | build-batch-1.log | PASS |
| Outer.BKKPR20_Step2_NeckLocality5D | build-locality-1.log, -2.log, -3.log | PASS on 3 |
| Outer.BKKPR20_Step2_OrientationSign5D | build-sign-1.log, -2.log | PASS on 2 |
| Outer.BKKPR20_Step2_DentRadiusObstruction4D | build-dent-1.log, -2.log | PASS (2 adds repaired cap motion); both declarations clean |
| Accept.S2 | build-accept-1.log, -2.log, -3.log | PASS on 2 and 3; final 3 has weaker residual without unnecessary C equality |

The original checkpoint proof modules have compiled objects. Exact historical #print axioms outputs
from the successful logs (log prefix/line numbers stripped, declaration
output unmodified):

```text
'Poincare4DModern.Outer.exists_smoothBoxPush4D_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.exists_smoothSlabPush4D_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.reparamUpperHalf_5d_H3_eq_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.shrinkUpperHalf_5d_H3_not_mem_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.shrinkUpperHalf_5d_collarHi_outside_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Outer.slideUpperHalf_5d_H3_not_mem_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.slideUpperHalf_5d_collarHi_outside_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Outer.exists_annular_column_batch_paste_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.exists_sign_change_upperHalf_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.no_dent_beltExpand_radius_claim_4d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.exists_dent_beltExpand_cap_radius_seven_fourths_4d' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Outer.regular23SlabControl_reindex_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.BKKPR20Step2Data5D.ofSigmaGeometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Outer.step2_of_controlledBlockProduct5D' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Accept.step2_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Frozen-file SHA-256 (checked against RULES; exact matches):

```text
b4fb7e00045a4703c761c50c736ead8a05bc4482e6e68d47004019de332e4498  Outer/BKKPR20_ActiveEndToEndBridge5D.lean
20ad427b27293a898bc05ec333a6e6634c5a1cbad4661035d106d30c89e51533  Core/TwoScaleDETInterface4D.lean
6d095d9cd33a939e11e4ae883b1181d93912ce4b98c59a5e076e3412c2cc5123  Core/TwoScaleProp16Interface4D.lean
d3df933bac64d736741765b16ab27488594f6736d10cd5112e9478897bd4786a  Final/MasterReduction.lean
```

No frozen statement or old unbuilt source was edited. No new proof source uses sorry,
admit, extra axioms or other prohibited escapes. The failed intermediate
logs of course contain Lean elaborator error diagnostics; none is a
successful proof artifact.

## Appendix: exact residual and statements of new declarations

All signatures below are from new compiled source, in namespace
Poincare4DModern.Outer (except Accept.step2_closed above). The surrounding
variable declarations and imports are given in the named source files.

### BKKPR20_Step2_ObligationReduction5D.lean

```lean
def step2HalfDisk (u : Metric.closedBall (0 : Euc 2) 2) : ClosedD2 :=
  ⟨(1 / 2 : ℝ) • u.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
    linarith⟩

/-- Residual geometric realization problem for Step 2.

The input already includes a slab-controlled transverse marked cobordism, regular
annular sphere data (with exact half-radius tube models in a second, shrunk
cobordism), its actual geometric intersection matrix as a spread-one isomorphism
after rebinning, and the two specified block operations. The output must realize
that exact matrix product, not merely some invertible matrix or some unspecified
permutation. The original handle grading is retained for geometric control.
The residual includes control of the tube-shrinking/slide changes and the final
regular framings. -/
def Step2RealizeControlledBlockProduct5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (Wctrl : ProperControlMapWitness
      (singleEndProperHCobordismOfCapped hU D eU) δ)
    (hδ_small : ∀ t : HalfLine, δ t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (Wctrl.r (cappedBottom U (L₀ (t, x)))) (Wctrl.r (cappedBottom U x)) <
        δ (Wctrl.r (cappedBottom U (L₀ (t, x)))))
    {M_mid : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    {c₂ c₃ : ℕ → ℕ}
    (R₀ R_trans R_small : Regular23HandleCobordism5D (CappedCylinder U) P M_mid
      (⟨U, hU⟩ : TopologicalSpace.Opens P)
      (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n)))
    (ctrl : Regular23SlabControl5D Wctrl R_trans)
    (orient : SmoothOrientation4D M_mid)
    (belt : (Σ n : ℕ, Fin (c₂ n)) → AnnularCInfFramedSphere M_mid ∅)
    (att : (Σ n : ℕ, Fin (c₃ n)) → AnnularCInfFramedSphere M_mid ∅)
    (hC_trans : R_trans.C = R₀.C)
    (hC_small : R_small.C = R₀.C)
    (hlo_trans : R_trans.lo = hC_trans ▸ R₀.lo)
    (hlo_small : R_small.lo = hC_small ▸ R₀.lo)
    (hloTube_trans : R_trans.loTube = R₀.loTube)
    (hloTube_small : R_small.loTube = R₀.loTube)
    (hcol_trans : ∀ (m₁ : (⟨U, hU⟩ : TopologicalSpace.Opens P)) (s : unitInterval),
      (R_trans.hi.collarHiHomeo.symm (m₁, s)).1.1 =
        (R₀.hi.collarHiHomeo.symm (m₁, s)).1.1)
    (hH3_trans : ∀ (j : Σ n : ℕ, Fin (c₃ n)) (q : ModelH3),
      ∃ q₀ : ModelH3, ((R_trans.hi.h3Chart j).symm q).1.1 =
        ((R₀.hi.h3Chart j).symm q₀).1.1)
    (hhiTube_range_small : ∀ j, Set.range (R_small.hiTube j) ⊆ Set.range (R₀.hiTube j))
    (hlo : ∀ i (u : Metric.closedBall (0 : Euc 2) 2) (θ : SphereS2),
      R_small.loTube i (u, θ) = (belt i).framing (θ, step2HalfDisk u))
    (hhi : ∀ j (θ : SphereS2) (v : Metric.closedBall (0 : Euc 2) 2),
      R_small.hiTube j (θ, v) = (att j).framing (θ, step2HalfDisk v))
    (hhi_core : ∀ j (θ : SphereS2),
      R_trans.hiTube j (θ, ⟨0, mem_closedBall_self (by norm_num)⟩) = (att j).core θ)
    (hbelt_inj : ∀ i, Function.Injective (belt i).framing)
    (hatt_inj : ∀ j, Function.Injective (att j).framing)
    (hbelt_reg : ∀ i, (belt i).IsRegular)
    (hatt_reg : ∀ j, (att j).IsRegular)
    (hfin : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2}.Finite)
    (htrans : ∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att j).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (belt i) q.1)
        (annularSphereLocalCoreMap4D (att j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (D_bin : ℕ) (hD_pos : 0 < D_bin)
    (S_mat : SpreadOneIso (rebinRank D_bin c₂) (rebinRank D_bin c₃))
    (U₃ : BlockElementaryG (rebinRank D_bin c₃))
    (V₂ : BlockElementaryF (rebinRank D_bin c₂))
    (hmat : ∀ x y, pairingMatrixEntry S_mat.equiv.toLinearMap x y =
      annularAlgInter orient (belt (rebinSigmaEquiv D_bin hD_pos c₂ x))
        (att (rebinSigmaEquiv D_bin hD_pos c₃ y))
        (hfin _ _))
    (perm₂₃ : (Σ n : ℕ, Fin (rebinRank D_bin c₂ n)) ≃
      (Σ n : ℕ, Fin (rebinRank D_bin c₃ n)))
    (hspread : ∀ (n : ℕ) (i : Fin (rebinRank D_bin c₂ n)),
      |((perm₂₃ ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2)
    (hdelta : ∀ x y, pairingMatrixEntry (U₃.toLinearEquiv.toLinearMap.comp
          (S_mat.equiv.toLinearMap.comp V₂.toLinearEquiv.toLinearMap)) x y =
        if perm₂₃ x = y then 1 else 0),
    ∃ (R_final : Regular23HandleCobordism5D (CappedCylinder U) P M_mid
      (⟨U, hU⟩ : TopologicalSpace.Opens P)
      (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n)))
      (ctrl_final : Regular23SlabControl5D Wctrl R_final)
      (belt_final : (Σ n : ℕ, Fin (c₂ n)) → AnnularCInfFramedSphere M_mid ∅)
      (att_final : (Σ n : ℕ, Fin (c₃ n)) → AnnularCInfFramedSphere M_mid ∅),
      (∀ i (u : Metric.closedBall (0 : Euc 2) 2) (θ : SphereS2),
        R_final.loTube i (u, θ) = (belt_final i).framing (θ, step2HalfDisk u)) ∧
      (∀ j (θ : SphereS2) (v : Metric.closedBall (0 : Euc 2) 2),
        R_final.hiTube j (θ, v) = (att_final j).framing (θ, step2HalfDisk v)) ∧
      (∀ i (θ : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((belt_final i).framing (θ, v)) ∘
          annularSphereLocalFramedMap4D (belt_final i) θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)))) ∧
      (∀ j (θ : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((att_final j).framing (θ, v)) ∘
          annularSphereLocalFramedMap4D (att_final j) θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)))) ∧
      ∃ (hfin_final : ∀ i j, {q : SphereS2 × SphereS2 |
          (belt_final i).core q.1 = (att_final j).core q.2}.Finite),
        (∀ i j (q : SphereS2 × SphereS2),
          (belt_final i).core q.1 = (att_final j).core q.2 →
          manifoldTransverseSign4D orient
            (annularSphereLocalCoreMap4D (belt_final i) q.1)
            (annularSphereLocalCoreMap4D (att_final j) q.2)
            (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        ∀ x y, annularAlgInter orient
          (belt_final (rebinSigmaEquiv D_bin hD_pos c₂ x))
          (att_final (rebinSigmaEquiv D_bin hD_pos c₃ y))
          (hfin_final _ _) =
          pairingMatrixEntry (U₃.toLinearEquiv.toLinearMap.comp
              (S_mat.equiv.toLinearMap.comp V₂.toLinearEquiv.toLinearMap)) x y
```

```lean
theorem step2_of_controlledBlockProduct5D
    (hGeom : Step2RealizeControlledBlockProduct5D) :
    BKKPR20Step2Obligation5D
```

### BKKPR20_Step2_ReindexIdentity5D.lean


```lean
def regular23SlabControl_reindex_refl
    {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    {R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
      (Σ n : ℕ, Fin (c₂ n)) (Σ m : ℕ, Fin (c₃ m))}
    (ctrl : Regular23SlabControl5D Wctrl R) :
    Regular23SlabControl5D Wctrl (reindexRegular23Cobordism5D R (Equiv.refl _) (Equiv.refl _))
```

```lean
def BKKPR20Step2Data5D.ofSigmaGeometry
    (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid (⟨U, hU⟩ : TopologicalSpace.Opens P)
      (Σ n : ℕ, Fin (c₂ n)) (Σ m : ℕ, Fin (c₃ m)))
    (ctrl : Regular23SlabControl5D Wctrl R)
    (orient : SmoothOrientation4D M_mid)
    (belt : (Σ n : ℕ, Fin (c₂ n)) → AnnularCInfFramedSphere M_mid ∅)
    (att : (Σ m : ℕ, Fin (c₃ m)) → AnnularCInfFramedSphere M_mid ∅)
    (hbelt_bij : ∀ i (θ : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((belt i).framing (θ, v)) ∘ annularSphereLocalFramedMap4D (belt i) θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1))))
    (hatt_bij : ∀ j (θ : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((att j).framing (θ, v)) ∘ annularSphereLocalFramedMap4D (att j) θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1))))
    (cS : (Σ n : ℕ, Fin (c₂ n)) → ℝ)
    (hcS_pos : ∀ i, 0 < cS i)
    (hcS_le : ∀ i, cS i ≤ 1 / 2)
    (cT : (Σ m : ℕ, Fin (c₃ m)) → ℝ)
    (hcT_pos : ∀ j, 0 < cT j)
    (hcT_le : ∀ j, cT j ≤ 1 / 2)
    (hloTube_eq : ∀ (i : Σ n : ℕ, Fin (c₂ n)) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      R.loTube i (u, θ) = (belt i).framing (θ, ⟨cS i • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
        nlinarith only [hu, hcS_pos i, hcS_le i]⟩))
    (hhiTube_eq : ∀ (j : Σ m : ℕ, Fin (c₃ m)) (θ : unitSphere 3) (v : Metric.closedBall (0 : Euc 2) 2),
      R.hiTube j (θ, v) = (att j).framing (θ, ⟨cT j • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
        have hv : ‖v.1‖ ≤ 2 := mem_closedBall_zero_iff.mp v.2
        nlinarith only [hv, hcT_pos j, hcT_le j]⟩))
    (perm : (Σ n : ℕ, Fin (c₂ n)) ≃ (Σ m : ℕ, Fin (c₃ m)))
    (hfin : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2}.Finite)
    (htrans : ∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att j).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (belt i) q.1)
        (annularSphereLocalCoreMap4D (att j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (hkronecker : ∀ i j,
      letI : DecidableEq (Σ m : ℕ, Fin (c₃ m)) := Classical.decEq _
      annularAlgInter orient (belt i) (att j) (hfin i j) = if perm i = j then 1 else 0) :
    BKKPR20Step2Data5D hU Wctrl orient
```

### BKKPR20_Step2_NeckCoordinatePush4D.lean


```lean
lemma exists_smoothBoxPush4D_verified {U : Set Euc4} (c : Euc4) (dir : Fin 4)
    {d a_lo a_min a_max a_hi R_tr : ℝ}
    (hlo : a_lo < a_min) (hmid : a_min ≤ a_max) (hhi : a_max < a_hi) (hR : 0 < R_tr)
    (hc_lo : a_min ≤ c dir) (hc_hi : c dir ≤ a_max)
    (hd_lo : a_min ≤ c dir + d) (hd_hi : c dir + d ≤ a_max)
    (hBox : {x : Euc4 | (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ≤ R_tr ^ 2 ∧
      a_lo ≤ x dir ∧ x dir ≤ a_hi} ⊆ U) :
    ∃ Φ : SmoothAmbientIsotopy4D U,
      (∀ t (x : Euc4),
        (R_tr ^ 2 < (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ∨
          x dir < a_lo ∨ a_hi < x dir) → Φ.toAmbient.homeo t x = x) ∧
      (∀ (x : Euc4),
        (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ≤ (R_tr / 4) ^ 2 →
        x dir = c dir →
        Φ.toAmbient.homeo 1 x = x + d • EuclideanSpace.single dir 1) ∧
      (∀ (x : Euc4), x dir = c dir →
        min (c dir) (c dir + d) ≤ (Φ.toAmbient.homeo 1 x) dir ∧
        (Φ.toAmbient.homeo 1 x) dir ≤ max (c dir) (c dir + d) ∧
        ∀ i : Fin 4, i ≠ dir → (Φ.toAmbient.homeo 1 x) i = x i)
```

```lean
lemma exists_smoothSlabPush4D_verified {U : Set Euc4} (c : Euc4) (dir : Fin 4)
    {d a_lo a_min a_max a_hi R_tr : ℝ}
    (hlo : a_lo < a_min) (hmid : a_min ≤ a_max) (hhi : a_max < a_hi) (hR : 0 < R_tr)
    (hBox : {x : Euc4 | (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ≤ R_tr ^ 2 ∧
      a_lo ≤ x dir ∧ x dir ≤ a_hi} ⊆ U) :
    ∃ Φ : SmoothAmbientIsotopy4D U,
      (∀ t (x : Euc4),
        (R_tr ^ 2 < (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ∨
          x dir < a_lo ∨ a_hi < x dir) → Φ.toAmbient.homeo t x = x) ∧
      (∀ (x : Euc4),
        (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ≤ (R_tr / 4) ^ 2 →
        a_min ≤ x dir → x dir ≤ a_max → a_min ≤ x dir + d → x dir + d ≤ a_max →
        Φ.toAmbient.homeo 1 x = x + d • EuclideanSpace.single dir 1) ∧
      (∀ (x : Euc4),
        x dir + min 0 d ≤ (Φ.toAmbient.homeo 1 x) dir ∧
        (Φ.toAmbient.homeo 1 x) dir ≤ x dir + max 0 d ∧
        ∀ i : Fin 4, i ≠ dir → (Φ.toAmbient.homeo 1 x) i = x i)
```

### BKKPR20_Step2_NeckLocality5D.lean


```lean
lemma reparamUpperHalf_5d_H3_eq_local {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (φ : κ → (unitSphere 3 ≃ₜ unitSphere 3)) (k : κ) (hk : φ k = Homeomorph.refl _) :
    (reparamUpperHalf_5d H φ).hi.H3 k = H.hi.H3 k ∧
    ∀ q : ModelH3, (((reparamUpperHalf_5d H φ).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1
```

```lean
lemma shrinkUpperHalf_5d_H3_not_mem_local {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2)
    {k : κ} (hk : k ∉ S_idx) :
    (shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.H3 k = H.hi.H3 k ∧
    ∀ q : ModelH3, (((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1
```

```lean
lemma shrinkUpperHalf_5d_collarHi_outside_local {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2)
    (m₁ : M₁) (s : unitInterval)
    (hout : m₁ ∉ (⋃ j ∈ S_idx, U_top H j) ∨ (1 / 2 : ℝ) ≤ s.1) :
    ((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.collarHiHomeo.symm (m₁, s)).1 =
      (H.hi.collarHiHomeo.symm (m₁, s)).1
```

```lean
lemma slideUpperHalf_5d_H3_not_mem_local {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j)) (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_lf : LocallyFinite (fun j => Set.range (T_new j)))
    (hT_inact : ∀ b, b ∉ S_active → T_new b = H.hiTube b)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active,
        (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hmem⟩).1 = H.hi.botEmb (H.hiTube j q))
    {k : κ} (hk : k ∉ S_active) :
    (slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hi.H3 k =
      H.hi.H3 k ∧
    ∀ q : ModelH3,
      (((slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hi.h3Chart k).symm q).1 =
        ((H.hi.h3Chart k).symm q).1
```

```lean
lemma slideUpperHalf_5d_collarHi_outside_local {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j)) (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_lf : LocallyFinite (fun j => Set.range (T_new j)))
    (hT_inact : ∀ b, b ∉ S_active → T_new b = H.hiTube b)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active,
        (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hmem⟩).1 = H.hi.botEmb (H.hiTube j q))
    {m₁ : M₁} (hm₁ : m₁ ∈ (⋃ j ∈ S_active, U_top H j)ᶜ)
    (hΦ_fix : ∀ t : unitInterval,
      Φ.homeo t ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩ =
        ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩)
    (s : unitInterval) :
    ((slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hi.collarHiHomeo.symm
      (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1
```

### BKKPR20_Step2_BatchTubeAssembly5D.lean

```lean
structure Step2AnnularColumnData
    (orient : SmoothOrientation4D M_mid)
    (belt : ι → AnnularCInfFramedSphere M_mid ∅)
    (tube : (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (column : ι → ℤ) where
  att : AnnularCInfFramedSphere M_mid ∅
  scale : ℝ
  scale_pos : 0 < scale
  scale_le : scale ≤ 1 / 2
  framing_inj : Function.Injective att.framing
  regular : att.IsRegular
  tube_eq : ∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
    tube (θ, w) = att.framing (θ, ⟨scale • w.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos scale_pos]
      have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
      nlinarith only [hw, scale_pos, scale_le]⟩)
  finite : ∀ i, {p : SphereS2 × SphereS2 | (belt i).core p.1 = att.core p.2}.Finite
  transverse : ∀ i (p : SphereS2 × SphereS2), (belt i).core p.1 = att.core p.2 →
    manifoldTransverseSign4D orient (annularLocalCoreMap4D (belt i) p.1)
      (annularLocalCoreMap4D att p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0
  algebraic : ∀ i, annularSphereAlgInter orient (belt i) att (finite i) = column i
```

```lean
theorem exists_annular_column_batch_paste_5d
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : β → Set κ) (hS_disj : Pairwise (Disjoint on S))
    (H_blk : β → RegularUpper3Half5D W_hi M_mid M₁ κ)
    (K_mid U_mid : β → Set M_mid)
    (hKmid_cl : ∀ b, IsClosed (K_mid b)) (hUmid_op : ∀ b, IsOpen (U_mid b))
    (hUmid_sub : ∀ b, U_mid b ⊆ K_mid b)
    (hKmid_lf : LocallyFinite K_mid) (hKmid_disj : Pairwise (Disjoint on K_mid))
    (K_top V_top : β → Set M₁)
    (hKtop_cl : ∀ b, IsClosed (K_top b)) (hVtop_op : ∀ b, IsOpen (V_top b))
    (hVtop_sub : ∀ b, V_top b ⊆ K_top b)
    (hKtop_lf : LocallyFinite K_top) (hKtop_disj : Pairwise (Disjoint on K_top))
    (hW_lf : LocallyFinite (blockZoneCl H S K_top))
    (hbot : ∀ b, (H_blk b).hi.botEmb = H.hi.botEmb)
    (hr0 : ∀ b, (H_blk b).hi_r₀ = H.hi_r₀)
    (hinact : ∀ b k, k ∉ S b →
      (H_blk b).hiTube k = H.hiTube k ∧ (H_blk b).hi.H3 k = H.hi.H3 k ∧
      ∀ q : ModelH3, (((H_blk b).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1)
    (hBelt_inact : ∀ b k, k ∉ S b → (H_blk b).hiBelt3 k = H.hiBelt3 k)
    (hT_in : ∀ b, ∀ k ∈ S b,
      Set.range (H.hiTube k) ⊆ U_mid b ∧ Set.range ((H_blk b).hiTube k) ⊆ U_mid b)
    (hcol_out : ∀ b (m₁ : M₁), m₁ ∉ V_top b →
      (∀ s : unitInterval, ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ k ∈ S b, ((H_blk b).hi.collarHiHomeo.symm (m₁, 0)).1 ∉ (H_blk b).hi.H3 k))
    (hH3_top : ∀ b, ∀ k ∈ S b, ∀ m₁ : M₁,
      (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k → m₁ ∈ V_top b)
    (hflow_mid_top : ∀ b (x : M_mid)
      (hx : x ∈ (⋃ j, (fun q : ModelAttach3 => (H.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ),
      x ∈ U_mid b ↔ (H.hiFlow ⟨x, hx⟩).1 ∈ V_top b)

    (orient : SmoothOrientation4D M_mid)
    (belt : ι → AnnularCInfFramedSphere M_mid ∅)
    (target : ι → κ → ℤ)
    (hLocal : ∀ b k, k ∈ S b →
      Nonempty (Step2AnnularColumnData orient belt ((H_blk b).hiTube k) (fun i => target i k)))
    (hOriginal : ∀ k, (∀ b, k ∉ S b) →
      Nonempty (Step2AnnularColumnData orient belt (H.hiTube k) (fun i => target i k)))
    (cutoff : ℝ)
    (hhigh : ∀ b m₁ (s : unitInterval), cutoff ≤ s.1 →
      ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) :
    ∃ H' : RegularUpper3Half5D W_hi M_mid M₁ κ,
      H'.hi.botEmb = H.hi.botEmb ∧ H'.hi_r₀ = H.hi_r₀ ∧
      (∀ m₁ (s : unitInterval), cutoff ≤ s.1 →
        (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ k, Nonempty (Step2AnnularColumnData orient belt (H'.hiTube k) (fun i => target i k)))
```

### BKKPR20_Step2_OrientationSign5D.lean


```lean
theorem exists_sign_change_upperHalf_5d
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (a : κ)
    (orient : SmoothOrientation4D M_mid)
    (belt : ι → AnnularCInfFramedSphere M_mid ∅)
    (att : κ → AnnularCInfFramedSphere M_mid ∅)
    (cT : κ → ℝ) (hcT_pos : ∀ j, 0 < cT j) (hcT_le : ∀ j, cT j ≤ 1 / 2)
    (hTube : ∀ (j : κ) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      H.hiTube j (θ, w) = (att j).framing (θ, ⟨cT j • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
        have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
        nlinarith only [hw, hcT_pos j, hcT_le j]⟩))
    (hatt_inj : ∀ j, Function.Injective (att j).framing)
    (hatt_reg : ∀ j, (att j).IsRegular)
    (hfin : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2}.Finite)
    (htr : ∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att j).core q.2 →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (belt i) q.1)
        (annularLocalCoreMap4D (att j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) :
    ∃ (H' : RegularUpper3Half5D W_hi M_mid M₁ κ)
      (att' : κ → AnnularCInfFramedSphere M_mid ∅),
      H'.hi.botEmb = H.hi.botEmb ∧
      H'.hi_r₀ = H.hi_r₀ ∧
      H'.hi.H3 = H.hi.H3 ∧
      (∀ j (q : ModelH3), ∃ q₀ : ModelH3,
        ((H'.hi.h3Chart j).symm q).1 = ((H.hi.h3Chart j).symm q₀).1) ∧
      (∀ (m : M₁) (s : unitInterval),
        (H'.hi.collarHiHomeo.symm (m, s)).1 = (H.hi.collarHiHomeo.symm (m, s)).1) ∧
      (∀ j, att' j = if j = a then (att j).reverseOrientStep2 else att j) ∧
      (∀ j, Function.Injective (att' j).framing) ∧
      (∀ j, (att' j).IsRegular) ∧
      (∀ j, Set.range (H'.hiTube j) = Set.range (H.hiTube j)) ∧
      (∀ j, j ≠ a → H'.hiTube j = H.hiTube j) ∧
      (∀ (j : κ) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube j (θ, w) = (att' j).framing (θ, ⟨cT j • w.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
          have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
          nlinarith only [hw, hcT_pos j, hcT_le j]⟩)) ∧
      ∃ hfin' : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att' j).core q.2}.Finite,
        (∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att' j).core q.2 →
          manifoldTransverseSign4D orient (annularLocalCoreMap4D (belt i) q.1)
            (annularLocalCoreMap4D (att' j) q.2)
            (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ i j, annularSphereAlgInter orient (belt i) (att' j) (hfin' i j) =
          if j = a then -(annularSphereAlgInter orient (belt i) (att j) (hfin i j))
          else annularSphereAlgInter orient (belt i) (att j) (hfin i j))
```

### BKKPR20_Step2_DentRadiusObstruction4D.lean


```lean
theorem no_dent_beltExpand_radius_claim_4d :
    ¬ ∃ Φ : SmoothAmbientIsotopy4D beltEucDom,
      (∀ t (x : Euc4), ((99 / 64 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∨ Real.pi / 4 < |x 3|) →
        Φ.toAmbient.homeo t x = x) ∧
      (∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
        Φ.toAmbient.homeo 1 (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) =
          WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1,
            (3 / 2 : ℝ) * capRayMap u 2, 0])
```

```lean
theorem exists_dent_beltExpand_cap_radius_seven_fourths_4d :
    ∃ Φ : SmoothAmbientIsotopy4D beltEucDom,
      (∀ t (x : Euc4), ((7 / 4 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∨ Real.pi / 4 < |x 3|) →
        Φ.toAmbient.homeo t x = x) ∧
      (∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
        Φ.toAmbient.homeo 1 (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) =
          WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1,
            (3 / 2 : ℝ) * capRayMap u 2, 0])
```


## Continuation 1 — exact central theorem statements


### BKKPR20_Step2_NeckMiddleV2_4D.lean

```lean
lemma exists_single_slide_mid_map_v2_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    (att_a att_b2 : AnnularCInfFramedSphere M ∅)
    (ha_inj : Function.Injective att_a.framing) (ha_reg : att_a.IsRegular)
    (hb_inj : Function.Injective att_b2.framing) (hb_reg : att_b2.IsRegular)
    (hdisj_ab : Disjoint (Set.range att_a.core) (Set.range att_b2.framing))
    {U_blk Z_other : Set M} (hU_open : IsOpen U_blk) (hU_path : IsPathConnected U_blk)
    (ha_U : Set.range att_a.core ⊆ U_blk) (hb_U : Set.range att_b2.framing ⊆ U_blk)
    (hZ_cl : IsClosed Z_other) (hZ_tr : IsSmooth2DTrace Z_other)
    (hZ_disj_a : Disjoint (Set.range att_a.core) Z_other)
    (hZ_disj_b : Disjoint (Set.range att_b2.framing) Z_other)
    {m : ℕ} (T : Fin m → AnnularCInfFramedSphere M ∅)
    (hT_fin_a : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a.core p.2}.Finite)
    (hT_tr_a : ∀ (i : Fin m) (x y : SphereS2), (T i).core x = att_a.core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_a y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hT_fin_b : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2}.Finite)
    (hT_tr_b : ∀ (i : Fin m) (x y : SphereS2), (T i).core x = att_b2.core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_b2 y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hsouth_b : ∀ (i : Fin m) (x y : SphereS2), (T i).core x = att_b2.core y → y.1 2 < -(7 / 8 : ℝ))
    (pos : Bool) :
    ∃ (Ψ_12 : ManifoldSmoothIsotopy4D M) (K_12 : Set M)
      (cT_b2' : ℝ) (Φ_3 : SmoothAmbientIsotopy4D beltEucDom)
      (ρ_a : ℝ) (att_a' : AnnularCInfFramedSphere M ∅)
      (hρ_a_pos : 0 < ρ_a) (hρ_a_le : 2 * ρ_a ≤ 1),
      IsCompact K_12 ∧ K_12 ⊆ U_blk ∧ Disjoint K_12 Z_other ∧
      0 < cT_b2' ∧ 4 * cT_b2' ≤ 1 ∧
      Disjoint K_12 (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})) ∧
      (∀ t p, p ∉ K_12 → Ψ_12.toGlobal.homeo t p = p) ∧
      (∀ t (x : Euc4), ((7 / 4 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∨ Real.pi / 4 < |x 3|) →
        Φ_3.toAmbient.homeo t x = x) ∧
      Function.Injective att_a'.framing ∧ att_a'.IsRegular ∧
      Set.range att_a'.framing ⊆ U_blk ∧
      Disjoint (Set.range att_a'.framing) Z_other ∧
      Disjoint (Set.range att_a'.framing) (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})) ∧
      (∀ (θ : SphereS2) (v : ClosedD2),
        let p₀ := att_a.framing (θ, ⟨ρ_a • v.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_a_pos]
          nlinarith [mem_closedBall_zero_iff.mp v.2, hρ_a_le])⟩)
        let p₂ := Ψ_12.toGlobal.homeo 1 p₀
        p₂ ∉ att_b2.framing '' (Set.univ ×ˢ {w : ClosedD2 | ‖w.1‖ ≤ cT_b2'}) ∧
        ((att_a'.framing (θ, v) = p₂ ∧
            ∀ (x : Euc4), x ∈ beltAnnDom → x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 → |x 3| ≤ Real.pi / 4 →
              let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
              p₂ ≠ att_b2.extMap (‖Y‖⁻¹ • Y, (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)])) ∨
         (∃ x ∈ beltAnnDom, Φ_3.toAmbient.homeo 1 x ∈ beltAnnDom ∧
            let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
            let y := Φ_3.toAmbient.homeo 1 x
            let Y' : Euc 3 := WithLp.toLp 2 ![y 0, y 1, y 2]
            p₂ = att_b2.extMap (‖Y‖⁻¹ • Y, (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]) ∧
            att_a'.framing (θ, v) =
              att_b2.extMap (‖Y'‖⁻¹ • Y', (2 * cT_b2' * ‖Y'‖) • WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)])))) ∧
      (∀ i : Fin m,
        ∃ hfin' : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2}.Finite,
          (∀ x y : SphereS2, (T i).core x = att_a'.core y →
            manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_a' y)
              (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
          annularSphereAlgInter orient (T i) att_a' hfin' =
            annularSphereAlgInter orient (T i) att_a (hT_fin_a i) +
              (if pos then (1 : ℤ) else -1) * annularSphereAlgInter orient (T i) att_b2 (hT_fin_b i))
```

### BKKPR20_Step2_NeckUpperV2_5D.lean

```lean
theorem exists_single_annular_handle_slide_upperHalf_v2_5d
    {W_hi M_mid M₁ κ : Type}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    [DecidableEq κ]
    (orient : SmoothOrientation4D M_mid)
    (a b : κ) (hab : a ≠ b) (pos : Bool)
    (K_other : Finset κ) (ha_other : a ∉ K_other) (hb_other : b ∉ K_other)
    {U_blk : Set M_mid} (hU_open : IsOpen U_blk) (hU_path : IsPathConnected U_blk)
    (hU_contains : ∀ k ∈ insert a (insert b K_other), Set.range (H.hiTube k) ⊆ U_blk)
    (hU_disj : ∀ k : κ, k ∉ insert a (insert b K_other) → Disjoint U_blk (Set.range (H.hiTube k)))
    (att : ∀ k ∈ insert a (insert b K_other), AnnularCInfFramedSphere M_mid ∅)
    (cT : κ → ℝ)
    (hcT_pos : ∀ k ∈ insert a (insert b K_other), 0 < cT k)
    (hcT_le : ∀ k ∈ insert a (insert b K_other), 2 * cT k ≤ 1)
    (hatt_inj : ∀ k (hk : k ∈ insert a (insert b K_other)), Function.Injective (att k hk).framing)
    (hatt_reg : ∀ k (hk : k ∈ insert a (insert b K_other)), (att k hk).IsRegular)
    (hatt_tube : ∀ k (hk : k ∈ insert a (insert b K_other)) (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H.hiTube k (θ, w) = (att k hk).framing (θ, ⟨cT k • w.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos k hk)]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.2) (hcT_pos k hk).le).trans
          (by linarith [hcT_le k hk]))⟩))
    {m : ℕ} (T : Fin m → AnnularCInfFramedSphere M_mid ∅)
    (hT_fin_a : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 = (att a (Finset.mem_insert_self _ _)).core p.2}.Finite)
    (hT_tr_a : ∀ (i : Fin m) (x y : SphereS2), (T i).core x = (att a (Finset.mem_insert_self _ _)).core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x)
        (annularLocalCoreMap4D (att a (Finset.mem_insert_self _ _)) y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hT_fin_b : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 =
      (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).core p.2}.Finite)
    (hT_tr_b : ∀ (i : Fin m) (x y : SphereS2), (T i).core x =
      (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x)
        (annularLocalCoreMap4D (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    {s₀ : ℝ} (hs₀_lo : (1 / 2 : ℝ) ≤ s₀) (hs₀_hi : s₀ < 1) :
    ∃ (H' : RegularUpper3Half5D W_hi M_mid M₁ κ)
      (att_a' : AnnularCInfFramedSphere M_mid ∅)
      (cT' : κ → ℝ)
      (hcT' : ∀ k ∈ insert a (insert b K_other), 0 < cT' k ∧ 2 * cT' k ≤ 1),
      H'.hi.botEmb = H.hi.botEmb ∧
      H'.hi_r₀ = H.hi_r₀ ∧
      (∀ k : κ, k ∉ insert a (insert b K_other) →
        H'.hiBelt3 k = H.hiBelt3 k) ∧
      (∀ k : κ, k ∉ insert a (insert b K_other) →
        H'.hiTube k = H.hiTube k ∧ H'.hi.H3 k = H.hi.H3 k ∧
        ∀ q : ModelH3, ((H'.hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1) ∧
      (∀ (m₁ : M₁) (s : unitInterval), s₀ ≤ s.1 →
        (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ (m₁ : M₁),
        (∀ k ∈ insert a (insert b K_other), (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H.hi.H3 k) →
        (∀ m ∈ U_blk, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁, 0)).1) →
        (∀ s : unitInterval, (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
        (∀ k ∈ insert a (insert b K_other), (H'.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H'.hi.H3 k)) ∧
      Function.Injective att_a'.framing ∧ att_a'.IsRegular ∧
      (∀ k ∈ insert a (insert b K_other), Set.range (H'.hiTube k) ⊆ U_blk) ∧
      (∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube a (θ, w) = att_a'.framing (θ, ⟨cT' a • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT' a (Finset.mem_insert_self _ _)).1]
          exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.2) (hcT' a (Finset.mem_insert_self _ _)).1.le).trans
            (by linarith [(hcT' a (Finset.mem_insert_self _ _)).2]))⟩)) ∧
      (∀ k (hk : k ∈ insert b K_other) (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube k (θ, w) = (att k (Finset.mem_insert_of_mem hk)).framing (θ, ⟨cT' k • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT' k (Finset.mem_insert_of_mem hk)).1]
          exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.2) (hcT' k (Finset.mem_insert_of_mem hk)).1.le).trans
            (by linarith [(hcT' k (Finset.mem_insert_of_mem hk)).2]))⟩)) ∧
      (∀ i : Fin m,
        ∃ hfin' : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2}.Finite,
          (∀ x y : SphereS2, (T i).core x = att_a'.core y →
            manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_a' y)
              (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
          annularSphereAlgInter orient (T i) att_a' hfin' =
            annularSphereAlgInter orient (T i) (att a (Finset.mem_insert_self _ _)) (hT_fin_a i) +
              (if pos then (1 : ℤ) else -1) *
                annularSphereAlgInter orient (T i)
                  (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) (hT_fin_b i))
```

### BKKPR20_Step2_PreparedProductReduction5D.lean

```lean
def Step2RealizeControlledPreparedProduct5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (Wctrl : ProperControlMapWitness
      (singleEndProperHCobordismOfCapped hU D eU) δ)
    {M_mid : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    {c₂ c₃ : ℕ → ℕ}
    (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid
      (⟨U, hU⟩ : TopologicalSpace.Opens P)
      (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n)))
    (ctrl : Regular23SlabControl5D Wctrl R)
    (C_path : ℝ) (hC_path : 0 ≤ C_path)
    (hPaths : HasControlledPaths (regular23UpperMiddleRadius (Wctrl := Wctrl) R) C_path)
    (orient : SmoothOrientation4D M_mid)
    (belt : (Σ n : ℕ, Fin (c₂ n)) → AnnularCInfFramedSphere M_mid ∅)
    (att : (Σ n : ℕ, Fin (c₃ n)) → AnnularCInfFramedSphere M_mid ∅)
    (hlo : ∀ i (u : Metric.closedBall (0 : Euc 2) 2) (θ : SphereS2),
      R.loTube i (u, θ) = (belt i).framing (θ, step2HalfDisk u))
    (hhi : ∀ j (θ : SphereS2) (v : Metric.closedBall (0 : Euc 2) 2),
      R.hiTube j (θ, v) = (att j).framing (θ, step2HalfDisk v))
    (hbelt_inj : ∀ i, Function.Injective (belt i).framing)
    (hatt_inj : ∀ j, Function.Injective (att j).framing)
    (hbelt_reg : ∀ i, (belt i).IsRegular)
    (hatt_reg : ∀ j, (att j).IsRegular)
    (hfin : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2}.Finite)
    (htrans : ∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att j).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (belt i) q.1)
        (annularSphereLocalCoreMap4D (att j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (D_bin : ℕ) (hD_pos : 0 < D_bin)
    (S_mat : SpreadOneIso (rebinRank D_bin c₂) (rebinRank D_bin c₃))
    (U₃ : BlockElementaryG (rebinRank D_bin c₃))
    (V₂ : BlockElementaryF (rebinRank D_bin c₂))
    (hmat : ∀ x y, pairingMatrixEntry S_mat.equiv.toLinearMap x y =
      annularAlgInter orient (belt (rebinSigmaEquiv D_bin hD_pos c₂ x))
        (att (rebinSigmaEquiv D_bin hD_pos c₃ y))
        (hfin _ _)),
    ∃ (R_final : Regular23HandleCobordism5D (CappedCylinder U) P M_mid
      (⟨U, hU⟩ : TopologicalSpace.Opens P)
      (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n)))
      (ctrl_final : Regular23SlabControl5D Wctrl R_final)
      (belt_final : (Σ n : ℕ, Fin (c₂ n)) → AnnularCInfFramedSphere M_mid ∅)
      (att_final : (Σ n : ℕ, Fin (c₃ n)) → AnnularCInfFramedSphere M_mid ∅)
      (cS : (Σ n : ℕ, Fin (c₂ n)) → ℝ)
      (hcS_pos : ∀ i, 0 < cS i) (hcS_le : ∀ i, cS i ≤ 1 / 2)
      (cT : (Σ n : ℕ, Fin (c₃ n)) → ℝ)
      (hcT_pos : ∀ j, 0 < cT j) (hcT_le : ∀ j, cT j ≤ 1 / 2),
      (∀ (i : Σ n : ℕ, Fin (c₂ n)) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
        R_final.loTube i (u, θ) = (belt_final i).framing (θ, ⟨cS i • u.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
          have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
          nlinarith only [hu, hcS_pos i, hcS_le i]⟩)) ∧
      (∀ (j : Σ n : ℕ, Fin (c₃ n)) (θ : unitSphere 3) (v : Metric.closedBall (0 : Euc 2) 2),
        R_final.hiTube j (θ, v) = (att_final j).framing (θ, ⟨cT j • v.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
          have hv : ‖v.1‖ ≤ 2 := mem_closedBall_zero_iff.mp v.2
          nlinarith only [hv, hcT_pos j, hcT_le j]⟩)) ∧
      (∀ i, (belt_final i).IsRegular) ∧
      (∀ j, (att_final j).IsRegular) ∧
      ∃ (hfin_final : ∀ i j, {q : SphereS2 × SphereS2 |
          (belt_final i).core q.1 = (att_final j).core q.2}.Finite),
        (∀ i j (q : SphereS2 × SphereS2),
          (belt_final i).core q.1 = (att_final j).core q.2 →
          manifoldTransverseSign4D orient
            (annularSphereLocalCoreMap4D (belt_final i) q.1)
            (annularSphereLocalCoreMap4D (att_final j) q.2)
            (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        ∀ x y, annularAlgInter orient
          (belt_final (rebinSigmaEquiv D_bin hD_pos c₂ x))
          (att_final (rebinSigmaEquiv D_bin hD_pos c₃ y))
          (hfin_final _ _) =
          pairingMatrixEntry (U₃.toLinearEquiv.toLinearMap.comp
              (S_mat.equiv.toLinearMap.comp V₂.toLinearEquiv.toLinearMap)) x y
```
