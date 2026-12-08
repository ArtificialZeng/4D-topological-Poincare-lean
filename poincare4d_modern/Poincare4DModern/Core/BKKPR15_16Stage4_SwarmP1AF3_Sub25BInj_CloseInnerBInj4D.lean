import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_01_OuterSlabAndStage0IO4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_02B_InnerHalfBBElim4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_03A_ParCopyPersistence4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_03B_GlobalFreshSepObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04A_SmoothSliceObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04B_GlobalBBridge2Cycle4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_05_Fig16_12PushDownModel4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_06_PositiveGenusJointBody4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_07B_ControlledSelfBBTransfer4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08D_BothSidesReservedDonorCaps4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_34_CaseAConditionalRound1Closure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_37_LiteralBodySelectedLimit4D

/-!
# Sub25BInj Master Closure: Inner-Half B-Cap Separation, Case-B Elimination & Global Obstructions

Unifies Modules `01`, `02A`, `02B`, `03A`, `03B` and plugs directly into compiled `CaseASep_01`,
`CdxUltra25_27`, `CdxUltra25_33`, `CdxUltra25_34`, and `CdxUltra25_37`:

## Positive Case-B Elimination Pipelines (Plugging into `CdxUltra25_27` + `CdxUltra25_33/34/37`)
1. **Direct Inner-Half + Outer-B-Slab Pipeline (`Sub25BInj_01`)**:
   - `sub25BInj_caseA_literal_body_limitClear_of_inner_B_cores`
   - `sub25BInj_caseA_literal_body_closedLoc_of_inner_B_cores`
2. **Inner-Half `M_B1` Thin-Pushoff Pipeline (`Sub25BInj_01` + `CaseASep_03B`)**:
   - `sub25BInj_fresh_caseA_literal_body_of_inner_MB1`: strictly weakens `CaseASep_03B` to pure
     inner-half `{‖u‖ < 1/2}` `M_B1` injectivity and `M_B1`/`M_A1` disjointness, with zero
     hypotheses on original `sep.C_parB`, plugging into both `CdxUltra25_37` and `CdxUltra25_33`.
3. **Arbitrary-Immersed-`M_B1` Inner-Half Whitney B-B Elimination Pipeline (`Sub25BInj_02A` + `02B`)**:
   - `sub25BInj_fresh_caseA_literal_body_of_cleanBBWhitney`: given ANY `sep` (no embeddedness
     assumed on `sep.M_B1` or `sep.M_A1`!) and `D : Sub25BInjCleanBBWhitneyData sep`, produces a
     fresh `sep'` (zero radius loss, `{1/2 ≤ ‖p.1‖}` fixed verbatim), Case-A-only `(G, Sel)`
     eliminating Case B completely, and literal positive-genus `Nonempty (Extra05ESub25BodyData G)`
     under either `cdxUltra25_selectedLimitClear Sel` (`CdxUltra25_37`) or
     `V0Stage1ClosedLocalFillClear S1` (`CdxUltra25_33`).
   - `sub25BInj_round1_of_cleanBBWhitney_closedLoc_children`: plugs `Sub25BInj_02B` directly into
     `CdxUltra25_34.cdxUltra25_round1_of_initial_B_cores_closedLoc_children` to deliver literal
     frozen `V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1`!

## Honest Topological Boundary & BKKPR Ch. 16 Prop. 16.2 Classification (`Sub25BInj_03A..06`)
4. `sub25BInj_global_obstruction_dichotomy_summary`: certifies (a) transverse inner-half self-hit
   persistence across all small parallel copies (`sub24_parCap0` does not unconditionally satisfy
   `hIn`), (b) global wall-separated crossing-slab and single-cap self-plumbing obstructions
   blocking EVERY fresh `sep'` in `M \ Z_open`, and (c) a concrete smooth non-vacuity witness in
   `Euc4 \ Z_open`.
5. **Smooth-Slice Obstruction (`Sub25BInj_04A`)**: `sub25BInj_selectedCaseA_yields_smoothEmbedded_meridian_disc`,
   `sub25BInj_no_reselectedCaseA_of_whitneyCompl_smoothSlice`, and
   `sub25BInj_refute_active_caseA_targets_of_smoothSliceObstruction` — closes the `π₁ = 1, μ = 0`,
   topologically-slice gap (`W = B⁴ ∪_{Wh^+(T_{2,3}), 0} h²`) where wall-crossing/self-plumbing
   certificates do not apply.
6. **Exact `b_B`-Bridge 2-Cycle V2-vs-V3 Seam (`Sub25BInj_04B`)**: `sub25BInj_parBBridgePos_disj_V2_barriers`
   proves the positive-offset bridge `t ∈ (0, 1]` (containing `∂(S2.GB k j)` at `w₁ = -8 α`) clears
   ALL V2 exact-dual barriers (`exactNeckAndSlab`, `v0ModelArchedCrescent`, `W2.M_B.core`) and ONLY
   hits frozen V3's `hGA/hGB_openBody_clear_bB`, while `sub25BInj_v3_no_otherBranch_links_closedBCycle`
   generalizes `OutCor_03` to arbitrary global genus-`g` Stage-2 surfaces.
7. **BKKPR Fig. 16.12 Push-Down Model & Relative-Whitney Adapter (`Sub25BInj_05`)**:
   outer shifted Clifford tori `T(R₁, R₂)` (disjoint from all 5 V3 model barriers, unique intersection
   with `ModelWhitneyQuarter`), zero-radius-loss 3-link Fig. 16.12 star & parallel-copy top-cap
   diameter budgets (`η_body` / `η_r1`), and `sub25BInj_round1_of_relativeWhitney_closedLoc_children`.
8. **Positive-Genus Same-`Body` Joint `ChildA + ChildB` Coexistence (`Sub25BInj_06`)**:
   `sub25BInj_positive_genus_joint_ChildA_ChildB_sameBody` &
   `sub25BInj_physical_mixed_hit_positive_genus_joint_body` realize reserved `ChildA` corridor +
   `ChildB` dual sphere, radial-tapered exit, regular departure, and narrow base turn on ONE concrete
   positive-genus `D : CdxUltra25SelectedWideBodyData Sel'`.
9. **Controlled-Diameter Stage-1-Avoiding B–B Transfer (`Sub25BInj_07A` + `07B`)**:
   `sub25BInj_controlled_distinct_hit_to_retained_pole` (`x ≠ y`, exact `extra05E_r1BodyRadius η_fill`,
   all non-receiving Stage-1 shells avoided) and `sub25BInj_controlled_self_hit_to_retained_pole` +
   `sub25BInj_self_hit_must_cross_own_stage1_frontier` (`x = y`, sharp topological distinction).
10. **Both-Sides Frozen-V3 Stage-2 Top Caps on Thinned Reserved Donors (`Sub25BInj_08A..08D`)**:
    `sub25BInj_exists_reservedDonor_topCaps_bothSides_v3` &
    `sub25BInj_adaptive_actual_selected_hit_transfers_with_v3_topCaps` equip EVERY normal-thinned
    reserved Prop. 16.2 donor `F p = (T p).torusMap ∘ torusNormalScale (1/2)` of `CdxUltra25B_85`
    with BOTH literal frozen-V3 Stage-2 top caps (`CA_ext p, CB_ext p`) discharging all 9 frozen
    `V0Round1WitnessV3` top-cap clauses + Stage-1 avoidance with zero radius loss.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section MasterClosureWiring

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- **Inner-Half + Outer-B-Slab Entry into `CdxUltra25_27` + `CdxUltra25_37`**:
Eliminates Case B completely and yields literal positive-genus `Extra05ESub25BodyData G` under
`cdxUltra25_selectedLimitClear Sel`. -/
theorem sub25BInj_caseA_literal_body_limitClear_of_inner_B_cores
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hIn : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (extra05E_sub25_initCap sep x).disc.core u =
        (extra05E_sub25_initCap sep y).disc.core v → (x, u) = (y, v))
    (hAvoid : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2),
      x.2.1.isRight = true → ‖(u : Euc 2)‖ < 1 / 2 →
      (extra05E_sub25_initCap sep x).disc.core u ∉ sub25BInjOuterBSlabUnion Qv) :
    ∃ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (extra05E_sub25_initCap sep) P.orient
        (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep),
      ∃ Sel : Extra05EPunctureSelection G,
        (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) ∧
        (cdxUltra25_selectedLimitClear Sel → Nonempty (Extra05ESub25BodyData G)) := by
  have hB_core := sub25BInj_initB_core_inj_of_inner_and_outerBSlab sep
    hFull.cornerChart_imgBall_pairwise_disjoint hIn hAvoid
  obtain ⟨G, Sel, hSel⟩ := cdxUltra25_exists_generic_caseA_of_initial_B_cores hFull hB_core
  have hCaseA (p : S2BPuncIdx Sel) : (Sel.partner p.1 p.2).1.2.1.isRight = false := hSel p.1 p.2
  exact ⟨G, Sel, hCaseA, fun hGuard =>
    cdxUltra25_fingerShellBodies_of_caseA_limitClear hFull hCr hClear hExt G Sel hGuard hCaseA⟩

/-- **Inner-Half + Outer-B-Slab Entry into `CdxUltra25_27` + `CdxUltra25_33` (Closed-Local-Fill)**:
Eliminates Case B completely and unconditionally yields literal positive-genus
`Nonempty (Extra05ESub25BodyData G)` under `V0Stage1ClosedLocalFillClear S1`. -/
theorem sub25BInj_caseA_literal_body_closedLoc_of_inner_B_cores
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hClosed : V0Stage1ClosedLocalFillClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hIn : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (extra05E_sub25_initCap sep x).disc.core u =
        (extra05E_sub25_initCap sep y).disc.core v → (x, u) = (y, v))
    (hAvoid : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2),
      x.2.1.isRight = true → ‖(u : Euc 2)‖ < 1 / 2 →
      (extra05E_sub25_initCap sep x).disc.core u ∉ sub25BInjOuterBSlabUnion Qv) :
    ∃ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (extra05E_sub25_initCap sep) P.orient
        (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep),
      ∃ Sel : Extra05EPunctureSelection G,
        (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) ∧
        Nonempty (Extra05ESub25BodyData G) :=
  cdxUltra25_exists_literal_body_of_initial_B_cores_closedLoc hFull probe hClear hClosed
    (sub25BInj_initB_core_inj_of_inner_and_outerBSlab sep
      hFull.cornerChart_imgBall_pairwise_disjoint hIn hAvoid)

/-- **Inner-Half `M_B1` Thin-Pushoff Entry into `CdxUltra25_27` + `CdxUltra25_33` / `37`**:
Replaces `sep.C_parB` via `thinHalfCollar_v5` using ONLY inner-half (`‖u‖ < 1/2`) `M_B1`
injectivity and `M_B1`/`M_A1` disjointness (ZERO hypotheses on original `sep.C_parB`), eliminating
Case B completely and producing literal positive-genus `Extra05ESub25BodyData G`. -/
theorem sub25BInj_fresh_caseA_literal_body_of_inner_MB1
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hMB1_in : ∀ k l (u v : ClosedD2),
      ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v))
    (hMB1_disj_MA1_in : ∀ k m (u v : ClosedD2),
      ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ≠ (sep.M_A1 m).disc.core v)
    (hMB1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}))
    (hMA1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_A1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖})) :
    ∃ sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
      ∃ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep'.hG_eq))
          (extra05E_sub25_initCap sep') P.orient
          (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep'),
        ∃ Sel : Extra05EPunctureSelection G,
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) ∧
          (cdxUltra25_selectedLimitClear Sel → Nonempty (Extra05ESub25BodyData G)) ∧
          (V0Stage1ClosedLocalFillClear S1 → Nonempty (Extra05ESub25BodyData G)) := by
  obtain ⟨sep', _, hB_core⟩ := sub25BInj_exists_embedded_B_sep_of_inner_MB1 sep hFull hClear
    hMB1_in hMB1_disj_MA1_in hMB1_inner_outerB hMA1_inner_outerB
  obtain ⟨G, Sel, hSel⟩ := cdxUltra25_exists_generic_caseA_of_initial_B_cores hFull hB_core
  have hCaseA (p : S2BPuncIdx Sel) : (Sel.partner p.1 p.2).1.2.1.isRight = false := hSel p.1 p.2
  exact ⟨sep', G, Sel, hCaseA,
    fun hGuard => cdxUltra25_fingerShellBodies_of_caseA_limitClear hFull hCr hClear hExt G Sel hGuard hCaseA,
    fun hClosed => cdxUltra25_fingerShellBodies_of_caseA_closedLoc hFull hCr hClear hExt hClosed G Sel hCaseA⟩

/-- **Crown Endpoint for Arbitrary Immersed `sep.M_B1`: Inner-Half B-B Whitney Elimination →
Complete Case-B Elimination & Literal Positive-Genus `Extra05ESub25BodyData G`**:
Requires **ZERO** embeddedness or disjointness hypotheses on `sep.M_B1` or `sep.M_A1` and incurs
**ZERO** control-radius loss! -/
theorem sub25BInj_fresh_caseA_literal_body_of_cleanBBWhitney
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (D : Sub25BInjCleanBBWhitneyData sep) :
    ∃ sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
      ∃ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep'.hG_eq))
          (extra05E_sub25_initCap sep') P.orient
          (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep'),
        ∃ Sel : Extra05EPunctureSelection G,
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) ∧
          (cdxUltra25_selectedLimitClear Sel → Nonempty (Extra05ESub25BodyData G)) ∧
          (V0Stage1ClosedLocalFillClear S1 → Nonempty (Extra05ESub25BodyData G)) := by
  obtain ⟨sep', _, hB_core⟩ := sub25BInj_exists_fresh_sep_of_cleanBBWhitney sep hFull D
  obtain ⟨G, Sel, hSel⟩ := cdxUltra25_exists_generic_caseA_of_initial_B_cores hFull hB_core
  have hCaseA (p : S2BPuncIdx Sel) : (Sel.partner p.1 p.2).1.2.1.isRight = false := hSel p.1 p.2
  exact ⟨sep', G, Sel, hCaseA,
    fun hGuard => cdxUltra25_fingerShellBodies_of_caseA_limitClear hFull hCr hClear hExt G Sel hGuard hCaseA,
    fun hClosed => cdxUltra25_fingerShellBodies_of_caseA_closedLoc hFull hCr hClear hExt hClosed G Sel hCaseA⟩

/-- **Direct Bridge into Literal Frozen `V0Round1WitnessV3` (`CdxUltra25_34`)**:
From `Sub25BInjCleanBBWhitneyData sep` (with arbitrary immersed `sep.M_B1`/`sep.M_A1`),
`V0Stage1ClosedLocalFillClear S1`, and child-cap factories, delivers a literal frozen
`V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1`! -/
theorem sub25BInj_round1_of_cleanBBWhitney_closedLoc_children
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hClosed : V0Stage1ClosedLocalFillClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (D : Sub25BInjCleanBBWhitneyData sep)
    (hChildA : Extra05ESub25_ChildACapFactory)
    (hChildB : Extra05ESub25_ChildBCapFactory) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨sep', _, hB_core⟩ := sub25BInj_exists_fresh_sep_of_cleanBBWhitney sep hFull D
  exact cdxUltra25_round1_of_initial_B_cores_closedLoc_children (sep := sep') hFull probe
    hε hεA hClear hClosed hB_core hChildA hChildB

end MasterClosureWiring

section ObstructionSummary

/-- **Combined Honest Global Obstruction & Persistence Summary**:
Documents why unconditional fresh B-core separation cannot be derived from Stage-0 parallel copies
or arbitrary `sep` without clean inner-half embeddedness or Whitney-elimination hypotheses:
1. Any transverse inner-half self-intersection of a base cap `C` persists across ALL sufficiently
   small parallel copies (both self-hits and cross-hits inside `{‖v‖ < 1/2}`),
2. Global wall-separated crossing-slab certificates (`Sub25BInjGlobalWallCrossingCert`) and global
   self-plumbing covering certificates (`Sub25BInjGlobalSelfPlumbingCert`) block EVERY fresh `sep'`
   in `M \ Z_open` (no `G.sub` or diameter confinement),
3. The global wall-separated crossing obstruction is realized non-vacuously by concrete smooth
   embedded caps in `Euc4 \ Z_open`. -/
theorem sub25BInj_global_obstruction_dichotomy_summary
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    (∀ {K₀ : Set M} {b : FramedDiskBoundary M K₀} (C : SmoothCap4D b)
      {u₁ u₂ : ClosedD2}, u₁ ≠ u₂ → ‖(u₁ : Euc 2)‖ < 1 / 2 → ‖(u₂ : Euc 2)‖ < 1 / 2 →
      C.disc.core u₁ = C.disc.core u₂ →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u₁.1 u₂.1 →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
        ∀ (sgn : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
          |o| < δ → ∃ v₁ v₂ : ClosedD2,
            v₁ ≠ v₂ ∧ ‖(v₁ : Euc 2)‖ < 1 / 2 ∧ ‖(v₂ : Euc 2)‖ < 1 / 2 ∧
            (C.swarmParSubCap sgn ho hρ0 hρ).disc.core v₁ =
              (C.swarmParSubCap sgn ho hρ0 hρ).disc.core v₂) ∧
    (∀ {kx ky : Qv.Q.S.κ}
      {jx : Fin (S1.T kx).stage.toThickened.genus}
      {jy : Fin (S1.T ky).stage.toThickened.genus},
      (⟨kx, jx⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) ≠ ⟨ky, jy⟩ →
      Sub25BInjGlobalWallCrossingCert
        ((S1.T kx).stage.toThickened.basisB jx)
        ((S1.T ky).stage.toThickened.basisB jy)
        (extra05E_sub25_Zopen Qv S1) →
      ∀ (sep' : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1),
        S1.isParTorus kx (jx.cast (sep'.hG_eq kx)) →
        S1.isParTorus ky (jy.cast (sep'.hG_eq ky)) →
        ¬ (∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep'.hG_eq) (u v : ClosedD2),
          x.2.1.isRight = true → y.2.1.isRight = true →
          (extra05E_sub25_initCap sep' x).disc.core u =
            (extra05E_sub25_initCap sep' y).disc.core v → (x, u) = (y, v))) ∧
    (∀ {kx : Qv.Q.S.κ} {jx : Fin (S1.T kx).stage.toThickened.genus},
      Sub25BInjGlobalSelfPlumbingCert
        ((S1.T kx).stage.toThickened.basisB jx) (extra05E_sub25_Zopen Qv S1) →
      ∀ (sep' : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1),
        S1.isParTorus kx (jx.cast (sep'.hG_eq kx)) →
        ¬ (∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep'.hG_eq) (u v : ClosedD2),
          x.2.1.isRight = true → y.2.1.isRight = true →
          (extra05E_sub25_initCap sep' x).disc.core u =
            (extra05E_sub25_initCap sep' y).disc.core v → (x, u) = (y, v))) ∧
    (∃ (b₀ b₁ : FramedDiskBoundary Euc4 ∅) (Z_open : Set Euc4)
      (C₀ : SmoothCap4D b₀) (C₁ : SmoothCap4D b₁),
      IsClosed Z_open ∧
      Set.range b₀.map ⊆ Z_open ∧ Set.range b₁.map ⊆ Z_open ∧
      Disjoint (Set.range b₀.map) (Set.range b₁.map) ∧
      (∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C₀.disc.core u ∉ Z_open) ∧
      (∀ v : ClosedD2, (v : Euc 2) ∈ OpenD2 → C₁.disc.core v ∉ Z_open) ∧
      ∀ (C₀' : SmoothCap4D b₀) (C₁' : SmoothCap4D b₁),
        (∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C₀'.disc.core u ∉ Z_open) →
        (∀ v : ClosedD2, (v : Euc 2) ∈ OpenD2 → C₁'.disc.core v ∉ Z_open) →
        ∃ u v : ClosedD2, C₀'.disc.core u = C₁'.disc.core v) :=
  by
    refine ⟨?_, ?_, ?_, sub25BInj_concrete_global_wallCrossing_obstruction⟩
    · intro _ _ C _ _ hne hu₁ hu₂ hEq hTr
      exact sub25BInj_parSubCap_self_hit_of_transverse_self C hne hu₁ hu₂ hEq hTr
    · intro _ _ _ _ hxy H sep' hpx hpy
      exact sub25BInj_no_fresh_sep_of_globalWallCrossing hxy H sep' hpx hpy
    · intro _ _ H sep' hpx
      exact sub25BInj_no_fresh_sep_of_globalSelfPlumbing H sep' hpx

end ObstructionSummary

section Prop162MasterSummary

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- **Unified BKKPR Ch. 16 Prop. 16.2 Master Classification & Positive-Genus Summary**:
Packages in one theorem:
1. Smooth-slice obstruction refutation of `∃ sep, CdxUltra25BSelectedCaseA sep` from a single
   `Sub25BInjSmoothSliceObstructionCert` inside `M \ stage3WhitneyObstacle P Qv.Q.S.F'`,
2. Exact V2-vs-V3 `b_B`-bridge seam separation (`sub25BInj_parBBridgePos_disj_V2_barriers`),
3. Outer shifted Clifford torus `T(R₁, R₂)` parallel-`Σ_l` bank disjointness from all 5 V3 barriers,
4. Zero-radius-loss BKKPR Fig. 16.12 3-link star diameter budget (`extra05E_r1BodyRadius η_fill`),
5. Upgraded `CdxAstra25RelativeWhitneyData → V0Round1WitnessV3` closure bridge! -/
theorem sub25BInj_prop162_classification_and_fig1612_master
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hClosed : V0Stage1ClosedLocalFillClear S1) :
    (∀ {kx : Qv.Q.S.κ} {jx : Fin (S1.T kx).stage.toThickened.genus},
      Sub25BInjSmoothSliceObstructionCert ((S1.T kx).stage.toThickened.basisB jx)
        (stage3WhitneyObstacle P Qv.Q.S.F') →
      (∀ hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g,
        S1.isParTorus kx (jx.cast (hG_eq kx))) →
      ¬ (∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
        CdxUltra25BSelectedCaseA sep)) ∧
    (∀ {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
      (W2 : V0Round1WitnessV2 η_fill Qv hLift S1 S2) (l : Qv.Q.S.κ) {α : ℝ}
      (hα0 : 0 < α) (hα : α ≤ 1 / 16),
      Disjoint (sub25BInjParBBridgePos Qv l (by rw [abs_of_pos hα0]; exact hα))
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ∪
         ((Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelArchedCrescent) ∪
         Set.range (W2.M_B l).disc.core)) ∧
    (∀ (l : Qv.Q.S.κ) {R₁ R₂ : ℝ},
      1 + 1 / 32 < R₁ → R₁ ≤ 5 / 4 → 1 + 1 / 32 < R₂ → R₂ ≤ 5 / 4 →
      HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill))
        (sub25BInjLiftedOuterCliffordTorus Qv l R₁ R₂) ∧
      Disjoint (sub25BInjLiftedOuterCliffordTorus Qv l R₁ R₂)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capAIdx Qv l)).map ∪
         SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ∪
         ((Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelArchedCrescent))) ∧
    (∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
      CdxAstra25RelativeWhitneyData sep →
      Extra05ESub25_ChildACapFactory →
      Extra05ESub25_ChildBCapFactory →
      ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
        Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ H hpar
    exact sub25BInj_no_reselectedCaseA_of_whitneyCompl_smoothSlice H hpar
  · intro _ W2 l _ hα0 hα
    exact sub25BInj_parBBridgePos_disj_V2_barriers W2 l hα0 hα
  · intro l _ _ h1 h2 h3 h4
    obtain ⟨_, hSm, hDisj, _⟩ := sub25BInj_liftedOuterCliffordTorus_props Qv hLift l h1 h2 h3 h4
    exact ⟨hSm, hDisj⟩
  · intro sep D hChildA hChildB
    exact sub25BInj_round1_of_relativeWhitney_closedLoc_children hFull probe hε hεA hClear hClosed
      sep D hChildA hChildB

end Prop162MasterSummary

section ControlledTransferAndReservedTopCapsMaster

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- **Unified Master Export for `Sub25BInj_07A..08D`**:
Packages in one theorem:
1. Distinct-branch (`x ≠ y`) controlled-diameter Stage-1-avoiding transfer to retained pole (`07A`),
2. Single-branch self-hit (`x = y`) controlled-diameter foreign-Stage-1-avoiding transfer to retained
   pole + sharp own-Stage-1 frontier-crossing obstruction (`07B`),
3. Direct `CdxUltra25B_85` integration attaching BOTH literal frozen-V3 Stage-2 top caps (`CA_ext p,
   CB_ext p`, all 9 frozen `V0Round1WitnessV3` top-cap clauses + Stage-1 avoidance) to EVERY
   normal-thinned reserved Prop. 16.2 donor `F p := (T p).torusMap ∘ torusNormalScale (1/2)` (`08A..08D`). -/
theorem sub25BInj_prop162_controlledTransfer_and_reservedDonorTopCaps_master
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    (∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G)
      (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : Sel.P x),
      x ≠ (Sel.partner x u).1 →
      ∀ (z : ClosedD2),
        (∀ i, (S1.δ (Sel.partner x u).1.1).1 i ≤ ‖z.1 - (S1.C (Sel.partner x u).1.1).u i‖) →
        (Qv.Q.S.whitney (Sel.partner x u).1.1).core z ≠ Qv.Q.q (Sel.partner x u).1.1 →
        ∃ C'' : SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x),
          HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Set.range C''.disc.framing) ∧
          (∀ k : Qv.Q.S.κ, k ≠ (Sel.partner x u).1.1 →
            Disjoint (C''.disc.core '' {t : ClosedD2 | (t : Euc2) ∈ OpenD2})
              (S1.T k).stage.toThickened.thickening) ∧
          (Qv.Q.S.whitney (Sel.partner x u).1.1).core z ∈ Set.range C''.disc.core ∧
          (∀ p : attachingRegion, C''.disc.framing p.1 = (G.C x).disc.framing p.1) ∧
          Set.range C''.disc.core ∩ Set.range (G.C (Sel.partner x u).1).disc.core =
            (Set.range (G.C x).disc.core ∩ Set.range (G.C (Sel.partner x u).1).disc.core) \
              {(G.C x).disc.core u.1}) ∧
    (∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G)
      (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : Sel.P x),
      x = (Sel.partner x u).1 →
      ∀ (z : ClosedD2),
        (∀ i, (S1.δ x.1).1 i ≤ ‖z.1 - (S1.C x.1).u i‖) →
        (Qv.Q.S.whitney x.1).core z ≠ Qv.Q.q x.1 →
        ∃ (W' : CInfFramedDisc (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x)) (a : ℝ),
          0 < a ∧ ball u.1.1 a ⊆ OpenD2 ∧
          HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Set.range W'.framing) ∧
          (∀ k : Qv.Q.S.κ, k ≠ x.1 →
            Disjoint (Set.range W'.core) (S1.T k).stage.toThickened.thickening) ∧
          Disjoint (W'.core '' {w : ClosedD2 | (w : Euc2) ∈ OpenD2 ∧ a ≤ ‖w.1 - u.1.1‖})
            (S1.T x.1).stage.toThickened.thickening ∧
          W'.core u.1 = (Qv.Q.S.whitney x.1).core z) ∧
    (∀ (f : C(ClosedD2, M)) (S : Set M) (u w : ClosedD2),
      (u : Euc2) ∈ OpenD2 → (w : Euc2) ∈ OpenD2 → f u ∈ S → f w ∉ S →
      ∃ q : ClosedD2, (q : Euc2) ∈ OpenD2 ∧ f q ∈ frontier S) ∧
    (∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M},
      V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1 →
      (∀ l : Qv.Q.S.κ,
        Disjoint ((sep.M_A1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
          ((Qv.Q.cornerChart l).chart.scaledEmbed '' cdxUltra25B_angularReserveShell) ∧
        Disjoint ((sep.M_B1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
          ((Qv.Q.cornerChart l).chart.scaledEmbed '' cdxUltra25B_angularReserveShell)) →
      (∀ (l : Qv.Q.S.κ) (u v : ClosedD2), u ≠ v →
        (sep.M_A1 l).disc.core u = (sep.M_A1 l).disc.core v →
          ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2) →
      (∀ (l : Qv.Q.S.κ) (u v : ClosedD2), u ≠ v →
        (sep.M_A1 l).disc.core u = (sep.M_A1 l).disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D (sep.M_A1 l).disc)
            (discCoreMap4D (sep.M_A1 l).disc) u.1 v.1) →
      ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
          (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
        (Sel : Extra05EPunctureSelection G)
        (α ρ : S2BPuncIdx Sel → ℝ)
        (ha : ∀ p, |α p| ≤ 1 / 16) (hw : ∀ p, 0 < ρ p) (hw' : ∀ p, ρ p ≤ 1 / 32)
        (T : ∀ p, SwarmV5.SwarmLiftedParallelTorus Qv (cdxAstra25_partnerBase Sel p)
          false (α p) (ρ p) (ha p) (hw p) (hw' p)),
        let D := fun p => ((T p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
        let Z_S1 := ⋃ k : Qv.Q.S.κ, (S1.T k).stage.toThickened.thickening
        Pairwise (Disjoint on fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
        LocallyFinite (fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
        (∀ p, Disjoint (D p) (v0AllCapBdy Qv) ∧
          HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) (D p)) ∧
        (∀ (p : S2BPuncIdx Sel) (side : Bool),
          ∃ C_ext : SmoothCap4D
            (sub25BInj_thinDonorBoundary (T p) (d := 1 / 2) (by norm_num) (by norm_num) side),
            HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range C_ext.disc.framing) ∧
            (∀ m : Qv.Q.S.κ,
              Disjoint (C_ext.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
                (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
                 Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
            (∀ m : Qv.Q.S.κ,
              Disjoint (Set.range C_ext.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
            (∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
              C_ext.disc.core u = (sep.M_B1 m).disc.core v → ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2) ∧
            (∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
              C_ext.disc.core u = (sep.M_B1 m).disc.core v →
                IsManifoldTransverseAt 4 (discCoreMap4D C_ext.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
            (∀ m : Qv.Q.S.κ,
              Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
                C_ext.disc.core (sep.M_B1 m).disc.core
                {q : ClosedD2 × ClosedD2 | C_ext.disc.core q.1 = (sep.M_B1 m).disc.core q.2}
                (fun q => manifoldTransverseSign4D P.orient
                  (discCoreMap4D C_ext.disc) (discCoreMap4D (sep.M_B1 m).disc) q.1.1 q.2.1))) ∧
            Disjoint (C_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) (D p) ∧
            Disjoint (C_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) Z_S1 ∧
            C_ext.disc.doublePoints.Finite)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sep G Sel x u hxy z hr hoff
    obtain ⟨C'', h1, h2, h3, h4, h5, _, _⟩ :=
      sub25BInj_controlled_distinct_hit_to_retained_pole Sel x u hxy z hr hoff
    exact ⟨C'', h1, h2, h3, h4, h5⟩
  · intro sep G Sel x u hself z hr hoff
    obtain ⟨W', a, h1, h2, h3, h4, h5, h6, _, _, _, _, _, _⟩ :=
      sub25BInj_controlled_self_hit_to_retained_pole Sel x u hself z hr hoff
    exact ⟨W', a, h1, h2, h3, h4, h5, h6⟩
  · intro f S u w hu hw hfu hfw
    exact sub25BInj_self_hit_must_cross_own_stage1_frontier f S hu hw hfu hfw
  · intro sep _ _ hClear hRes hDP hTr
    exact sub25BInj_adaptive_actual_selected_hit_transfers_with_v3_topCaps (sep := sep) hFull
      hClear hRes hDP hTr

end ControlledTransferAndReservedTopCapsMaster

#print axioms sub25BInj_caseA_literal_body_limitClear_of_inner_B_cores
#print axioms sub25BInj_caseA_literal_body_closedLoc_of_inner_B_cores
#print axioms sub25BInj_fresh_caseA_literal_body_of_inner_MB1
#print axioms sub25BInj_fresh_caseA_literal_body_of_cleanBBWhitney
#print axioms sub25BInj_round1_of_cleanBBWhitney_closedLoc_children
#print axioms sub25BInj_global_obstruction_dichotomy_summary
#print axioms sub25BInj_prop162_classification_and_fig1612_master
#print axioms sub25BInj_prop162_controlledTransfer_and_reservedDonorTopCaps_master

end Poincare4DModern.Core
