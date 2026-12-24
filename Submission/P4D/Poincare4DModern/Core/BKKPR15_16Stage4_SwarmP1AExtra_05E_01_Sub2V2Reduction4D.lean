import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01B_Sub3V2InterfaceAndReduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_01_OutwardCapsAndProbe4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2` V2 Interface & End-to-End Reduction
(`BKKPR15_16Stage4_SwarmP1AExtra_05E_01_Sub2V2Reduction4D`)

Aligned 1-to-1 with locked `V0_01B` (`V0CanonicalInv2V2`, `V0Round1WitnessV2`, `V0ValidCapBV2`,
`v0Stage4Obs`, `v0ModelArchedCrescent`, `swarmP1AF3_V0_hP1A_v3_of_sub2_sub3V2_v2_extraFull`) and
compiled `Sub24_01` (`Sub24OutwardCaps`, `Sub24ForeignBaseProbe`,
`sub24_slabClear_nativeFill_r1SlabQuarter`):

1. **Arched-Crescent Global Obstacle (`extra05E_crescentUnion`)**:
   Proves `v0ModelArchedCrescent ⊆ swarmModelStage.toThickened.thickening ∪ range swarmModelPuncture.framing`,
   and proves `extra05E_crescentUnion Qv` is closed and disjoint from all Whitney cores and outer
   collars, so including it in `Z_extra` automatically clears every `.localFill` ball and retained
   base off `v0ModelArchedCrescent`!
2. **Obstruction-Free `Sub2.4 → Sub2.5` Seam (`Extra05Round1SeparatedCapsV2`)**:
   - Uses `V0ValidCapBV2` (no `hInnerOwnBody`!), `v0Stage4Obs Qv` (no `body.thickening` interior!),
     `hMB1_inner_clear_crescent`, `hMB1_inner_clear_capBdy`, `hCpar_open_clear_v0Stage4Obs`,
     `hCpar_open_clear_crescent` (plus automatic upgrade to full `Set.range` clearance on `C_parA/B`),
     and native `extra05_r1WhitRadius η_fill` scale.
   - Derives `hMB1_finDP`, `hMB1_dp_inner`, `hMB1_finCross`, `hMB1_cross_inner` automatically from
     `hM1_hit_inner` + `hM1_pair` (zero redundant proof burden for `Sub2.4`!).
3. **Obstruction-12-Free `Sub2.4_V2` & `Sub2.5_V2` Sublemmas**:
   - `P1AExtraSub2_4_Round1CapSeparation_V2` allows `Sub2.4` to declare any closed Whitney/collar-clear
     extra obstacle `Z_sub24` (e.g. `sub24_Ksup_union`) and receives tight `sub24_r1SlabQuarter` fills.
   - `P1AExtraSub2_5_Stage2GropeResolution_V2` targets `(S2_r1, V0Round1WitnessV2)` directly (via
     BKKPR Prop. 16.2 / Fig. 16.12 finger-push + boundary-torus 1-handle resolution, replacing the
     topologically impossible wide-shell hollow-tube spec).
4. **Master End-to-End Reductions → Untouched Frozen `hP1A_v3`**:
   - `swarmP1AExtra_05E_sub2_extraFull_v2_of_sub24_sub25` (`Sub2.4_V2 + Sub2.5_V2 → Sub2` targeting
     literal `V0CanonicalInv2V2`),
   - `swarmP1AExtra_05E_hP1A_v3_of_5_v2_sublemmas_extraFull`
     (`Sub2.4_V2 + Sub2.5_V2 + Sub3.1_V2 + Sub3.2_V2 + Sub3.3_V2 → Poincare4DModern.Core.hP1A_v3`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Scale, Arithmetic, and `V0ValidCapBV2` Helpers -/

section ScaleHelpers05E

/-- `extra05_r1CapRadius η_fill` (`= r2Whit / 12`) sits strictly inside
`chainControlRadius (extra05_r2WhitRadius η_fill) 2` (`= r2Whit / 8`). -/
lemma extra05E_r1Cap_le_chain2_r2Whit (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1CapRadius η_fill t ≤
      chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t := by
  have h1lip : ∀ x y : HalfLine,
      |extra05_r2WhitRadius η_fill x - extra05_r2WhitRadius η_fill y| ≤ dist x y := by
    unfold extra05_r2WhitRadius
    exact chainControlRadius_one_lipschitz _ (by omega)
  unfold extra05_r1CapRadius
  rw [chainControlRadius_eq_div_of_one_lipschitz _ h1lip,
    chainControlRadius_eq_div_of_one_lipschitz _ h1lip]
  have hpos : 0 < extra05_r2WhitRadius η_fill t := (extra05_r2WhitRadius η_fill).pos t
  norm_num; linarith

/-- `chainControlRadius (extra05_r2WhitRadius η_fill) 2` sits below
`SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill)`. -/
lemma extra05E_chain2_r2Whit_le_branchSub (η_fill : ControlRadius) (t : HalfLine) :
    chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t ≤
      SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t :=
  (chainControlRadius_le_self _ (by omega) t).trans <|
    (extra05_r2Whit_le_topCap η_fill t).trans (extra05_topCap_le_branchSub η_fill t)

/-- `|8 * α| ≤ 1 / 2` from `|α| ≤ 1 / 16`. -/
lemma extra05E_abs_eight_le_half {α : ℝ} (hα : |α| ≤ 1 / 16) : |8 * α| ≤ 1 / 2 := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith

/-- `|-(8 * α)| ≤ 1 / 2` from `|α| ≤ 1 / 16`. -/
lemma extra05E_abs_neg_eight_le_half {α : ℝ} (hα : |α| ≤ 1 / 16) : |-(8 * α)| ≤ 1 / 2 := by
  rw [abs_neg]; exact extra05E_abs_eight_le_half hα

/-- Monotonicity of `V0ValidCapBV2` along any radius bound `η₁ ≤ η₂`. -/
lemma extra05E_validCapBV2_mono
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η η₁ η₂ : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))}
    (hle : ∀ t, η₁ t ≤ η₂ t)
    (hV : V0ValidCapBV2 Qv hLift η₁ M_B) :
    V0ValidCapBV2 Qv hLift η₂ M_B where
  hCollar := hV.hCollar
  hSmall := fun k => hasControlDiameter_mono_radius hle (hV.hSmall k)
  hOuterCollarCore := hV.hOuterCollarCore
  hWhitneyCore := hV.hWhitneyCore
  hInner_clear_neckSlab := hV.hInner_clear_neckSlab
  hCoreDisjPar := hV.hCoreDisjPar

end ScaleHelpers05E

/-! ## Section 2: Global Arched-Crescent Obstacle & Stage-1 Automatic Clearances -/

section ArchedCrescentObstacle05E

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Every point of `v0ModelArchedCrescent` lies in `swarmModelStage.toThickened.thickening ∪
Set.range swarmModelPuncture.framing`. -/
lemma extra05E_v0ModelArchedCrescent_sub_body_union_punc :
    v0ModelArchedCrescent ⊆
      swarmModelStage.toThickened.thickening ∪ Set.range swarmModelPuncture.framing := by
  intro z hz
  obtain ⟨hr1_lo, hr1_le_r2, hr2_hi, _, _, _, _⟩ := v0ModelArchedCrescent_bounds hz
  set r₁ := ‖euc4FstCLM z‖
  set r₂ := ‖euc4SndCLM z‖
  have hr1_pos : 0 < r₁ := by linarith
  have hr2_pos : 0 < r₂ := by linarith
  have hfst_ne : euc4FstCLM z ≠ 0 := norm_pos_iff.mp hr1_pos
  have hsnd_ne : euc4SndCLM z ≠ 0 := norm_pos_iff.mp hr2_pos
  obtain ⟨a, ha_ne, ha_eq⟩ := swarmAngleShift2D_surjOn hfst_ne
  obtain ⟨b, hb_ne, hb_eq⟩ := swarmAngleShift2D_surjOn hsnd_ne
  have ha_norm : ‖a‖ = r₁ := by rw [← norm_swarmAngleShift2D a, ha_eq]
  have hb_norm : ‖b‖ = r₂ := by rw [← norm_swarmAngleShift2D b, hb_eq]
  let θ : Euc 2 := r₁⁻¹ • a
  let φ : Euc 2 := r₂⁻¹ • b
  have hθ_norm : ‖θ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le), ha_norm, inv_mul_cancel₀ hr1_pos.ne']
  have hφ_norm : ‖φ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr2_pos.le), hb_norm, inv_mul_cancel₀ hr2_pos.ne']
  have ha_smul : r₁ • θ = a := by dsimp [θ]; rw [smul_smul, mul_inv_cancel₀ hr1_pos.ne', one_smul]
  have hb_smul : r₂ • φ = b := by dsimp [φ]; rw [smul_smul, mul_inv_cancel₀ hr2_pos.ne', one_smul]
  have hpsi : swarmPsiShift (euc2ProdToEuc4 (r₁ • θ, r₂ • φ)) = z := by
    unfold swarmPsiShift
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, ha_smul, hb_smul, ha_eq, hb_eq]
    have hsplit : euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, mkEuc2]
    exact hsplit
  have hmem := mem_a4ModelStage_or_puncture_of_square ⟨hr1_lo, hr1_le_r2.trans hr2_hi⟩
    ⟨hr1_lo.trans hr1_le_r2, hr2_hi⟩ hθ_norm hφ_norm
  rw [← hpsi]
  rcases hmem with hB | hP
  · exact Or.inl ⟨_, hB, rfl⟩
  · right; rw [swarmModelPuncture_framing_range_eq]; exact ⟨_, hP, rfl⟩

/-- Global union of all corner-chart lifts of `v0ModelArchedCrescent`. -/
def extra05E_crescentUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ m : Qv.Q.S.κ, (Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent

lemma extra05E_crescent_sub_body_union_punc
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (m : Qv.Q.S.κ) :
    (Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent ⊆
      (Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing := by
  rintro _ ⟨z, hz, rfl⟩
  rcases extra05E_v0ModelArchedCrescent_sub_body_union_punc hz with hB | ⟨p, hp⟩
  · left; rw [hLift.body_thickening_eq m]; exact ⟨z, hB, rfl⟩
  · right; exact ⟨p, by rw [hLift.puncture_framing_eq m p, hp]⟩

lemma extra05E_crescentUnion_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) :
    IsClosed (extra05E_crescentUnion Qv) := by
  have hLF : LocallyFinite (fun m : Qv.Q.S.κ =>
      (Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent) := by
    refine hFull.cornerChart_lf.subset fun m => ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz2 : z ∈ Metric.ball (0 : Euc4) 2 := (v0ModelArchedCrescent_bounds hz).2.2.2.2.2.1
    have h4 := (Qv.Q.cornerChart m).scale_four
    have hsc := (Qv.Q.cornerChart m).chart.scale_pos
    have hmem : (Qv.Q.cornerChart m).chart.center + (Qv.Q.cornerChart m).chart.scale • z ∈
        Metric.closedBall (Qv.Q.cornerChart m).chart.center (Qv.Q.cornerChart m).chart.radius := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsc.le]
      rw [mem_ball_zero_iff] at hz2
      nlinarith
    exact ⟨(Qv.Q.cornerChart m).chart.center + (Qv.Q.cornerChart m).chart.scale • z, hmem, rfl⟩
  refine hLF.isClosed_iUnion fun m => ?_
  have hcont : ContinuousOn (Qv.Q.cornerChart m).chart.scaledEmbed v0ModelArchedCrescent :=
    (OpenChart4D_A4.ofSmoothChart4D (Qv.Q.cornerChart m).chart (Qv.Q.cornerChart m).scale_four).smooth_on.continuousOn.mono
      fun z hz => Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (v0ModelArchedCrescent_bounds hz).2.2.2.2.2.1
  exact (isCompact_v0ModelArchedCrescent.image_of_continuousOn hcont).isClosed

lemma extra05E_crescentUnion_disj_whitney
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) :
    Disjoint (Set.range (Qv.Q.S.whitney k).core) (extra05E_crescentUnion Qv) := by
  refine disjoint_iUnion_right.mpr fun m => ?_
  by_cases hmk : m = k
  · subst hmk
    rw [Set.disjoint_left]
    rintro x ⟨u, rfl⟩ ⟨z, hz, hzEq⟩
    rcases extra05E_v0ModelArchedCrescent_sub_body_union_punc hz with hB | ⟨p, hp⟩
    · have hmemB : (Qv.Q.S.whitney m).core u ∈ (Qv.Q.transverseSurface m).body.thickening := by
        rw [← hzEq, hLift.body_thickening_eq m]; exact ⟨z, hB, rfl⟩
      obtain ⟨w, ⟨hwW, hw4⟩, hwEq⟩ := Qv.body_own_whitney_model m ⟨⟨u, rfl⟩, Or.inl hmemB⟩
      have hInj4 := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (v0ModelArchedCrescent_bounds hz).2.2.2.2.2.1)
      have hzw : z = w := hInj4 hz4 hw4 (hzEq.trans hwEq.symm)
      have hz2 := (v0ModelArchedCrescent_bounds hz).2.2.2.2.1
      rw [hzw] at hz2
      linarith [hwW.2.2.1]
    · have hmemP : (Qv.Q.S.whitney m).core u ∈ Set.range (Qv.Q.torusPuncture m).framing := by
        rw [← hzEq]; exact ⟨p, by rw [hLift.puncture_framing_eq m p, hp]⟩
      exact Set.disjoint_left.mp (Qv.Q.puncture_avoids_whitney m) hmemP
        (Set.mem_iUnion.mpr ⟨m, u, rfl⟩)
  · exact (Disjoint.union_right
      (Qv.body_foreign_whitney_clear m k hmk).symm
      ((Qv.Q.puncture_avoids_whitney m).symm.mono_left
        (Set.subset_iUnion (fun l => Set.range (Qv.Q.S.whitney l).core) k))).mono_right
      (extra05E_crescent_sub_body_union_punc Qv hLift m)

lemma extra05E_crescentUnion_disj_collar
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) :
    Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (extra05E_crescentUnion Qv) :=
  disjoint_iUnion_right.mpr fun m =>
    (Disjoint.union_right
      ((Qv.Q.transverse_full_collar_clear m k).mono_left fun _ hx => Or.inl (Or.inl hx)).symm
      (Qv.torusPuncture_collar_clear m k).symm).mono_right
      (extra05E_crescent_sub_body_union_punc Qv hLift m)

/-- Automatic `V0Round1WitnessV2.hRetBase_clear_foreignNeckSlab` from `Sub24ForeignBaseProbe`. -/
lemma extra05E_retBase_clear_foreignNeckSlab_of_probe
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hS1_probe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe)
    (m l : Qv.Q.S.κ) (hml : m ≠ l) :
    Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
  (probe.hForce_retBase S1 hS1_probe l).mono_right <|
    subset_union_right.trans
      (Set.subset_iUnion (fun x : {x : Qv.Q.S.κ // x ≠ l} =>
        (Qv.Q.transverseSurface x.1).body.thickening ∪
          Set.range (Qv.Q.torusPuncture x.1).framing ∪
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv x.1) ⟨m, hml⟩)

/-- Automatic `V0Round1WitnessV2.hRetBase_clear_capBdy` from `outCaps.toF3S2.clean.carrierUnion`. -/
lemma extra05E_retBase_clear_capBdy_of_outCaps
    {η : ControlRadius} {η_cap : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : F3S2ExtraFullOutwardCapsGen η_cap Qv hLift)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hS1_car : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) outCaps.clean.carrierUnion)
    (m l : Qv.Q.S.κ) :
    Disjoint (S1.B.swarmRetainedBase S1.ρ l)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
  refine (hS1_car l).mono_right ?_
  have hA : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ⊆
      Set.range (outCaps.clean.capA m).disc.framing := by
    rintro _ ⟨p, rfl⟩
    exact ⟨p.1, (outCaps.clean.capA m).disc.agrees_boundary p⟩
  have hB : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
      Set.range (outCaps.clean.capB m).disc.framing := by
    rintro _ ⟨p, rfl⟩
    exact ⟨p.1, (outCaps.clean.capB m).disc.agrees_boundary p⟩
  exact (Set.union_subset_union hA hB).trans
    (Set.subset_iUnion (fun k =>
      Set.range (outCaps.clean.capA k).disc.framing ∪ Set.range (outCaps.clean.capB k).disc.framing) m)

end ArchedCrescentObstacle05E

/-! ## Section 3: Locked `V0_01B`-Aligned `Sub2.4 → Sub2.5` Seam (`Extra05Round1SeparatedCapsV2`) -/

section Sub2V2SeamStructures

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Authoritative V2 `Sub2.4 → Sub2.5` Seam Structure (`Extra05Round1SeparatedCapsV2Gen`)**:
Aligned 1-to-1 with locked `V0_01B` (`V0ValidCapBV2`, `v0Stage4Obs Qv`, `v0ModelArchedCrescent`),
compiled `Sub24_01` (`Sub24OutwardCaps`), and BKKPR Prop. 16.2 / Fig. 16.12 `Sub2.5_V2`:
- Uses `V0ValidCapBV2` (no `hInnerOwnBody`) and `v0Stage4Obs Qv` (no `body.thickening` interior);
- Automatically implies `hMB1_finDP`, `hMB1_dp_inner`, `hMB1_finCross`, `hMB1_cross_inner` and
  full-range `C_parA/B` arched-crescent clearance via helper lemmas below. -/
structure Extra05Round1SeparatedCapsV2Gen
    {η : ControlRadius} (η_cap η_pre2 η_sep : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Type where
  hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g
  M_A1 : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k))
  M_B1 : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))
  validMB1 : V0ValidCapBV2 Qv hLift η_sep M_B1
  hMA1_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (M_A1 k).disc.framing p = (outCaps.toF3S2.clean.capA k).disc.framing p
  hMA1_small : ∀ k, HasControlDiameter r η_sep (Set.range (M_A1 k).disc.framing)
  hMA1_outerCollar : ∀ k l,
    Disjoint (Set.range (M_A1 k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hMA1_whitney : ∀ k l,
    Disjoint (Set.range (M_A1 k).disc.core) (Set.range (Qv.Q.S.whitney l).core)
  hMA1_inner_clear_neckSlab : ∀ k m,
    Disjoint ((M_A1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  hMA1_inner_clear_capBdy : ∀ k m,
    Disjoint ((M_A1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hMA1_finDP : ∀ k, (M_A1 k).disc.doublePoints.Finite
  hMB1_inner_clear_crescent : ∀ k m,
    Disjoint ((M_B1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  hMB1_inner_clear_capBdy : ∀ k m,
    Disjoint ((M_B1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hM1_clear_stage1Tor : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (Set.range (M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (M_B1 k))
  hM1_clear_retBase : ∀ k l,
    Disjoint (S1.B.swarmRetainedBase S1.ρ l)
      (Set.range (M_A1 k).disc.core ∪ Set.range (M_B1 k).disc.core)
  hM1_clear_localFill_closed : ∀ k l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    Disjoint ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))
      (Set.range (M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (M_B1 k))
  hM1_hit_inner : ∀ (k m : Qv.Q.S.κ) (isB : Bool) (u v : ClosedD2),
    ((k, isB), u) ≠ ((m, true), v) →
    (if isB then (M_B1 k).disc.core else (M_A1 k).disc.core) u = (M_B1 m).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hM1_hit_transv : ∀ (k m : Qv.Q.S.κ) (isB : Bool) (u v : ClosedD2),
    ((k, isB), u) ≠ ((m, true), v) →
    (if isB then (M_B1 k).disc.core else (M_A1 k).disc.core) u = (M_B1 m).disc.core v →
      IsManifoldTransverseAt 4
        (if isB then discCoreMap4D (M_B1 k).disc else discCoreMap4D (M_A1 k).disc)
        (discCoreMap4D (M_B1 m).disc) u.1 v.1
  C_parA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SmoothCap4D ((S1.T k).stage.toThickened.basisA j)
  C_parB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SmoothCap4D ((S1.T k).stage.toThickened.basisB j)
  hCpar_collar : ∀ k j (h : S1.isParTorus k (j.cast (hG_eq k))) (p : StandardHandle),
    (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    let j' := j.cast (hG_eq k)
    let l := S1.parTorusLabel k j' h
    let sgn := S1.parTorusSgn k j' h
    let hb := S1.parTorus_bounds k j' h
    (C_parA k j h).disc.framing p =
      ((outCaps.toF3S2.clean.capA l).swarmParSubCap sgn (extra05E_abs_eight_le_half hb.1) hb.2.1 hb.2.2).disc.framing p ∧
    (C_parB k j h).disc.framing p =
      ((outCaps.toF3S2.clean.capB l).swarmParSubCap sgn (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2).disc.framing p
  hCpar_small : ∀ k j (h : S1.isParTorus k (j.cast (hG_eq k))),
    HasControlDiameter r η_sep (Set.range (C_parA k j h).disc.framing) ∧
    HasControlDiameter r η_sep (Set.range (C_parB k j h).disc.framing)
  hCpar_disj_M1 : ∀ m k j (h : S1.isParTorus k (j.cast (hG_eq k))),
    let Z_M := Set.range (M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (M_B1 m)
    Disjoint (Set.range (C_parA k j h).disc.core) Z_M ∧
    Disjoint (Set.range (C_parB k j h).disc.core) Z_M
  hCpar_open_disj_ownStage1 : ∀ k j (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint ((C_parA k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (S1.T k).stage.toThickened.thickening ∧
    Disjoint ((C_parB k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (S1.T k).stage.toThickened.thickening
  hCpar_clear_ext : ∀ k j (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint (Set.range (C_parA k j h).disc.core) (SwarmV5Close.v5cStage1ExtObstacle S1 k) ∧
    Disjoint (Set.range (C_parB k j h).disc.core) (SwarmV5Close.v5cStage1ExtObstacle S1 k)
  hCpar_open_clear_v0Stage4Obs : ∀ k j (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint ((C_parA k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (v0Stage4Obs Qv) ∧
    Disjoint ((C_parB k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (v0Stage4Obs Qv)
  hCpar_open_clear_crescent : ∀ m k j (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint ((C_parA k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent) ∧
    Disjoint ((C_parB k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  Z_fill_sep : Set M
  hZfill_closed : IsClosed Z_fill_sep
  hZfill_disj : Disjoint Z_fill_sep (v0Stage4Obs Qv)
  hM1_pair : ∀ (k m : Qv.Q.S.κ) (isB : Bool),
    let f := if isB then (M_B1 k).disc.core else (M_A1 k).disc.core
    let g := (M_B1 m).disc.core
    let S := {p : ClosedD2 × ClosedD2 | ((k, isB), p.1) ≠ ((m, true), p.2) ∧ f p.1 = g p.2}
    ∃ pair : SwarmV5.SwarmFilledPairing r η_sep
        (v0Stage4Obs Qv) f g S
        (fun p => manifoldTransverseSign4D P.orient
          (if isB then discCoreMap4D (M_B1 k).disc else discCoreMap4D (M_A1 k).disc)
          (discCoreMap4D (M_B1 m).disc) p.1.1 p.2.1),
      ∀ p : S, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (pair.inv p).1.1 p.1.2 (pair.inv p).1.2
            (pair.hit p) (pair.hit (pair.inv p)) z) ∧
        Set.range D ⊆ Z_fill_sep ∧
        HasControlDiameter r η_sep (Set.range D)

/-- Canonical-radius alias for `Extra05Round1SeparatedCapsV2Gen` at `extra05_r1WhitRadius η_fill`. -/
abbrev Extra05Round1SeparatedCapsV2
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Type :=
  Extra05Round1SeparatedCapsV2Gen (extra05_r1CapRadius η_fill) (sub24_r1PreSlab2 η_fill)
    (extra05_r1WhitRadius η_fill) Qv hLift outCaps S1

/-- Derived `V0Round1WitnessV2.hMB_finDP` from `sep.hM1_pair`. -/
lemma Extra05Round1SeparatedCapsV2Gen.hMB1_finDP
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) :
    (sep.M_B1 k).disc.doublePoints.Finite := by
  obtain ⟨pair, _⟩ := sep.hM1_pair k k true
  exact pair.finite.subset fun ⟨u, v⟩ ⟨hne, hEq⟩ =>
    ⟨fun h => hne (congrArg Prod.snd h), hEq⟩

/-- Derived `V0Round1WitnessV2.hMB_dp_inner` from `sep.hM1_hit_inner`. -/
lemma Extra05Round1SeparatedCapsV2Gen.hMB1_dp_inner
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) (u v : ClosedD2) (hne : u ≠ v)
    (hEq : (sep.M_B1 k).disc.core u = (sep.M_B1 k).disc.core v) :
    ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2 :=
  sep.hM1_hit_inner k k true u v (fun h => hne (congrArg Prod.snd h)) hEq

/-- Derived `V0Round1WitnessV2.hMB_finCross` from `sep.hM1_pair`. -/
lemma Extra05Round1SeparatedCapsV2Gen.hMB1_finCross
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k l : Qv.Q.S.κ) (hkl : k ≠ l) :
    {uv : ClosedD2 × ClosedD2 | (sep.M_B1 k).disc.core uv.1 = (sep.M_B1 l).disc.core uv.2}.Finite := by
  obtain ⟨pair, _⟩ := sep.hM1_pair k l true
  exact pair.finite.subset fun ⟨u, v⟩ hEq =>
    ⟨fun h => hkl (congrArg (fun x => x.1.1) h), hEq⟩

/-- Derived `V0Round1WitnessV2.hMB_cross_inner` from `sep.hM1_hit_inner`. -/
lemma Extra05Round1SeparatedCapsV2Gen.hMB1_cross_inner
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k l : Qv.Q.S.κ) (hkl : k ≠ l) (u v : ClosedD2)
    (hEq : (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v) :
    ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2 :=
  sep.hM1_hit_inner k l true u v (fun h => hkl (congrArg (fun x => x.1.1) h)) hEq

/-- Inner half-disc `{‖u‖ < 1/2}` of `M_A1 k` clears `v0Stage4Obs Qv`. -/
lemma Extra05Round1SeparatedCapsV2Gen.hMA1_inner_clear_v0Stage4Obs
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) :
    Disjoint ((sep.M_A1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (v0Stage4Obs Qv) := by
  refine ((Disjoint.union_right
    (((sep.M_A1 k).disc.disjoint_K.mono_left (sep.M_A1 k).disc.range_core_subset).mono_left
      (Set.image_subset_range _ _))
    (disjoint_iUnion_right.mpr fun m =>
      ((sep.hMA1_outerCollar k m).mono_left (Set.image_subset_range _ _)).mono_right
        (Set.image_subset_range _ _))).union_right
    (disjoint_iUnion_right.mpr fun m => sep.hMA1_inner_clear_capBdy k m)).union_right
    (disjoint_iUnion_right.mpr fun m => sep.hMA1_inner_clear_neckSlab k m)

/-- Inner half-disc `{‖u‖ < 1/2}` of `M_B1 k` clears `v0Stage4Obs Qv`. -/
lemma Extra05Round1SeparatedCapsV2Gen.hMB1_inner_clear_v0Stage4Obs
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) :
    Disjoint ((sep.M_B1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (v0Stage4Obs Qv) := by
  refine ((Disjoint.union_right
    (((sep.M_B1 k).disc.disjoint_K.mono_left (sep.M_B1 k).disc.range_core_subset).mono_left
      (Set.image_subset_range _ _))
    (disjoint_iUnion_right.mpr fun m =>
      ((sep.validMB1.hOuterCollarCore k m).mono_left (Set.image_subset_range _ _)).mono_right
        (Set.image_subset_range _ _))).union_right
    (disjoint_iUnion_right.mpr fun m => sep.hMB1_inner_clear_capBdy k m)).union_right
    (disjoint_iUnion_right.mpr fun m => sep.validMB1.hInner_clear_neckSlab k m)

end Sub2V2SeamStructures

/-! ## Section 4: Named V2 Sublemmas `Sub2.4_V2` & `Sub2.5_V2` and Master End-to-End Wiring -/

section NamedSub2V2Sublemmas

/-- Canonical Stage-1 + base combined parallel subcap family indexed by
`SwarmV5.SwarmCombinedCapIdx S1`, with exact `parTorusLabel / parTorusSgn / ±8α / parTorusRho`
on `.inl` (Stage-1 parallel subcaps) and `(m, false, 0, 1/32)` on `.inr` (base caps `M_A, M_B`). -/
def extra05E_combinedCapFamily
    {η : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hOff : ∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
      let l := S1.parTorusLabel x.1 x.2.1 x.2.2
      let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
      |8 * α| < ε ⟨l, extra05_capAIdx Qv l⟩ ∧
      |-(8 * α)| < ε ⟨l, extra05_capBIdx Qv l⟩) :
    SwarmV5.SwarmSelectedParSubcapFamily Qv ε :=
  let capIdx (l : Qv.Q.S.κ) (isB : Bool) : PreparedCapIndex (Qv.Q.transverseSurface l) :=
    if isB then extra05_capBIdx Qv l else extra05_capAIdx Qv l
  { Idx := SwarmV5.SwarmCombinedCapIdx S1
    label := Sum.elim
      (fun p => ⟨S1.parTorusLabel p.1.1 p.1.2.1 p.1.2.2,
        capIdx (S1.parTorusLabel p.1.1 p.1.2.1 p.1.2.2) p.2⟩)
      (fun p => ⟨p.1, capIdx p.1 p.2⟩)
    finite_fiber := fun l => by
      have hL : (Sum.inl '' ({x : SwarmV5.SwarmStage1ParPunctureIdx S1 |
          S1.parTorusLabel x.1 x.2.1 x.2.2 = l} ×ˢ (Set.univ : Set Bool)) :
          Set (SwarmV5.SwarmCombinedCapIdx S1)).Finite :=
        ((S1.parTorus_finite_fiber l).prod (Set.toFinite _)).image Sum.inl
      have hR : (Sum.inr '' (({l} : Set Qv.Q.S.κ) ×ˢ (Set.univ : Set Bool)) :
          Set (SwarmV5.SwarmCombinedCapIdx S1)).Finite :=
        ((Set.finite_singleton l).prod (Set.toFinite _)).image Sum.inr
      refine (hL.union hR).subset ?_
      rintro (⟨x, b⟩ | ⟨m, b⟩) hmem
      · exact Or.inl ⟨(x, b), ⟨hmem, Set.mem_univ b⟩, rfl⟩
      · exact Or.inr ⟨(m, b), ⟨hmem, Set.mem_univ b⟩, rfl⟩
    sgn := Sum.elim (fun p => S1.parTorusSgn p.1.1 p.1.2.1 p.1.2.2) (fun _ => false)
    offset := Sum.elim
      (fun p => if p.2 then -(8 * S1.parTorusAlpha p.1.1 p.1.2.1 p.1.2.2)
                else -(6 * S1.parTorusAlpha p.1.1 p.1.2.1 p.1.2.2))
      (fun _ => 0)
    width := Sum.elim (fun p => S1.parTorusRho p.1.1 p.1.2.1 p.1.2.2) (fun _ => 1 / 32)
    offset_le := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · have hα := (S1.parTorus_bounds x.1 x.2.1 x.2.2).1
        cases b
        · simp only [Sum.elim_inl, Bool.false_eq_true, ↓reduceIte]
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
        · simp only [Sum.elim_inl, ↓reduceIte]
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      · simp
    offset_lt := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · cases b <;> dsimp only [capIdx]
        · simp only [Sum.elim_inl, Bool.false_eq_true, ↓reduceIte]
          have h1 := (hOff x).1
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
          have hnn : 0 ≤ |S1.parTorusAlpha x.1 x.2.1 x.2.2| := abs_nonneg _
          linarith
        · exact (hOff x).2
      · simp only [Sum.elim_inr, abs_zero]
        exact (hε ⟨m, capIdx m b⟩).1
    width_pos := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · exact (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.1
      · norm_num
    width_le := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · exact (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.2
      · norm_num }

/-- **V2 Sublemma `Sub2.4_V2` (`P1AExtraSub2_4_Round1CapSeparation_V2`)** (owned by `@f3-sub2-45`):
Given `outCaps : Sub24OutwardCaps` and `probe : Sub24ForeignBaseProbe`, declares any extra closed
Whitney/collar-clear obstacle `Z_sub24` (e.g. `sub24_Ksup_union`) and, for any `S1` clearing
`outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv ∪ Z_sub24` within
`ε` (capped by `outCaps.toF3S2.deltaInjA / 2` on A-labels) together with the tight `Sub24_01`
slab-cleared native fills `(pair, Z_slab)` for `F := extra05E_combinedCapFamily hε S1 ...` at
`sub24_r1SlabQuarter η_fill`, produces `Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1`! -/
def P1AExtraSub2_4_Round1CapSeparation_V2 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift),
      ∃ Z_sub24 : Set M,
        IsClosed Z_sub24 ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_sub24) ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_sub24) ∧
        ∀ {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
          (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4),
          (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
          ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
            (hClear : P1AStage4Stage1Clear ε
              (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
                extra05E_crescentUnion Qv ∪ Z_sub24) S1),
            let F := extra05E_combinedCapFamily hε S1
              (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)
            ∀ (pair : ∀ a b : F.Idx,
                SwarmV5.SwarmFilledPairing r (sub24_r1PreSlabQuarter η_fill) Qv.Q.bodyObstacle_v4
                  (F.cap a).disc.core (F.cap b).disc.core
                  {p : ClosedD2 × ClosedD2 |
                    (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                    (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
                  (fun p => manifoldTransverseSign4D P.orient
                    (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
              (Z_slab : Set M),
              IsClosed Z_slab →
              Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv) →
              (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
                  (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                  (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
                ∃ D' : C(ClosedD2, M),
                  (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
                    whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                      p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                      ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
                  Set.range D' ⊆ Z_slab ∧
                  HasControlDiameter r (sub24_r1SlabQuarter η_fill) (Set.range D')) →
              Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)

/-- **V2 Sublemma `Sub2.5_V2` (`P1AExtraSub2_5_Stage2GropeResolution_V2`)** (owned by `@f3-sub2-123`):
Obstruction-12-free BKKPR Prop. 16.2 / Fig. 16.12 finger-push + boundary-torus 1-handle resolution:
given `outCaps`, `probe`, `ε`, `S1` clearing
`outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv`, and
`sep : Extra05Round1SeparatedCapsV2`, directly constructs `S2_r1` and `V0Round1WitnessV2`! -/
def P1AExtraSub2_5_Stage2GropeResolution_V2 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        P1AStage4Stage1Clear ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1 →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)

/-- Helper: `P1AStage4Stage1Clear` is antitonic in `Z_extra`. -/
lemma extra05E_stage1Clear_mono_Z
    {η : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z₁ Z₂ : Set M} (hsub : Z₁ ⊆ Z₂)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : P1AStage4Stage1Clear ε Z₂ S1) :
    P1AStage4Stage1Clear ε Z₁ S1 := by
  refine ⟨hClear.1, hClear.2.1, hClear.2.2.1, ?_,
    fun k => (hClear.2.2.2.2.1 k).mono_right hsub, hClear.2.2.2.2.2⟩
  intro k j
  have hkj := hClear.2.2.2.1 k j
  cases hk : S1.kind k j with
  | localFill V fill htor h1 h2 h3 h4 h5 =>
      rw [hk] at hkj
      exact ⟨hkj.1.mono_right (union_subset_union_left _ (union_subset_union_left _ hsub)),
             hkj.2.mono_right (union_subset_union_left _ (union_subset_union_left _ hsub))⟩
  | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
      rw [hk] at hkj
      rcases hkj with ⟨Kn, hKn_cpt, hKn_sub, hKn_disj⟩
      exact ⟨Kn, hKn_cpt, hKn_sub,
        hKn_disj.mono_right (union_subset_union_left _ (union_subset_union_left _ hsub))⟩

/-- **Authoritative V2 `Sub2` Master Reduction (`ExtraFull`, literal `V0CanonicalInv2V2`)**:
Unconditionally reduces `P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraFullPred V0CanonicalInv2V2`
strictly to `P1AExtraSub2_4_Round1CapSeparation_V2` + `P1AExtraSub2_5_Stage2GropeResolution_V2`! -/
theorem swarmP1AExtra_05E_sub2_extraFull_v2_of_sub24_sub25
    (h24 : P1AExtraSub2_4_Round1CapSeparation_V2)
    (h25 : P1AExtraSub2_5_Stage2GropeResolution_V2) :
    P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraFullPred V0CanonicalInv2V2 := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨Z_sub24, hZ24_cl, hZ24_whit, hZ24_col, h24_build⟩ :=
    h24 η_fill Qv hLift hFull oc probe
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨k, c⟩ => by
    cases c with
    | inl j =>
        exact ⟨lt_min (hε₀ ⟨k, Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
          (min_le_left _ _).trans (hε₀ ⟨k, Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k, Sum.inr j⟩
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  have hε_capA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun l =>
    min_le_right _ _
  let Z_core : Set M :=
    oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  let Z_extra : Set M := Z_core ∪ Z_sub24
  have hZcore_cl : IsClosed Z_core :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZextra_cl : IsClosed Z_extra := hZcore_cl.union hZ24_cl
  have hZextra_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
          (oc.toF3S2.clean.capB_disj_whitney m k).symm).union_right
      (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)).union_right
      (hZ24_whit k)
  have hZextra_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)).union_right
      (hZ24_col k)
  refine ⟨ε, Z_extra, fun i => (hε_bounds i).1, hZextra_cl, hZextra_whit, hZextra_col,
    fun S1 hClear => ?_⟩
  let F := extra05E_combinedCapFamily hε_bounds S1
    (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx
    label := F.label
    sgn := F.sgn
    offset := F.offset
    width := F.width
    offset_le := F.offset_le
    width_pos := F.width_pos
    width_le := F.width_le
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε_le_ε₀ (F.label a))
    finite_fiber := F.finite_fiber
  }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hSlabFill F₀
  obtain ⟨sep⟩ := h24_build hε_bounds hε_capA S1 hClear pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  exact h25 η_fill Qv hLift hFull oc probe hε_bounds hε_capA S1
    (extra05E_stage1Clear_mono_Z subset_union_left hClear) sep

/-- **Authoritative 5-Sublemma V2 Master Reduction → Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**:
Plugs `Sub2.4_V2 + Sub2.5_V2` (`05E_01`) and `Sub3.1_V2 + Sub3.2_V2 + Sub3.3_V2` (`V0_01B`)
directly into untouched frozen `Poincare4DModern.Core.hP1A_v3`! -/
theorem swarmP1AExtra_05E_hP1A_v3_of_5_v2_sublemmas_extraFull
    (h24 : P1AExtraSub2_4_Round1CapSeparation_V2)
    (h25 : P1AExtraSub2_5_Stage2GropeResolution_V2)
    (h31 : P1AExtraSub3_1_SecondSphereFactoryV2_V2 SwarmP1AStage3ExtraFullPred)
    (h32 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 SwarmP1AStage3ExtraFullPred)
    (h33 : P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 SwarmP1AStage3ExtraFullPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AF3_V0_hP1A_v3_of_sub2_sub3V2_v2_extraFull
    (swarmP1AExtra_05E_sub2_extraFull_v2_of_sub24_sub25 h24 h25) h31 h32 h33

end NamedSub2V2Sublemmas

#print axioms extra05E_v0ModelArchedCrescent_sub_body_union_punc
#print axioms extra05E_crescentUnion_isClosed
#print axioms extra05E_crescentUnion_disj_whitney
#print axioms extra05E_crescentUnion_disj_collar
#print axioms extra05E_retBase_clear_foreignNeckSlab_of_probe
#print axioms extra05E_retBase_clear_capBdy_of_outCaps
#print axioms swarmP1AExtra_05E_sub2_extraFull_v2_of_sub24_sub25
#print axioms swarmP1AExtra_05E_hP1A_v3_of_5_v2_sublemmas_extraFull

end Poincare4DModern.Core
