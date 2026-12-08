import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_01A_M2ExtBodyDisc4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 01B: Super-Thickening `r_ext > cliffR0` & Extra Spec
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_01B_Stage3ExtraExt4D`)

Shrinks Module 01A's `9/64` disc to an explicit super-thickening radius `r_ext ∈ (cliffR0, 9/64]`
with exact own-core preimage containment and foreign-core disjointness, defines
`Sub24NeckStage3Extra` / `Sub24NeckStage3ExtraPred` (zero dependency on `Sub24Prot_*`), and proves
the covering (`sub24Neck_extDisc_covers_quarter`) and no-double-point (`sub24Neck_no_dp_in_extDisc`)
lemmas on `{cliffRhoSq ≤ r_ext²}`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section ExtendedBodyDiscShrink

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **Main Shrinking Theorem (`sub24Neck_exists_ext_bodyDisc`)**:
Shrinks the `9/64` disc to an explicit `r_ext ∈ (cliffR0, 9/64]` and `D_ext : EmbeddedDisc2D`
guaranteeing exact quarter parametrization, exact `{cliffRhoSq ≤ r_ext²}` preimage containment
for own core `m2.W' l`, AND complete foreign core disjointness for all `m ≠ l`! -/
theorem sub24Neck_exists_ext_bodyDisc
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2 fb pre)
    (l : fb.B.S3.S.κ) :
    ∃ (r_ext : ℝ) (D_ext : EmbeddedDisc2D),
      cliffR0 < r_ext ∧ r_ext ≤ 9 / 64 ∧
      D_ext.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        discCoreMap4D (m2.W' l) (D_ext.φ u) =
          (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed (sub24NeckQuarterPt r_ext u)) ∧
      (∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2, cliffRhoSq z ≤ r_ext ^ 2 →
        (m2.W' l).core x = (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed z →
        x.1 ∈ D_ext.disc) ∧
      (∀ m : fb.B.S3.S.κ, m ≠ l → ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2,
        cliffRhoSq z ≤ r_ext ^ 2 →
        (m2.W' m).core x ≠ (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed z) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let C := (fb.B.S3.pkg.CC.chart l).chart
  have hR4 : 4 * C.scale < C.radius := (fb.B.S3.pkg.CC.chart l).scale_four
  have hC_inj4 : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) :=
    C.scaledEmbed_injOn hR4.le
  obtain ⟨D_body, hD_sub, hD_param, hD_car⟩ := sub24Neck_exists_bodyDisc_964 fb pre m2 l
  let r_eff : ℝ := 9 / 64
  have hreff_pos : 0 < r_eff := by norm_num
  have hcr_lt_reff : cliffR0 < r_eff := by
    have : cliffR0 ^ 2 < r_eff ^ 2 := by rw [cliffR0_sq]; dsimp only [r_eff]; norm_num
    nlinarith [cliffR0_pos, hreff_pos]
  let s_mid : ℝ := (1 + cliffR0 / r_eff) / 2
  have hsmid_gt : cliffR0 / r_eff < s_mid := by
    dsimp only [s_mid]; have : cliffR0 / r_eff < 1 := (div_lt_one hreff_pos).mpr hcr_lt_reff; linarith
  have hsmid_lt1 : s_mid < 1 := by
    dsimp only [s_mid]; have : cliffR0 / r_eff < 1 := (div_lt_one hreff_pos).mpr hcr_lt_reff; linarith
  have hsmid_pos : 0 < s_mid := (div_pos cliffR0_pos hreff_pos).trans hsmid_gt
  let V_mid : Set (Euc 2) := D_body.openImg ∩ D_body.φ_inv ⁻¹' Metric.ball (0 : Euc 2) s_mid
  have hVmid_open : IsOpen V_mid :=
    D_body.cd_inv.continuousOn.isOpen_inter_preimage D_body.isOpen_img Metric.isOpen_ball
  have hRho_mem_car : ∀ {z : Euc4}, cliffRhoSq z ≤ cliffR0 ^ 2 →
      C.scaledEmbed z ∈ (fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing := fun {z} hz => by
    rcases cliffRhoSq_le_mem_stage_union_puncture hz with hB | ⟨p, hp⟩
    · left; rw [fb.B.S3.pkg.lift_eq_canonical l]; exact ⟨z, hB, rfl⟩
    · right; exact ⟨p, by rw [fb.B.S3.pkg.lift_eq_canonical l]; exact congrArg C.scaledEmbed hp⟩
  let S_own_out : Set M := (m2.W' l).core '' {x : ClosedD2 | x.1 ∉ V_mid}
  have hSown_cl : IsClosed S_own_out :=
    ((hVmid_open.isClosed_compl.preimage continuous_subtype_val).isCompact.image
      (m2.W' l).core.continuous).isClosed
  let F_for : fb.B.S3.S.κ → Set M := fun m => if m = l then ∅ else Set.range (m2.W' m).core
  have hFfor_lf : LocallyFinite F_for := m2.hW'_lf.subset fun m => by
    dsimp only [F_for]; split_ifs
    · exact empty_subset _
    · exact (m2.W' m).range_core_subset
  have hSfor_cl : IsClosed (⋃ m, F_for m) := hFfor_lf.isClosed_iUnion fun m => by
    dsimp only [F_for]; split_ifs
    · exact isClosed_empty
    · exact (isCompact_range (m2.W' m).core.continuous).isClosed
  let Z_bad : Set M := S_own_out ∪ ⋃ m, F_for m
  have hZbad_cl : IsClosed Z_bad := hSown_cl.union hSfor_cl
  have hC_cont2 : ContinuousOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 2) :=
    (C.scaledEmbed_continuousOn hR4.le).mono (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4))
  let K_bad : Set Euc4 := Metric.closedBall (0 : Euc4) 2 ∩ C.scaledEmbed ⁻¹' Z_bad
  have hKbad_cpt : IsCompact K_bad :=
    (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset
      (hC_cont2.preimage_isClosed_of_isClosed isClosed_closedBall hZbad_cl) Set.inter_subset_left
  have hKbad_gt : ∀ z ∈ K_bad, cliffR0 ^ 2 < cliffRhoSq z := fun z ⟨_, hzZ⟩ => by
    by_contra hle; push Not at hle
    have hCar := hRho_mem_car hle
    rcases hzZ with ⟨x, hxNot, hxEq⟩ | hFor
    · rw [← hxEq] at hCar
      obtain ⟨⟨u, hu, hux⟩, hnorm⟩ := hD_car x hCar
      have hxO : x.1 ∈ D_body.openImg :=
        hux ▸ (D_body.maps_to ▸ ⟨u, Metric.closedBall_subset_ball (by norm_num) hu, rfl⟩)
      exact hxNot ⟨hxO, mem_ball_zero_iff.mpr (hnorm.trans_lt hsmid_gt)⟩
    · rcases Set.mem_iUnion.mp hFor with ⟨m, hm⟩
      dsimp only [F_for] at hm; split_ifs at hm with hml
      · exact hm
      · exact Set.disjoint_left.mp (m2.hW'_foreign_bodyPunc l m (Ne.symm hml)) hm hCar
  have hGap : ∃ ρ_gap : ℝ, cliffR0 ^ 2 < ρ_gap ∧ ∀ z ∈ K_bad, ρ_gap ≤ cliffRhoSq z := by
    by_cases hne : K_bad.Nonempty
    · obtain ⟨zmin, hzmin, hmin⟩ := hKbad_cpt.exists_isMinOn hne continuous_cliffRhoSq.continuousOn
      exact ⟨cliffRhoSq zmin, hKbad_gt zmin hzmin, fun z hz => hmin hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨cliffR0 ^ 2 + 1, by linarith, fun z hz => by rw [hne] at hz; exact hz.elim⟩
  obtain ⟨ρ_gap, hρgap_gt, hρgap_le⟩ := hGap
  let r_ext : ℝ := min (s_mid * r_eff) (Real.sqrt ((cliffR0 ^ 2 + ρ_gap) / 2))
  have hrext_gt : cliffR0 < r_ext := by
    refine lt_min ?_ ?_
    · have := (div_lt_iff₀ hreff_pos).mp hsmid_gt; linarith
    · calc cliffR0 = Real.sqrt (cliffR0 ^ 2) := (Real.sqrt_sq cliffR0_pos.le).symm
        _ < Real.sqrt ((cliffR0 ^ 2 + ρ_gap) / 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hrext_pos : 0 < r_ext := cliffR0_pos.trans hrext_gt
  have hrext_le_smid : r_ext ≤ s_mid * r_eff := min_le_left _ _
  have hrext_le_reff : r_ext ≤ r_eff := hrext_le_smid.trans (by nlinarith)
  have hrext_sq_lt_gap : r_ext ^ 2 < ρ_gap := by
    have h1 : r_ext ≤ Real.sqrt ((cliffR0 ^ 2 + ρ_gap) / 2) := min_le_right _ _
    have h2 : r_ext ^ 2 ≤ (cliffR0 ^ 2 + ρ_gap) / 2 := by
      calc r_ext ^ 2 ≤ (Real.sqrt ((cliffR0 ^ 2 + ρ_gap) / 2)) ^ 2 := sq_le_sq' (by linarith) h1
        _ = (cliffR0 ^ 2 + ρ_gap) / 2 := Real.sq_sqrt (by linarith [sq_nonneg cliffR0])
    linarith
  let s : ℝ := r_ext / r_eff
  have hs0 : 0 < s := div_pos hrext_pos hreff_pos
  have hs1 : s ≤ 1 := (div_le_one hreff_pos).mpr hrext_le_reff
  let D_ext : EmbeddedDisc2D := D_body.rescale hs0 hs1
  refine ⟨r_ext, D_ext, hrext_gt, hrext_le_reff, (D_body.rescale_disc_subset hs0 hs1).trans hD_sub,
    ?_, ?_, ?_⟩
  · intro u hu
    have hsu : s • u ∈ Metric.closedBall (0 : Euc 2) 1 := by
      rw [mem_closedBall_zero_iff] at hu ⊢
      rw [norm_smul, Real.norm_of_nonneg hs0.le]; nlinarith [norm_nonneg u]
    change discCoreMap4D (m2.W' l) (D_body.φ (s • u)) = _
    rw [hD_param (s • u) hsu]
    congr 1; ext i; fin_cases i <;> simp [sub24NeckQuarterPt, s, r_eff] <;> ring
  · intro x z hz2 hrho hEq
    have hxV : x.1 ∈ V_mid := by
      by_contra hnot
      exact absurd (hρgap_le z ⟨hz2, Or.inl ⟨x, hnot, hEq⟩⟩) (by linarith)
    let v : Euc 2 := D_body.φ_inv x.1
    have hv_cl : v ∈ Metric.closedBall (0 : Euc 2) 1 :=
      mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hxV.2).le.trans hsmid_lt1.le)
    have hxv : D_body.φ v = x.1 := D_body.right_inv x.1 hxV.1
    have hpar := hD_param v hv_cl
    rw [hxv, discCoreMap4D_eq_core (m2.W' l) x] at hpar
    have hq_props := sub24NeckQuarterPt_props hreff_pos le_rfl ((mem_closedBall_zero_iff.mp hv_cl).trans (by norm_num))
    have hzq : z = sub24NeckQuarterPt r_eff v :=
      hC_inj4 (Metric.closedBall_subset_closedBall (by norm_num) hz2)
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hq_props.2.1))
        (hEq.symm.trans hpar)
    have hrho_v : r_eff ^ 2 * ‖v‖ ^ 2 ≤ r_ext ^ 2 := by rw [← hq_props.2.2, ← hzq]; exact hrho
    have hv_le_s : ‖v‖ ≤ s := by
      have hsq : ‖v‖ ^ 2 ≤ s ^ 2 := by
        dsimp only [s]; rw [div_pow, le_div_iff₀ (sq_pos_of_pos hreff_pos)]; linarith
      nlinarith [norm_nonneg v, hs0]
    refine ⟨s⁻¹ • v, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le),
        inv_mul_le_iff₀ hs0]
      linarith
    · change D_body.φ (s • (s⁻¹ • v)) = x.1
      rw [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul, hxv]
  · intro m hml x z hz2 hrho hEq
    have hzK : z ∈ K_bad := ⟨hz2, Or.inr (Set.mem_iUnion.mpr ⟨m, by
      dsimp only [F_for]; split_ifs with h
      · exact (hml h).elim
      · exact ⟨x, hEq⟩⟩)⟩
    linarith [hρgap_le z hzK]

end ExtendedBodyDiscShrink

section ExtraDef

/-- Extended Stage-3 clean extra bundle augmenting `SwarmP1AStage3ExtraFull` with `bandStart = 7/16`
and the explicit super-thickening radius `r_ext > cliffR0` (`≤ 9/64`) and parametrized smooth
`EmbeddedDisc2D` `D_ext ⊆ ball 0 (7/16)` from closed Frontier #2. -/
structure Sub24NeckStage3Extra
    (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (Qv : P1APreparedStage3Output_v5 η_fill P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) : Prop where
  toFull : SwarmP1AStage3ExtraFull η_fill P Qv hLift
  bandStart_eq : ∀ l : Qv.Q.S.κ, Qv.Q.bandStart l = 7 / 16
  body_ext_disc : ∀ l : Qv.Q.S.κ,
    ∃ (r_ext : ℝ) (D_ext : EmbeddedDisc2D),
      cliffR0 < r_ext ∧ r_ext ≤ 9 / 64 ∧
      D_ext.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        discCoreMap4D (Qv.Q.S.whitney l) (D_ext.φ u) =
          (Qv.Q.cornerChart l).chart.scaledEmbed (sub24NeckQuarterPt r_ext u)) ∧
      (∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2, cliffRhoSq z ≤ r_ext ^ 2 →
        (Qv.Q.S.whitney l).core x = (Qv.Q.cornerChart l).chart.scaledEmbed z →
        x.1 ∈ D_ext.disc) ∧
      (∀ m : Qv.Q.S.κ, m ≠ l → ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2,
        cliffRhoSq z ≤ r_ext ^ 2 →
        (Qv.Q.S.whitney m).core x ≠ (Qv.Q.cornerChart l).chart.scaledEmbed z)

/-- `ExtraPred` wrapper for `P1AWhitneyCompletionWithExtraHyp` / `swarmP1AExtra_hP1A_v3_of_extra`. -/
def Sub24NeckStage3ExtraPred : P1AStage3ExtraPred :=
  fun η_fill _ _ _ _ _ _ _ _ P Qv hLift => Sub24NeckStage3Extra η_fill P Qv hLift

/-- On `D_ext.disc`, `W_l.core` hits every quarter point with `cliffRhoSq ≤ r_ext²`. -/
lemma sub24Neck_extDisc_covers_quarter
    {η : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    (l : Qv.Q.S.κ) {r_ext : ℝ} {D_ext : EmbeddedDisc2D}
    (hr0 : 0 < r_ext)
    (hD_sub : D_ext.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16))
    (hParam : ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      discCoreMap4D (Qv.Q.S.whitney l) (D_ext.φ u) =
        (Qv.Q.cornerChart l).chart.scaledEmbed (sub24NeckQuarterPt r_ext u))
    {z : Euc4} (hzQ : z ∈ DiffTop.ModelWhitneyQuarter) (hrho : cliffRhoSq z ≤ r_ext ^ 2) :
    ∃ x : ClosedD2, x.1 ∈ D_ext.disc ∧
      (Qv.Q.S.whitney l).core x = (Qv.Q.cornerChart l).chart.scaledEmbed z := by
  have hz0_nn : 0 ≤ z 0 := hzQ.1
  have hz1_0 : z 1 = 0 := hzQ.2.1
  have hz2_nn : 0 ≤ z 2 := hzQ.2.2.1
  have hz3_0 : z 3 = 0 := hzQ.2.2.2
  have hfst : ‖euc4FstCLM z‖ = z 0 := by
    have hsq : ‖euc4FstCLM z‖ ^ 2 = (z 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4ToEuc2Prod, hz1_0, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (euc4FstCLM z)]
  have hsnd : ‖euc4SndCLM z‖ = z 2 := by
    have hsq : ‖euc4SndCLM z‖ ^ 2 = (z 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc4SndCLM, euc4ToEuc2Prod, hz3_0, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (euc4SndCLM z)]
  unfold cliffRhoSq at hrho; rw [hfst, hsnd] at hrho
  let u : Euc 2 := WithLp.toLp 2 ![r_ext⁻¹ * (z 0 - 1), r_ext⁻¹ * (z 2 - 1)]
  have hu_cl : u ∈ Metric.closedBall (0 : Euc 2) 1 := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖u‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [u, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (r_ext⁻¹ * (z 0 - 1)) ^ 2 + (r_ext⁻¹ * (z 2 - 1)) ^ 2 =
          ((z 0 - 1) ^ 2 + (z 2 - 1) ^ 2) / r_ext ^ 2 := by field_simp [hr0.ne']
      rw [h1, div_le_one (sq_pos_of_pos hr0)]
      exact hrho
    nlinarith [norm_nonneg u]
  have hmemD : D_ext.φ u ∈ D_ext.disc := ⟨u, hu_cl, rfl⟩
  have hcl : D_ext.φ u ∈ ClosedD2 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hD_sub hmemD))
  refine ⟨⟨D_ext.φ u, hcl⟩, hmemD, ?_⟩
  rw [← discCoreMap4D_eq_core, hParam u hu_cl]
  congr 1; ext i; fin_cases i
  · change 1 + r_ext * (r_ext⁻¹ * (z 0 - 1)) = z 0; field_simp [hr0.ne']; ring
  · exact hz1_0.symm
  · change 1 + r_ext * (r_ext⁻¹ * (z 2 - 1)) = z 2; field_simp [hr0.ne']; ring
  · exact hz3_0.symm

/-- No genuine double point of ANY Whitney disc lies in `C_l.scaledEmbed '' {cliffRhoSq ≤ r_ext²}`. -/
lemma sub24Neck_no_dp_in_extDisc
    {η : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    (l : Qv.Q.S.κ) {r_ext : ℝ} {D_ext : EmbeddedDisc2D}
    (hr0 : 0 < r_ext) (hrle : r_ext ≤ 9 / 64)
    (hParam : ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      discCoreMap4D (Qv.Q.S.whitney l) (D_ext.φ u) =
        (Qv.Q.cornerChart l).chart.scaledEmbed (sub24NeckQuarterPt r_ext u))
    (hOwn : ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2, cliffRhoSq z ≤ r_ext ^ 2 →
      (Qv.Q.S.whitney l).core x = (Qv.Q.cornerChart l).chart.scaledEmbed z → x.1 ∈ D_ext.disc)
    (hFor : ∀ m : Qv.Q.S.κ, m ≠ l → ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2,
      cliffRhoSq z ≤ r_ext ^ 2 →
      (Qv.Q.S.whitney m).core x ≠ (Qv.Q.cornerChart l).chart.scaledEmbed z)
    {k m : Qv.Q.S.κ} {x y : ClosedD2} (hne : (k, x) ≠ (m, y))
    (hHit : (Qv.Q.S.whitney k).core x = (Qv.Q.S.whitney m).core y)
    {z : Euc4} (hz2 : z ∈ Metric.closedBall (0 : Euc4) 2) (hrho : cliffRhoSq z ≤ r_ext ^ 2) :
    (Qv.Q.S.whitney k).core x ≠ (Qv.Q.cornerChart l).chart.scaledEmbed z := by
  intro hEq
  by_cases hkl : k = l
  · subst hkl
    by_cases hml : m = k
    · subst hml
      have hxD : x.1 ∈ D_ext.disc := hOwn x z hz2 hrho hEq
      have hyD : y.1 ∈ D_ext.disc := hOwn y z hz2 hrho (hHit.symm.trans hEq)
      rcases hxD with ⟨u, hu, hux⟩
      rcases hyD with ⟨v, hv, hvy⟩
      have h1 : (Qv.Q.S.whitney m).core x =
          (Qv.Q.cornerChart m).chart.scaledEmbed (sub24NeckQuarterPt r_ext u) := by
        rw [← discCoreMap4D_eq_core, ← hux]; exact hParam u hu
      have h2 : (Qv.Q.S.whitney m).core y =
          (Qv.Q.cornerChart m).chart.scaledEmbed (sub24NeckQuarterPt r_ext v) := by
        rw [← discCoreMap4D_eq_core, ← hvy]; exact hParam v hv
      have hu4 : sub24NeckQuarterPt r_ext u ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          (sub24NeckQuarterPt_props hr0 hrle ((mem_closedBall_zero_iff.mp hu).trans (by norm_num))).2.1)
      have hv4 : sub24NeckQuarterPt r_ext v ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          (sub24NeckQuarterPt_props hr0 hrle ((mem_closedBall_zero_iff.mp hv).trans (by norm_num))).2.1)
      have hqEq := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
        hu4 hv4 (h1.symm.trans (hHit.trans h2))
      have huv : u = v := by
        ext i; fin_cases i
        · change u 0 = v 0
          have h0 := congrArg (fun w : Euc4 => w 0) hqEq
          dsimp only [sub24NeckQuarterPt] at h0; simp only [Matrix.cons_val_zero] at h0
          exact mul_left_cancel₀ hr0.ne' (by linarith)
        · change u 1 = v 1
          have h2' := congrArg (fun w : Euc4 => w 2) hqEq
          dsimp only [sub24NeckQuarterPt] at h2'
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2'
          exact mul_left_cancel₀ hr0.ne' (by linarith)
      exact hne (Prod.ext rfl (Subtype.ext (hux.symm.trans (by rw [huv, hvy]))))
    · exact hFor m hml y z hz2 hrho (hHit.symm.trans hEq)
  · exact hFor k hkl x z hz2 hrho hEq

end ExtraDef

#print axioms sub24Neck_exists_ext_bodyDisc
#print axioms sub24Neck_extDisc_covers_quarter
#print axioms sub24Neck_no_dp_in_extDisc

end Poincare4DModern.Core
