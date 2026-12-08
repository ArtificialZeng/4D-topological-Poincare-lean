/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_06_RealWallChartRegularityAndInjOn4D

/-!
# Path Alpha `V3B` Real-Wall Chart Shift/Scale Identities & `K_obs` Collar Clearance (`SwFPatch_01A2`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01A2_RealWallKobsClear4D`)

Compact (`<12 KB`) real-wall helper built directly on compiled `Sub24Seal_06`
(`sub24Seal06_realWallChart_regular_embedding`, `sub24Seal06_realWallChart_signedNormal_regular_embedding`):
1. **`swFPatch_realWallChart_shift_n1`** & **`swFPatch_realWallChart_scale_e`**:
   exact `n₁`-shift and `e`-scaling reindexing identities for `swCaseAAltRealWallChart`.
2. **`swFPatch_realWallModel_r1_mem_modelThickening`**:
   proves `{r = 1, |w| ≤ 2}` maps literally into `swarmModelStage.toThickened.thickening`.
3. **`swFPatch_realWallChart_clear_Kobs`**:
   produces `δ_K ∈ (0, 1/4]` such that the full 4D collar `|r_u - 1| ≤ δ_K, |w| ≤ 2, |n₀| ≤ 2, |n₁| ≤ 1`
   strictly avoids `stage3WhitneyObstacle P Qv.Q.S.F'`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section RealWallKobs

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Exact `n₁`-shift reindexing identity for `swCaseAAltRealWallModel`. -/
lemma swFPatch_realWallModel_shift_n1 {θ θ₀ e s r_u w n₀ n₁ : ℝ}
    (hc : Real.cos (θ + e * s) ≠ 0) :
    swCaseAAltRealWallModel θ θ₀ e (WithLp.toLp 2 ![r_u, w, n₀, s + n₁]) =
      swCaseAAltRealWallModel (θ + e * s) θ₀ e
        (WithLp.toLp 2 ![r_u, w * (Real.cos (θ + e * s) / Real.cos θ), n₀, n₁]) := by
  unfold swCaseAAltRealWallModel
  dsimp only
  congr 1; congr 1; apply Prod.ext
  · rfl
  · ext i; fin_cases i
    · change w * (Real.cos (θ + e * (s + n₁)) / Real.cos θ) =
        w * (Real.cos (θ + e * s) / Real.cos θ) *
          (Real.cos (θ + e * s + e * n₁) / Real.cos (θ + e * s))
      rw [show θ + e * (s + n₁) = θ + e * s + e * n₁ by ring]
      field_simp [hc]
    · change Real.sin (θ + e * (s + n₁)) = Real.sin (θ + e * s + e * n₁)
      rw [show θ + e * (s + n₁) = θ + e * s + e * n₁ by ring]

/-- Exact `n₁`-shift reindexing identity for `swCaseAAltRealWallChart`. -/
lemma swFPatch_realWallChart_shift_n1
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ)
    {θ θ₀ e s r_u w n₀ n₁ : ℝ} (hc : Real.cos (θ + e * s) ≠ 0) :
    swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![r_u, w, n₀, s + n₁]) =
      swCaseAAltRealWallChart Qv l (θ + e * s) θ₀ e
        (WithLp.toLp 2 ![r_u, w * (Real.cos (θ + e * s) / Real.cos θ), n₀, n₁]) :=
  congrArg (Qv.Q.cornerChart l).chart.scaledEmbed (swFPatch_realWallModel_shift_n1 hc)

/-- Exact `e`-scaling identity for `swCaseAAltRealWallChart`. -/
lemma swFPatch_realWallChart_scale_e
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ)
    (θ θ₀ e ε r_u w n₀ n₁ : ℝ) :
    swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![r_u, w, ε * n₀, ε * n₁]) =
      swCaseAAltRealWallChart Qv l θ θ₀ (e * ε) (WithLp.toLp 2 ![r_u, w, n₀, n₁]) := by
  unfold swCaseAAltRealWallChart swCaseAAltRealWallModel
  dsimp only
  congr 1; congr 1; congr 1
  apply Prod.ext
  · simp [mul_assoc]
  · ext i; fin_cases i <;> simp [mul_assoc]

/-- At `r_u = 1`, every point of `swCaseAAltRealWallModel` with `|θ| ≤ 3/4, |w| ≤ 2`
lies literally inside `swarmModelStage.toThickened.thickening`! -/
lemma swFPatch_realWallModel_r1_mem_modelThickening
    {θ θ₀ e w n₀ n₁ : ℝ} (hθ : |θ| ≤ 3 / 4) (hw : |w| ≤ 2) :
    swCaseAAltRealWallModel θ θ₀ e (WithLp.toLp 2 ![1, w, n₀, n₁]) ∈
      swarmModelStage.toThickened.thickening := by
  let u_vec : Euc 2 := rotAngle2D (θ₀ + e * n₀) torusBaseE0
  have hu1 : ‖u_vec‖ = 1 := by
    dsimp [u_vec]; rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  let w₀ : ℝ := w * (Real.cos (θ + e * n₁) / Real.cos θ)
  let w₁ : ℝ := Real.sin (θ + e * n₁)
  have hcosθ_gt : (1 / 2 : ℝ) < Real.cos θ := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h2 : θ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ]
    linarith
  have hw₀_le4 : |w₀| ≤ 4 := by
    have hrat : |Real.cos (θ + e * n₁) / Real.cos θ| ≤ 2 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < Real.cos θ), div_le_iff₀ (by linarith)]
      linarith [Real.abs_cos_le_one (θ + e * n₁)]
    dsimp only [w₀]; rw [abs_mul]
    nlinarith [abs_nonneg w, abs_nonneg (Real.cos (θ + e * n₁) / Real.cos θ)]
  let θ_t : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * w₀) torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D]; simp [torusAntiE0, EuclideanSpace.norm_eq])⟩
  let φ_t : BoundaryS1 := ⟨u_vec, mem_sphere_zero_iff_norm.mpr hu1⟩
  let v_t : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * w₁) torusAntiE0,
    mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D]; simp [torusAntiE0, EuclideanSpace.norm_eq])⟩
  have hθ_punc : (θ_t, φ_t) ∈ torusPunctured2D := by
    change (1 / 16 : ℝ) ≤ ‖(θ_t : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ_t : Euc 2) - torusBaseE0‖ ^ 2
    have hcos_nn : 0 ≤ Real.cos ((1 / 8 : ℝ) * w₀) := by
      have habs : |(1 / 8 : ℝ) * w₀| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
      have hpi := Real.pi_gt_three
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp habs).1],
        by linarith [(abs_le.mp habs).2]⟩).le
    have h0 : ((θ_t : Euc 2) - torusBaseE0) 0 = -Real.cos ((1 / 8 : ℝ) * w₀) - 1 := by
      simp [θ_t, rotAngle2D, torusAntiE0, torusBaseE0]
    have hle : (1 : ℝ) ≤ ‖(θ_t : Euc 2) - torusBaseE0‖ := by
      have h := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((θ_t : Euc 2) - torusBaseE0) (0 : Fin 2)
      rw [h0] at h
      have habs : 1 ≤ |-Real.cos ((1 / 8 : ℝ) * w₀) - 1| := by
        rw [abs_of_neg (by linarith)]; linarith
      linarith
    nlinarith [sq_nonneg ‖(φ_t : Euc 2) - torusBaseE0‖, norm_nonneg ((θ_t : Euc 2) - torusBaseE0)]
  have hraw : torusThickMap θ_t.1 φ_t.1 v_t.1 ∈ modelPuncturedTorus4D :=
    ⟨((θ_t, φ_t), v_t), ⟨hθ_punc, trivial⟩, rfl⟩
  have hmem : swarmModelStage.torusMap swarmModelIdx0 (torusThickMap θ_t.1 φ_t.1 v_t.1) ∈
      swarmModelStage.toThickened.thickening := by
    rw [swarmModelStage.thickening_eq]
    exact Or.inr (Set.mem_iUnion.mpr ⟨swarmModelIdx0, _, hraw, rfl⟩)
  have hEq : swarmModelStage.torusMap swarmModelIdx0 (torusThickMap θ_t.1 φ_t.1 v_t.1) =
      swCaseAAltRealWallModel θ θ₀ e (WithLp.toLp 2 ![1, w, n₀, n₁]) := by
    change swarmPsiShift (a4CliffordTwist (torusThickMap θ_t.1 φ_t.1 v_t.1)) = _
    have hv_lt (i : Fin 2) : |v_t.1 i| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_t.1 i).trans_lt
        ((mem_closedBall_zero_iff.mp v_t.2).trans_lt (by norm_num))
    rw [a4CliffordTwist_torusThickMap (mem_sphere_zero_iff_norm.mp θ_t.2)
      (mem_sphere_zero_iff_norm.mp φ_t.2) (hv_lt 0) (hv_lt 1)]
    have hv0 : v_t.1 0 = -Real.cos (w₁ / 8) := by
      simp [v_t, rotAngle2D, torusAntiE0, div_eq_mul_inv, mul_comm]
    have hv1 : v_t.1 1 = -Real.sin (w₁ / 8) := by
      simp [v_t, rotAngle2D, torusAntiE0, div_eq_mul_inv, mul_comm]
    have hnegθ : -θ_t.1 = rotAngle2D (w₀ / 8) torusBaseE0 := by
      ext i; fin_cases i <;> simp [θ_t, rotAngle2D, torusAntiE0, torusBaseE0, div_eq_mul_inv, mul_comm]
    have hr1_pos : 0 < 1 - (Real.cos (w₁ / 8) + Real.sin (w₁ / 8)) / 64 := by
      have c1 := (abs_le.mp (Real.abs_cos_le_one (w₁ / 8))).2
      have s1 := (abs_le.mp (Real.abs_sin_le_one (w₁ / 8))).2
      linarith
    have hr2_pos : 0 < 1 - (Real.cos (w₁ / 8) - Real.sin (w₁ / 8)) / 64 := by
      have c1 := (abs_le.mp (Real.abs_cos_le_one (w₁ / 8))).2
      have s1 := (abs_le.mp (Real.abs_sin_le_one (w₁ / 8))).1
      linarith
    unfold swarmPsiShift swCaseAAltRealWallModel swarmMeridianBExt
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, hv0, hv1, hnegθ,
      show 1 + (-Real.cos (w₁ / 8) + -Real.sin (w₁ / 8)) / 64 =
        1 - (Real.cos (w₁ / 8) + Real.sin (w₁ / 8)) / 64 by ring,
      show 1 + (-Real.cos (w₁ / 8) - -Real.sin (w₁ / 8)) / 64 =
        1 - (Real.cos (w₁ / 8) - Real.sin (w₁ / 8)) / 64 by ring]
    congr 1; apply Prod.ext
    · rw [swarmAngleShift2D_smul_rotBase hr1_pos]
      simp [w₀, w₁]
    · rw [swarmAngleShift2D_smul_pos hr2_pos]
      change (1 - (Real.cos (w₁ / 8) - Real.sin (w₁ / 8)) / 64) • swarmAngleShift2D (-u_vec) =
        (1 - (Real.cos (w₁ / 8) - Real.sin (w₁ / 8)) / 64) •
          swarmDiskShift2D (-((1 : ℝ) • u_vec))
      rw [one_smul, swarmDiskShift2D_on_sphere (by rw [norm_neg]; exact hu1)]
  rwa [← hEq]

/-- **4D Collar `K_obs` Clearance Around `r = 1` (`swFPatch_realWallChart_clear_Kobs`)**:
For any real corner `l`, `|θ| ≤ 3/4`, there exists `δ_K ∈ (0, 1/4]` such that
ALL points `swCaseAAltRealWallChart Qv l θ θ₀ e ![r_u, w, n₀, n₁]` with
`|r_u - 1| ≤ δ_K, |w| ≤ 2, |n₀| ≤ 2, |n₁| ≤ 1` strictly avoid `stage3WhitneyObstacle P Qv.Q.S.F'`! -/
theorem swFPatch_realWallChart_clear_Kobs
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) {θ θ₀ e : ℝ} (hθ : |θ| ≤ 3 / 4) :
    ∃ δ_K : ℝ, 0 < δ_K ∧ δ_K ≤ 1 / 4 ∧
      ∀ r_u w n₀ n₁ : ℝ, |r_u - 1| ≤ δ_K → |w| ≤ 2 → |n₀| ≤ 2 → |n₁| ≤ 1 →
        swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![r_u, w, n₀, n₁]) ∉
          stage3WhitneyObstacle P Qv.Q.S.F' := by
  let K_box : Set Euc4 :=
    {z : Euc4 | z 0 = 1 ∧ |z 1| ≤ 2 ∧ |z 2| ≤ 2 ∧ |z 3| ≤ 1}
  have hK_cpt : IsCompact K_box := by
    have hEq : K_box = (EuclideanSpace.equiv (Fin 4) ℝ).symm ''
        Set.pi Set.univ (fun i : Fin 4 =>
          match i with
          | 0 => Set.Icc (1 : ℝ) 1
          | 1 => Set.Icc (-2 : ℝ) 2
          | 2 => Set.Icc (-2 : ℝ) 2
          | 3 => Set.Icc (-1 : ℝ) 1) := by
      ext z; constructor
      · intro hz
        refine ⟨fun i => z i, fun i _ => ?_, by ext i; rfl⟩
        fin_cases i
        · exact ⟨hz.1.ge, hz.1.le⟩
        · exact abs_le.mp hz.2.1
        · exact abs_le.mp hz.2.2.1
        · exact abs_le.mp hz.2.2.2
      · rintro ⟨f, hf, rfl⟩
        exact ⟨le_antisymm (hf 0 trivial).2 (hf 0 trivial).1,
          abs_le.mpr (hf 1 trivial), abs_le.mpr (hf 2 trivial), abs_le.mpr (hf 3 trivial)⟩
    rw [hEq]
    exact (isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous
  let U_open : Set Euc4 :=
    {z : Euc4 | |z 0| < 3 / 2} ∩
      (swCaseAAltRealWallChart Qv l θ θ₀ e ⁻¹' (stage3WhitneyObstacle P Qv.Q.S.F')ᶜ)
  have hCont_band : ContinuousOn (swCaseAAltRealWallChart Qv l θ θ₀ e) {z : Euc4 | |z 0| < 3 / 2} :=
    (((Qv.Q.cornerChart l).chart.scaledEmbed_contMDiffOn (Qv.Q.cornerChart l).scale_four.le).continuousOn.comp
      (swCaseAAltRealWallModel_contDiff θ θ₀ e).continuous.continuousOn
      fun z hz => Metric.ball_subset_closedBall
        (swCaseAAltRealWallModel_mem_ball4 θ θ₀ e z hz.le))
  have hU_open : IsOpen U_open :=
    hCont_band.isOpen_inter_preimage
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const)
      (SwarmV5Geom.v5geom_isClosed_stage3WhitneyObstacle Qv.Q.S).isOpen_compl
  have hK_sub : K_box ⊆ U_open := by
    intro z hz
    refine ⟨by change |z 0| < 3 / 2; rw [hz.1, abs_of_pos zero_lt_one]; norm_num, ?_⟩
    have hzEq : z = WithLp.toLp 2 ![1, z 1, z 2, z 3] := by
      ext i; fin_cases i; exact hz.1; rfl; rfl; rfl
    rw [hzEq]
    have hmem_body : swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![1, z 1, z 2, z 3]) ∈
        (Qv.Q.transverseSurface l).body.thickening := by
      rw [hLift.body_thickening_eq l]
      exact ⟨_, swFPatch_realWallModel_r1_mem_modelThickening hθ hz.2.1, rfl⟩
    exact Set.disjoint_left.mp (Qv.Q.transverseSurface l).body.disjoint_K hmem_body
  obtain ⟨δ, hδ0, hδ_sub⟩ := hK_cpt.exists_thickening_subset_open hU_open hK_sub
  let δ_K : ℝ := min (1 / 4) (δ / 2)
  refine ⟨δ_K, lt_min (by norm_num) (half_pos hδ0), min_le_left _ _, fun r_u w n₀ n₁ hr hw hn₀ hn₁ => ?_⟩
  have hmem : WithLp.toLp 2 ![r_u, w, n₀, n₁] ∈ Metric.thickening δ K_box := by
    rw [Metric.mem_thickening_iff]
    refine ⟨WithLp.toLp 2 ![1, w, n₀, n₁], ⟨rfl, hw, hn₀, hn₁⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖(WithLp.toLp 2 ![r_u, w, n₀, n₁] : Euc4) - WithLp.toLp 2 ![1, w, n₀, n₁]‖ ^ 2 =
        |r_u - 1| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [Real.norm_eq_abs, sq_abs]
    have hn : ‖(WithLp.toLp 2 ![r_u, w, n₀, n₁] : Euc4) - WithLp.toLp 2 ![1, w, n₀, n₁]‖ = |r_u - 1| := by
      nlinarith [norm_nonneg ((WithLp.toLp 2 ![r_u, w, n₀, n₁] : Euc4) - WithLp.toLp 2 ![1, w, n₀, n₁]),
        abs_nonneg (r_u - 1)]
    rw [hn]
    exact hr.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ0))
  exact (hδ_sub hmem).2

end RealWallKobs

#print axioms swFPatch_realWallChart_shift_n1
#print axioms swFPatch_realWallChart_scale_e
#print axioms swFPatch_realWallModel_r1_mem_modelThickening
#print axioms swFPatch_realWallChart_clear_Kobs

end Poincare4DModern.Core
