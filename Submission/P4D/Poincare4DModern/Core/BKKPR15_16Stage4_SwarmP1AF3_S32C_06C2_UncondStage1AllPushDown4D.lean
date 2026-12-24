import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06C1_SmoothTransvAndBaseClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_05_Stage1AndStage2TubedPushDown4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06B2_WingCollarAnd1DSardClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module 06C2: Unconditional `b_B`-Free Stage-1 Full Push-Down (Pass 1)
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_06C2_UncondStage1AllPushDown4D`)

Completes Pass 1 of Step C (100% `v6StepDKbB Qv`-free and Obstruction-14-free, needing ZERO
`W_wing` corridors during Stage-1 clearing!):

1. **`s32c_r2bThetaAbsAlphaClamped_baseE0`**:
   `2 / 5 < r2bThetaAbsAlphaClamped torusBaseE0` (from `swarmPuncDiskDiffeo2D_baseE0`,
   `swarmParBeta_bounds`, and `r2b_absAlpha_of_rotAnti`).
2. **`s32c_stage1_torus_seam_mem_base` & `s32c_stage1_torus_gt_sixteenth_not_mem_base`**:
   Exact seam characterization `G (torusThickMap θ φ v) ∈ S1.B.swarmRetainedBase S1.ρ l ↔
   ‖θ - e₀‖² + ‖φ - e₀‖² = 1 / 16` for `(θ, φ) ∈ torusPunctured2D`, `v ∈ ClosedD2`.
3. **`s32c_stage1_clear_torus_one`**:
   Clears a single Stage-1 torus `(l, j)` (BOTH `.localFill` via `v0_stage1_localFill_collar_clear_capBdy`
   + `s32c_trimmed_torus_transverse_pushdown_cap` AND `.parallelTorus` via `R2B_05B3B.r2b_parTorus_clear_wall_bB_free`
   + `R2B_05B4B1.r2b_parTorus_trimmed_pushdown_nobB` + `R2B_05B3B.r2b_parTorus_punctured_cyl_path_to_seam`),
   using Obstruction-14-free caps `R2B_05B4A.r2b_stage1_str_torus_cap_path_uncond` + `r2b_lift_meridian_cap_radius`,
   preserving `K_outer ∪ K_same_done ∪ v6StepDKbB Qv` inside `< c * η_r2W (r p₀)`.
4. **`s32c_stage1_clear_one_label`**:
   Clears `S1.B.swarmRetainedBase S1.ρ l` (`S32C_06C1`) followed by all `j : Fin (S1.C l).g`
   (`s32c_stage1_clear_torus_one`), clearing ALL of `(S1.T l).stage.toThickened.thickening`!
5. **`s32c_stage1_pushdown_all_bB_free`**:
   Global Pass 1 push-down on raw Round-2 Whitney disc `W_raw` (in `< (1/10) * R`) over the finite
   set `F_S1 ⊆ F_S2_idx`, outputting continuous `f_stage1` in `< (1 / 4) * R`, matching `Φ_col` on
   `parabLensBdry2D`, **100% DISJOINT** from
   `v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪ K_s2_far`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Basepoint Wall Margin & Torus-Seam Characterization -/

section Stage1TorusHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- `torusBaseE0` stays far from the `.parallelTorus` wall (`2 / 5 < r2bThetaAbsAlphaClamped torusBaseE0`). -/
lemma s32c_r2bThetaAbsAlphaClamped_baseE0 :
    (2 / 5 : ℝ) < r2bThetaAbsAlphaClamped torusBaseE0 := by
  have hEq : swarmPuncDiskDiffeo2D.toEquiv torusBaseE0 =
      rotAngle2D (swarmParBeta - Real.pi) torusAntiE0 := by
    rw [swarmPuncDiskDiffeo2D_baseE0]
    ext i; fin_cases i <;>
      simp [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0, Real.cos_sub, Real.sin_sub]
  have habs : |swarmParBeta - Real.pi| < 1 / 2 :=
    abs_lt.mpr ⟨by linarith [swarmParBeta_bounds.1], by linarith [swarmParBeta_bounds.2]⟩
  have hval := (r2b_absAlpha_of_rotAnti (θ := r2bBaseE0S1) habs hEq).2
  change r2bThetaAbsAlphaClamped torusBaseE0 = |swarmParBeta - Real.pi| at hval
  rw [hval, abs_of_neg (by linarith [swarmParBeta_bounds.2])]
  linarith [swarmParBeta_bounds.2]

/-- Any `θ : BoundaryS1` with `r2bThetaAbsAlphaClamped θ.1 < 1 / 4` satisfies
`1 / 4 < ‖θ.1 - torusBaseE0‖`, and hence `(θ, φ) ∈ torusPunctured2D` for every `φ : BoundaryS1`. -/
lemma s32c_norm_sub_e0_gt_quarter_of_absAlpha_lt_quarter {θ : BoundaryS1}
    (h : r2bThetaAbsAlphaClamped θ.1 < 1 / 4) : (1 / 4 : ℝ) < ‖θ.1 - torusBaseE0‖ := by
  by_contra hle; push Not at hle
  obtain ⟨t, ht_lo, ht_hi, ht_eq⟩ := s32c_exists_angle_boundaryS1 θ
  have hθ_eq : θ.1 = rotAngle2D t torusBaseE0 := congrArg Subtype.val ht_eq.symm
  have hdist2 : 2 - 2 * Real.cos t ≤ 1 / 16 := by
    have hsq : ‖θ.1 - torusBaseE0‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [norm_nonneg (θ.1 - torusBaseE0)]
    rw [hθ_eq, r2b_rotAngle2D_dist_sq_base] at hsq; linarith
  have habs_t : |t| ≤ 63 / 250 := by
    by_contra hgt; push Not at hgt
    have hpi := Real.pi_gt_three
    have hsin_sq : Real.sin (|t| / 2) ^ 2 = (1 - Real.cos t) / 2 := by
      have h1 : Real.cos |t| = Real.cos t := Real.cos_abs t
      have h2 := Real.cos_two_mul (|t| / 2)
      rw [show 2 * (|t| / 2) = |t| by ring, h1] at h2
      have hcs := Real.cos_sq_add_sin_sq (|t| / 2)
      linarith
    have hsin_le : Real.sin (|t| / 2) ≤ 1 / 8 := by
      have hnn : 0 ≤ Real.sin (|t| / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
          have : |t| ≤ Real.pi := abs_le.mpr ⟨ht_lo, ht_hi⟩; linarith)
      nlinarith
    have hsin_gt : (1 / 8 : ℝ) < Real.sin (|t| / 2) := by
      by_cases h1 : |t| / 2 ≤ 1
      · have hcube := Real.sin_gt_sub_cube (by linarith : (0 : ℝ) < |t| / 2)
        have hd : (|t| / 2 - (|t| / 2) ^ 3 / 6) - ((63 / 500 : ℝ) - (63 / 500 : ℝ) ^ 3 / 6) =
            (|t| / 2 - 63 / 500) * (1 - ((|t| / 2) ^ 2 + (|t| / 2) * (63 / 500) + (63 / 500) ^ 2) / 6) := by ring
        have hpos2 : (0 : ℝ) < 1 - ((|t| / 2) ^ 2 + (|t| / 2) * (63 / 500) + (63 / 500) ^ 2) / 6 := by nlinarith
        nlinarith
      · push Not at h1
        have hle_pi2 : |t| / 2 ≤ Real.pi / 2 := by
          have : |t| ≤ Real.pi := abs_le.mpr ⟨ht_lo, ht_hi⟩; linarith
        have h1_pi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith
        have hmon := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], h1_pi2⟩
          ⟨by linarith [Real.pi_pos], hle_pi2⟩ h1.le
        have hs1 : (1 / 2 : ℝ) ≤ Real.sin 1 := by
          rw [← Real.sin_pi_div_six]
          exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], h1_pi2⟩ (by linarith [Real.pi_lt_four])
        linarith
    linarith
  obtain ⟨hpunc, hpinch_bd⟩ := swarmPuncDiskDiffeo2D_near_baseE0 habs_t
  rw [← hθ_eq] at hpunc
  set s : ℝ := swarmParBeta + circlePinchAngle (1 / 64) t - Real.pi
  have hs_lo : -(33 / 64 : ℝ) < s := by
    have := (abs_lt.mp hpinch_bd).1; dsimp only [s]; linarith [swarmParBeta_bounds.1]
  have hs_hi : s < -(123 / 320 : ℝ) := by
    have := (abs_lt.mp hpinch_bd).2; dsimp only [s]; linarith [swarmParBeta_bounds.2]
  have hpi := Real.pi_gt_three
  have hrot : swarmPuncDiskDiffeo2D.toEquiv θ.1 = rotAngle2D s torusAntiE0 := by
    rw [hpunc]; ext i; fin_cases i <;>
      simp [s, rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0, Real.cos_sub, Real.sin_sub]
  have hcos_pos : 0 < Real.cos s :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hx0 : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ≤ 0 := by
    rw [hrot]; simp [rotAngle2D_torusAntiE0]; linarith
  have hraw : r2bThetaRawAlpha θ.1 = s := by
    unfold r2bThetaRawAlpha; rw [hrot]
    simp only [rotAngle2D_torusAntiE0, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, neg_neg]
    exact Real.arcsin_sin (by linarith) (by linarith)
  have hcl : r2bThetaAbsAlphaClamped θ.1 = min (1 / 2 : ℝ) |s| := by
    unfold r2bThetaAbsAlphaClamped; rw [ite_eq_left hx0, hraw]
  rw [hcl, abs_of_neg (by linarith)] at h
  have : (1 / 4 : ℝ) < min (1 / 2 : ℝ) (-s) := lt_min (by norm_num) (by linarith)
  linarith

/-- Every seam point `(θ, φ) ∈ torusPuncturedBdry`, `v ∈ ClosedD2` of Stage-1 torus `(l, j)`
lies in `S1.B.swarmRetainedBase S1.ρ l`. -/
lemma s32c_stage1_torus_seam_mem_base
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {θ φ : BoundaryS1} (hbdry : (θ, φ) ∈ torusPuncturedBdry) (v : ClosedD2) :
    (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈ S1.B.swarmRetainedBase S1.ρ l := by
  let z : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨(θ, φ), hbdry⟩
  have hsp : ((S1.t l).seamParam j z).1 = (θ, φ) :=
    congrArg Subtype.val (((S1.t l).seamParam j).apply_symm_apply ⟨(θ, φ), hbdry⟩)
  let p_att : attachingRegion := ⟨(⟨z.1, Metric.sphere_subset_closedBall z.2⟩, v), z.2⟩
  have hglue := (S1.t l).hseam_glue j p_att
  change (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • z.1, v.1)) =
      (S1.t l).torusMap j (torusThickMap ((S1.t l).seamParam j z).1.1.1
        ((S1.t l).seamParam j z).1.2.1 v.1) at hglue
  rw [hsp] at hglue
  rw [← hglue]
  have hu1 : ‖(S1.C l).u j + (S1.δ l).1 j • z.1‖ ≤ 1 := by
    have := norm_add_le ((S1.C l).u j) ((S1.δ l).1 j • z.1)
    rw [norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le,
      norm_eq_one_of_boundaryS1 z, mul_one] at this
    linarith [(S1.C l).size_in (S1.δ l) j]
  let u_s : ClosedD2 := ⟨(S1.C l).u j + (S1.δ l).1 j • z.1, mem_closedBall_zero_iff.mpr hu1⟩
  refine ⟨handleToEuc4 (u_s, v), ⟨(u_s, v), fun m => ?_, rfl⟩, rfl⟩
  by_cases hmj : m = j
  · subst hmj
    change (S1.δ l).1 m ≤ ‖(S1.C l).u m + (S1.δ l).1 m • z.1 - (S1.C l).u m‖
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le,
      norm_eq_one_of_boundaryS1 z, mul_one]
  · change (S1.δ l).1 m ≤ ‖(S1.C l).u j + (S1.δ l).1 j • z.1 - (S1.C l).u m‖
    have htri := norm_sub_norm_le ((S1.C l).u j - (S1.C l).u m) (-((S1.δ l).1 j • z.1))
    rw [sub_neg_eq_add, show (S1.C l).u j - (S1.C l).u m + (S1.δ l).1 j • z.1 =
        (S1.C l).u j + (S1.δ l).1 j • z.1 - (S1.C l).u m by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le,
      norm_eq_one_of_boundaryS1 z, mul_one] at htri
    linarith [(S1.C l).size_gap (S1.δ l) (Ne.symm hmj)]

/-- Conversely, every strict-interior torus point `1/16 < ‖θ - e₀‖² + ‖φ - e₀‖²`, `v ∈ ClosedD2`
avoids `S1.B.swarmRetainedBase S1.ρ l`. -/
lemma s32c_stage1_torus_gt_sixteenth_not_mem_base
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {θ φ : BoundaryS1} (hgt : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2)
    (v : ClosedD2) :
    (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ S1.B.swarmRetainedBase S1.ρ l := by
  intro hmem
  have htor : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈
      (S1.t l).torusMap j '' modelPuncturedTorus4D :=
    ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v), ⟨hgt.le, trivial⟩, rfl⟩, rfl⟩
  have hinter : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈
      ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 ''
        {p : StandardHandle | ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
        ((S1.t l).torusMap j '' modelPuncturedTorus4D) :=
    ⟨hmem, htor⟩
  rw [(S1.t l).hbase_inter_torus j] at hinter
  rcases hinter with ⟨_, ⟨p, hp, rfl⟩, hEq⟩
  have hδ0 : 0 < (S1.δ l).1 j := (S1.C l).size_pos (S1.δ l) j
  let z : BoundaryS1 := ⟨((S1.δ l).1 j)⁻¹ • ((p.1 : Euc 2) - (S1.C l).u j), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le), hp,
      inv_mul_cancel₀ hδ0.ne']⟩
  have hp1_eq : (p.1 : Euc 2) = (S1.C l).u j + (S1.δ l).1 j • z.1 := by
    dsimp only [z]; rw [smul_smul, mul_inv_cancel₀ hδ0.ne', one_smul, add_sub_cancel]
  let p_att : attachingRegion := ⟨(⟨z.1, Metric.sphere_subset_closedBall z.2⟩, p.2), z.2⟩
  have hglue := (S1.t l).hseam_glue j p_att
  have hhandle : handleToEuc4 p = euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • z.1, p.2.1) := by
    rw [← hp1_eq]; rfl
  rw [hhandle] at hEq
  have htor_eq : (S1.t l).torusMap j (torusThickMap ((S1.t l).seamParam j z).1.1.1
      ((S1.t l).seamParam j z).1.2.1 p.2.1) = (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) :=
    hglue.symm.trans hEq
  have hz_mem : torusThickMap ((S1.t l).seamParam j z).1.1.1 ((S1.t l).seamParam j z).1.2.1 p.2.1 ∈
      modelPuncturedTorus4D :=
    ⟨(((S1.t l).seamParam j z).1, p.2), ⟨(((S1.t l).seamParam j z).2 : _).ge, trivial⟩, rfl⟩
  have hv_mem : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D :=
    ⟨((θ, φ), v), ⟨hgt.le, trivial⟩, rfl⟩
  have hz_eq := (S1.t l).htor_inj j hz_mem hv_mem htor_eq
  have hb_v : -4 < v.1 0 ∧ -4 < v.1 1 := by
    have h1 := mem_closedBall_zero_iff.mp v.2
    have h0 : |v.1 0| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v.1 0).trans h1
    have h2 : |v.1 1| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v.1 1).trans h1
    exact ⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h2).1]⟩
  have hb_p : -4 < p.2.1 0 ∧ -4 < p.2.1 1 := by
    have h1 := mem_closedBall_zero_iff.mp p.2.2
    have h0 : |p.2.1 0| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p.2.1 0).trans h1
    have h2 : |p.2.1 1| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p.2.1 1).trans h1
    exact ⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h2).1]⟩
  have hu1 := r2bTorusUnpack_torusThickMap (θ := ((S1.t l).seamParam j z).1.1)
    (φ := ((S1.t l).seamParam j z).1.2) hb_p.1 hb_p.2
  have hu2 := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hb_v.1 hb_v.2
  have hθ_eq : ((S1.t l).seamParam j z).1.1.1 = θ.1 := by
    rw [← hu1.2.2.1, hz_eq, hu2.2.2.1]
  have hφ_eq : ((S1.t l).seamParam j z).1.2.1 = φ.1 := by
    rw [← hu1.2.2.2, hz_eq, hu2.2.2.2]
  have hbd : ‖((S1.t l).seamParam j z).1.1.1 - torusBaseE0‖ ^ 2 +
      ‖((S1.t l).seamParam j z).1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := ((S1.t l).seamParam j z).2
  rw [hθ_eq, hφ_eq] at hbd
  linarith

end Stage1TorusHelpers

/-! ## Section 2: Single Stage-1 Torus & Single Label `b_B`-Free Push-Down -/

section Stage1SingleTorusAndLabel

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma s32c_stage1_radial_proj_unit_dist (v : Euc 2) (r_max : ℝ) (hr : 0 ≤ r_max) (hv : ‖v‖ ≤ 1 + r_max) :
    ∃ v' : Euc 2, ‖v'‖ ≤ 1 ∧ dist v v' ≤ r_max := by
  by_cases h1 : ‖v‖ ≤ 1
  · exact ⟨v, h1, by simpa using hr⟩
  · push Not at h1
    have hpos : 0 < ‖v‖ := by linarith
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    · rw [dist_eq_norm, show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
        Real.norm_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1.le),
        sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
      linarith

set_option maxHeartbeats 600000 in
/-- Factored compactness helper: if a closed set `K_fc` avoids `S1.B.swarmRetainedBase S1.ρ l`,
there exists `η_Q ∈ (0, 1/32)` such that `G '' ({1/16 ≤ Q ≤ 1/16 + 2 * η_Q} ×ˢ ClosedD2)` avoids `K_fc`. -/
private lemma s32c_stage1_torus_ex_etaQ
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_fc : Set M} (hKfc_cl : IsClosed K_fc)
    (hKfc_disj : Disjoint K_fc (S1.B.swarmRetainedBase S1.ρ l)) :
    ∃ η_Q : ℝ, 0 < η_Q ∧ η_Q < 1 / 32 ∧
      ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
        ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q →
        ∀ v : ClosedD2, (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ K_fc := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let mkP : (BoundaryS1 × BoundaryS1) × ClosedD2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2.1
  have hmkP_c : Continuous mkP := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  let Qfn : BoundaryS1 × BoundaryS1 → ℝ := fun q =>
    ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
  have hQfn_c : Continuous Qfn :=
    (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)
  let W_s : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) :=
    mkP ⁻¹' ((S1.t l).torusOpenDom j ∩ (S1.t l).torusMap j ⁻¹' K_fcᶜ)
  have hWs_open : IsOpen W_s :=
    (((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
      hKfc_cl.isOpen_compl).preimage hmkP_c
  let S_bad : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) :=
    {p | (1 / 16 : ℝ) ≤ Qfn p.1} ∩ W_sᶜ
  have hSbad_cpt : IsCompact S_bad :=
    isCompact_univ.of_isClosed_subset
      ((isClosed_le continuous_const (hQfn_c.comp continuous_fst)).inter hWs_open.isClosed_compl)
      (Set.subset_univ _)
  by_cases hne : S_bad.Nonempty
  · let imgQ : Set ℝ := (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => Qfn p.1) '' S_bad
    have himg_cpt : IsCompact imgQ := hSbad_cpt.image (hQfn_c.comp continuous_fst)
    obtain ⟨p_min, hp_min, hp_eq⟩ := himg_cpt.sInf_mem (hne.image _)
    have hgt : (1 / 16 : ℝ) < Qfn p_min.1 := lt_of_le_of_ne hp_min.1 fun hEq => by
      have hbd : p_min.1 ∈ torusPuncturedBdry := hEq.symm
      have hdom : mkP p_min ∈ (S1.t l).torusOpenDom j :=
        (S1.t l).htor_dom j ⟨p_min, ⟨hbd.ge, trivial⟩, rfl⟩
      have hmem : (S1.t l).torusMap j (mkP p_min) ∈ S1.B.swarmRetainedBase S1.ρ l :=
        s32c_stage1_torus_seam_mem_base Qv hLift S1 l j hbd p_min.2
      exact hp_min.2 ⟨hdom, fun hK => Set.disjoint_left.mp hKfc_disj hK hmem⟩
    let η_Q : ℝ := min (1 / 64 : ℝ) ((Qfn p_min.1 - 1 / 16) / 4)
    refine ⟨η_Q, lt_min (by norm_num) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by norm_num),
      fun θ φ hq hQle v hmem => ?_⟩
    have hnotW : ((θ, φ), v) ∉ W_s := fun hW => by
      dsimp only [W_s, mkP, Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff] at hW
      exact hW.2 hmem
    have hmem_bad : ((θ, φ), v) ∈ S_bad := ⟨hq, hnotW⟩
    have hmin_le : Qfn p_min.1 ≤ Qfn (θ, φ) := by
      dsimp only at hp_eq
      rw [hp_eq]
      exact csInf_le himg_cpt.bddBelow ⟨((θ, φ), v), hmem_bad, rfl⟩
    have hη_le : η_Q ≤ (Qfn p_min.1 - 1 / 16) / 4 := min_le_right _ _
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1 / 64, by norm_num, by norm_num, fun θ φ hq _ v hmem => ?_⟩
    have hnotW : ((θ, φ), v) ∉ W_s := fun hW => by
      dsimp only [W_s, mkP, Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff] at hW
      exact hW.2 hmem
    exact Set.eq_empty_iff_forall_notMem.mp hne ((θ, φ), v) ⟨hq, hnotW⟩

set_option maxHeartbeats 1600000 in
/-- **Obstruction-14-Free & `b_B`-Free Single Stage-1 Torus Push-Down (`s32c_stage1_clear_torus_one`)**:
Clears ANY continuous disc `f` (already avoiding `K_outer ∪ K_same_done ∪ v6StepDKbB Qv`, where
`S1.B.swarmRetainedBase S1.ρ l ⊆ K_same_done`) off Stage-1 torus `(S1.t l).torusMap j '' modelPuncturedTorus4D`
(handling BOTH `.localFill` and `.parallelTorus`!), introducing **ZERO** `v6StepDKbB Qv` hits,
fixing `Φ_col` on `parabLensBdry2D`, and staying inside `< c * η_r2W (r p₀)`! -/
theorem s32c_stage1_clear_torus_one
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {K_outer K_same_done : Set M}
    (hKout_cl : IsClosed K_outer) (hKsame_cl : IsClosed K_same_done)
    (hRet_sub_same : S1.B.swarmRetainedBase S1.ρ l ⊆ K_same_done)
    (hSame_sub_S1 : K_same_done ⊆ (S1.T l).stage.toThickened.thickening)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) (K_outer ∪ v6StepDKbB Qv))
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_outer ∪ v6StepDKbB Qv →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hTor_avoid_out : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_outer)
    (hTor_int_avoid_same : ∀ θ φ : BoundaryS1,
      (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 → ∀ v : ClosedD2,
      (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ K_same_done)
    (hS1_shell : ∀ y ∈ (S1.T l).stage.toThickened.thickening, dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hSph_shell : ∀ y ∈ Set.range (S'.sphere l).core, dist (r p₀) (r y) < c * η_r2W (r p₀))
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj_K : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_outer ∪ v6StepDKbB Qv))
    (hΦ_disj_S1 : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (S1.T l).stage.toThickened.thickening)
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {f : Euc 2 → M}
    (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f '' parabLens2D) (K_outer ∪ K_same_done ∪ v6StepDKbB Qv))
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r2W (r p₀)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D)
        (K_outer ∪ K_same_done ∪ v6StepDKbB Qv ∪ ((S1.t l).torusMap j '' modelPuncturedTorus4D)) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < c * η_r2W (r p₀)) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let U_shell : Set M := {y : M | dist (r p₀) (r y) < c * η_r2W (r p₀)}
  have hU_open : IsOpen U_shell := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  let G := (S1.t l).torusMap j
  let UG := (S1.t l).torusOpenDom j
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  let Qfn : BoundaryS1 × BoundaryS1 → ℝ := fun q =>
    ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
  have hQfn_c : Continuous Qfn :=
    (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)
  have hTor_sub_S1 : G '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]
    exact (Set.subset_iUnion (fun m => (S1.t l).torusMap m '' modelPuncturedTorus4D) j).trans Set.subset_union_right
  have hKbB_cl : IsClosed (v6StepDKbB Qv) := s32c_v6StepDKbB_isClosed Qv
  let ρ' : ℝ := ρ_c / 2
  have hρ'0 : 0 < ρ' := half_pos hρc0
  have hρ'1 : ρ' < 1 / 4 := by dsimp only [ρ']; linarith
  have hcth_sub : Metric.cthickening ρ' parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.cthickening_subset_thickening' hρc0 (half_lt_self hρc0) parabLensBdry4D
  have hth'_sub : Metric.thickening ρ' parabLensBdry4D ⊆ Metric.cthickening ρ' parabLensBdry4D :=
    Metric.thickening_subset_cthickening ρ' parabLensBdry4D
  let K_col : Set M := Φ_col '' Metric.cthickening ρ' parabLensBdry4D
  have hKcol_cl : IsClosed K_col :=
    (isCompact_parabLensBdry4D.cthickening.image_of_continuousOn (hΦ_sm.continuousOn.mono hcth_sub)).isClosed
  have hKcol_disj_S1 : Disjoint K_col (S1.T l).stage.toThickened.thickening :=
    hΦ_disj_S1.mono_left (Set.image_mono hcth_sub)
  have hKcol_disj_K : Disjoint K_col (K_outer ∪ v6StepDKbB Qv) :=
    hΦ_disj_K.mono_left (Set.image_mono hcth_sub)
  have hEx_etaQ : ∀ {f_in : Euc 2 → M}, ContinuousOn f_in parabLens2D →
      Disjoint (f_in '' parabLens2D) (S1.B.swarmRetainedBase S1.ρ l) →
      ∃ η_Q : ℝ, 0 < η_Q ∧ η_Q < 1 / 32 ∧
        ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D → Qfn (θ, φ) ≤ 1 / 16 + 2 * η_Q →
          ∀ v : ClosedD2, G (torusThickMap θ.1 φ.1 v.1) ∉ f_in '' parabLens2D ∪ K_col := fun hfin_c hfin_base =>
    s32c_stage1_torus_ex_etaQ Qv hLift S1 l j
      ((isCompact_parabLens2D.image_of_continuousOn hfin_c).isClosed.union hKcol_cl)
      (Disjoint.union_left hfin_base (hKcol_disj_S1.mono_right (by rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left)))
  -- Helper: injectivity + `UG` collar radius `ε_inj` for `torusPunctured2D ×ˢ closedBall 0 (1 + 2 * ε)`.
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t l).htor_open j) v0_isCompact_modelPuncturedTorus4D
      ((S1.t l).htor_dom j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j) ((S1.t l).htor_inj j)
  have hEx_eps_inj : ∃ ε_inj : ℝ, 0 < ε_inj ∧ ε_inj ≤ 1 / 8 ∧
      mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_inj)) ⊆
        Metric.thickening r_inj modelPuncturedTorus4D := by
    let K_0 : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
      torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) 1
    have hK0_cpt : IsCompact K_0 :=
      (isCompact_univ.of_isClosed_subset (isClosed_le continuous_const hQfn_c) (Set.subset_univ _)).prod
        (isCompact_closedBall (0 : Euc 2) 1)
    have hK0_sub : K_0 ⊆ mkT ⁻¹' Metric.thickening r_inj modelPuncturedTorus4D := by
      rintro ⟨⟨θ, φ⟩, v⟩ ⟨hq, hv⟩
      exact Metric.self_subset_thickening hrinj0 modelPuncturedTorus4D
        ⟨((θ, φ), ⟨v, hv⟩), ⟨hq, trivial⟩, rfl⟩
    obtain ⟨δ, hδ0, hδ_sub⟩ := hK0_cpt.exists_thickening_subset_open
      (Metric.isOpen_thickening.preimage hmkT_c) hK0_sub
    refine ⟨min (1 / 8 : ℝ) (δ / 4), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    obtain ⟨v', hv'1, hdv⟩ := s32c_stage1_radial_proj_unit_dist v (2 * min (1 / 8 : ℝ) (δ / 4)) (by positivity) hv_le
    refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨((θ, φ), v'), ⟨hq, mem_closedBall_zero_iff.mpr hv'1⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    have : min (1 / 8 : ℝ) (δ / 4) ≤ δ / 4 := min_le_right _ _
    linarith
  obtain ⟨ε_inj, hεinj0, hεinj8, hεinj_sub⟩ := hEx_eps_inj
  -- Helper: given `η_Q > 0` and any closed `K_av` avoided by `G '' ({Q ≥ 1/16 + η_Q/2} ×ˢ ClosedD2)`,
  -- extract `ε_tr > 0` so `G '' N_trim(ε_tr)` lies in `U_shell \ (K_av ∪ K_col)`!
  have hEx_trim_eps : ∀ {η_Q : ℝ} (_hη0 : 0 < η_Q) {K_av : Set M} (_hKav_cl : IsClosed K_av),
      (∀ θ φ : BoundaryS1, 1 / 16 + η_Q / 2 ≤ Qfn (θ, φ) → ∀ v : ClosedD2,
        G (torusThickMap θ.1 φ.1 v.1) ∉ K_av) →
      ∃ ε_tr : ℝ, 0 < ε_tr ∧ ε_tr ≤ ε_inj ∧
        G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ Qfn q} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε_tr))) ⊆ U_shell ∩ (K_av ∪ K_col)ᶜ := by
    intro η_Q hη0 K_av hKav_cl hdisj
    let S_tr : Set (BoundaryS1 × BoundaryS1) := {q | 1 / 16 + η_Q / 2 ≤ Qfn q}
    have hStr_cpt : IsCompact S_tr :=
      isCompact_univ.of_isClosed_subset (isClosed_le continuous_const hQfn_c) (Set.subset_univ _)
    let W_tr : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
      mkT ⁻¹' (UG ∩ G ⁻¹' (U_shell ∩ (K_av ∪ K_col)ᶜ))
    have hWtr_open : IsOpen W_tr :=
      (((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
        (hU_open.inter (hKav_cl.union hKcol_cl).isOpen_compl)).preimage hmkT_c
    have hK_sub : S_tr ×ˢ Metric.closedBall (0 : Euc 2) 1 ⊆ W_tr := by
      rintro ⟨⟨θ, φ⟩, v⟩ ⟨hq, hv⟩
      have hq' : 1 / 16 + η_Q / 2 ≤ Qfn (θ, φ) := hq
      have hq16 : (1 / 16 : ℝ) ≤ Qfn (θ, φ) := by linarith
      have hy_tor : G (torusThickMap θ.1 φ.1 v) ∈ G '' modelPuncturedTorus4D :=
        ⟨torusThickMap θ.1 φ.1 v, ⟨((θ, φ), ⟨v, hv⟩), ⟨hq16, trivial⟩, rfl⟩, rfl⟩
      refine ⟨(S1.t l).htor_dom j ⟨((θ, φ), ⟨v, hv⟩), ⟨hq16, trivial⟩, rfl⟩,
        hS1_shell _ (hTor_sub_S1 hy_tor), ?_⟩
      rintro (hKa | hKc)
      · exact hdisj θ φ hq ⟨v, hv⟩ hKa
      · exact Set.disjoint_left.mp hKcol_disj_S1 hKc (hTor_sub_S1 hy_tor)
    obtain ⟨δ, hδ0, hδ_sub⟩ := (hStr_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open
      hWtr_open hK_sub
    let ε_tr : ℝ := min ε_inj (δ / 4)
    refine ⟨ε_tr, lt_min hεinj0 (by positivity), min_le_left _ _, ?_⟩
    rintro _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    obtain ⟨v', hv'1, hdv⟩ := s32c_stage1_radial_proj_unit_dist v (2 * ε_tr) (by positivity) hv_le
    have hmemW : ((θ, φ), v) ∈ W_tr := hδ_sub (Metric.mem_thickening_iff.mpr
      ⟨((θ, φ), v'), ⟨hq, mem_closedBall_zero_iff.mpr hv'1⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        have : ε_tr ≤ δ / 4 := min_le_right _ _; linarith⟩)
    exact hmemW.2
  -- Split by `S1.kind l j` into `.localFill` and `.parallelTorus`!
  cases hkind_eq : S1.kind l j with
  | localFill V fill htor_eq hlr hlot hloc hfor hsm =>
    obtain ⟨ε_lf, hεlf0, _, hlf⟩ :=
      v0_stage1_localFill_collar_clear_capBdy Qv hLift S1 hKind l j V fill htor_eq hlr hlot hloc hfor hsm hkind_eq
    obtain ⟨η_Q, hηQ0, _, hηQ_seam⟩ := hEx_etaQ hf_cont (hf_disj.mono_right (hRet_sub_same.trans
      (Set.subset_union_right.trans Set.subset_union_left)))
    let K_av : Set M := K_outer ∪ K_same_done ∪ v6StepDKbB Qv
    have hKav_cl : IsClosed K_av := (hKout_cl.union hKsame_cl).union hKbB_cl
    obtain ⟨ε_tr, hεtr0, hεtr_inj, hNtrim_ok⟩ := hEx_trim_eps hηQ0 hKav_cl (fun θ φ hq v hmem => by
      have hq16 : (1 / 16 : ℝ) ≤ Qfn (θ, φ) := by linarith
      have hy_tor : G (torusThickMap θ.1 φ.1 v.1) ∈ G '' modelPuncturedTorus4D :=
        ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v), ⟨hq16, trivial⟩, rfl⟩, rfl⟩
      rcases hmem with (hKo | hKs) | hKb
      · exact Set.disjoint_left.mp hTor_avoid_out hy_tor hKo
      · exact hTor_int_avoid_same θ φ (by linarith) v hKs
      · have hlf0 := (hlf (min ε_lf ε_inj) (lt_min hεlf0 hεinj0) (min_le_left _ _)).2.2
        have hsub : v6StepDKbB Qv ⊆ v0AllCapBdy Qv := by
          rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
          exact Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩
        exact Set.disjoint_left.mp hlf0
          ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v.1), ⟨hq16, mem_closedBall_zero_iff.mpr
            (by linarith [mem_closedBall_zero_iff.mp v.2, lt_min hεlf0 hεinj0])⟩, rfl⟩, rfl⟩
          (hsub hKb))
    let ε : ℝ := min ε_tr ε_lf
    have hε0 : 0 < ε := lt_min hεtr0 hεlf0
    have hε_tr : ε ≤ ε_tr := min_le_left _ _
    have hε_inj : ε ≤ ε_inj := hε_tr.trans hεtr_inj
    have hε_half : ε < 1 / 2 := by linarith
    have hFull_sub : mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ UG :=
      ((Set.image_mono (Set.prod_mono Set.Subset.rfl (Metric.closedBall_subset_closedBall (by linarith)))).trans
        hεinj_sub).trans hrinj_sub
    have hFull_inj : Set.InjOn G (mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) :=
      hrinj.mono ((Set.image_mono (Set.prod_mono Set.Subset.rfl
        (Metric.closedBall_subset_closedBall (by linarith)))).trans hεinj_sub)
    let K_seam : Set M := G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧ Qfn q ≤ 1 / 16 + 2 * η_Q} ×ˢ
      Metric.closedBall (0 : Euc 2) 1))
    have hKseam_cl : IsClosed K_seam := by
      have hS_cpt : IsCompact {q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧ Qfn q ≤ 1 / 16 + 2 * η_Q} :=
        isCompact_univ.of_isClosed_subset
          ((isClosed_le continuous_const hQfn_c).inter (isClosed_le hQfn_c continuous_const)) (Set.subset_univ _)
      refine ((hS_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image hmkT_c |>.image_of_continuousOn
        (((S1.t l).htor_cd j).continuousOn.mono ?_)).isClosed
      rintro _ ⟨⟨q, v⟩, ⟨⟨hq, _⟩, hv⟩, rfl⟩
      exact hFull_sub ⟨(q, v), ⟨hq, Metric.closedBall_subset_closedBall (by linarith) hv⟩, rfl⟩
    let S_cov : Set (BoundaryS1 × BoundaryS1) := {q | 1 / 16 + η_Q ≤ Qfn q}
    have hScov_cpt : IsCompact S_cov :=
      isCompact_univ.of_isClosed_subset (isClosed_le continuous_const hQfn_c) (Set.subset_univ _)
    obtain ⟨B_tr, surf_tr, hsurf_sm, hsurf_cov⟩ :=
      r2b_torus_local_transv_cover ((S1.t l).htor_open j) ((S1.t l).htor_cd j) hScov_cpt fun q hq =>
        hFull_sub ⟨(q, 0), ⟨by change (1 / 16 : ℝ) ≤ Qfn q; linarith [show 1 / 16 + η_Q ≤ Qfn q from hq],
          mem_closedBall_zero_iff.mpr (by simp; linarith)⟩, rfl⟩
    let Q_core : Set M := G '' ((fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' S_cov)
    have hQcore_cl : IsClosed Q_core := by
      have hc : Continuous (fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) :=
        hmkT_c.comp (continuous_id.prodMk continuous_const)
      refine ((hScov_cpt.image hc).image_of_continuousOn (((S1.t l).htor_cd j).continuousOn.mono ?_)).isClosed
      rintro _ ⟨q, hq, rfl⟩
      exact hFull_sub ⟨(q, 0), ⟨by change (1 / 16 : ℝ) ≤ Qfn q; linarith [show 1 / 16 + η_Q ≤ Qfn q from hq],
        mem_closedBall_zero_iff.mpr (by simp; linarith)⟩, rfl⟩
    have hΦ'_disj_Kfull : Disjoint (Φ_col '' Metric.thickening ρ' parabLensBdry4D) (K_av ∪ K_seam) := by
      rw [Set.disjoint_left]; rintro y hy (((hKo | hKs) | hKb) | ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hq, hqle⟩, hv⟩, rfl⟩, rfl⟩)
      · exact Set.disjoint_left.mp hKcol_disj_K (Set.image_mono hth'_sub hy) (Or.inl hKo)
      · exact Set.disjoint_left.mp hKcol_disj_S1 (Set.image_mono hth'_sub hy) (hSame_sub_S1 hKs)
      · exact Set.disjoint_left.mp hKcol_disj_K (Set.image_mono hth'_sub hy) (Or.inr hKb)
      · exact hηQ_seam θ φ hq hqle ⟨v, hv⟩ (Or.inr (Set.image_mono hth'_sub hy))
    have hΦ'_disj_Q : Disjoint (Φ_col '' Metric.thickening ρ' parabLensBdry4D) Q_core := by
      rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨θ, φ⟩, hq, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp hKcol_disj_S1 (Set.image_mono hth'_sub hy)
        (hTor_sub_S1 ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩),
          ⟨by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith [show 1 / 16 + η_Q ≤ Qfn (θ, φ) from hq], trivial⟩, rfl⟩, rfl⟩)
    obtain ⟨f_sm, U_f, hUf_open, hLens_Uf, hf_cd, hf_sm_bdry, hf_sm_disj, hf_sm_shell, hf_sm_tr, -⟩ :=
      s32c_resmooth_transv_on_lens P.continuous_r hc hL hcL hη_lip (hKav_cl.union hKseam_cl)
        hρ'0 hρ'1
        (hΦ_sm.mono (hth'_sub.trans hcth_sub))
        (hΦ_inj.mono (hth'_sub.trans hcth_sub))
        (fun z hz => hΦ_bij z (hcth_sub (hth'_sub hz)))
        hΦ'_disj_Kfull
        (fun y hy => hΦ_shell y (Set.image_mono (hth'_sub.trans hcth_sub) hy))
        hf_cont hf_bdry
        (Disjoint.union_right hf_disj (by
          rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hq, hqle⟩, hv⟩, rfl⟩, rfl⟩
          exact hηQ_seam θ φ hq hqle ⟨v, hv⟩ (Or.inl hy)))
        hf_shell zero_lt_one hQcore_cl hΦ'_disj_Q hsurf_sm
    have hNtrim_sub_ok : G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ Qfn q} ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell ∩ (K_av ∪ K_col)ᶜ :=
      (Set.image_mono (Set.image_mono (Set.prod_mono Set.Subset.rfl
        (Metric.closedBall_subset_closedBall (by linarith))))).trans hNtrim_ok
    obtain ⟨f', hf'_cont, hf'_bdry, hf'_disj, hf'_shell, -⟩ :=
      s32c_trimmed_torus_transverse_pushdown_cap ((S1.t l).htor_open j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j)
        hηQ0 hε0 hε_half hFull_sub hFull_inj hUf_open hLens_Uf hf_cd
        (K_avoid := K_av) (U_shell := U_shell)
        (hf_sm_disj.mono_right Set.subset_union_left)
        (by rintro _ ⟨p, hp, rfl⟩; exact hf_sm_shell p hp)
        (Set.disjoint_left.mpr fun _ hy hK => (hNtrim_sub_ok hy).2 (Or.inl hK))
        (fun _ hy => (hNtrim_sub_ok hy).1)
        (Set.disjoint_left.mpr fun _ ⟨p, hpB, hfp⟩ hy => (hNtrim_sub_ok hy).2 (Or.inr (by
          rw [← hfp, hf_sm_bdry p hpB]
          exact ⟨_, Metric.self_subset_cthickening parabLensBdry4D ⟨by simp, by simp, hpB.1, hpB.2⟩, rfl⟩)))
        (fun p hp θ φ v hq hqlt hEq =>
          Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
            (Or.inr ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v.1), ⟨⟨hq, by linarith⟩, v.2⟩, rfl⟩, hEq.symm⟩))
        (fun p hp θ φ hq hEq => by
          by_contra hle; push Not at hle
          exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
            (Or.inr ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), 0), ⟨⟨hq, by linarith⟩,
              mem_closedBall_self zero_le_one⟩, rfl⟩, hEq.symm⟩))
        (fun p hp θ φ hq hEq => by
          have hqgt : 1 / 16 + η_Q < Qfn (θ, φ) := by
            by_contra hle; push Not at hle
            exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
              (Or.inr ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), 0), ⟨⟨hq, by linarith⟩,
                mem_closedBall_self zero_le_one⟩, rfl⟩, hEq.symm⟩)
          exact hsurf_cov f_sm p (hf_sm_tr p hp ⟨torusThickMap θ.1 φ.1 0, ⟨(θ, φ), hqgt.le, rfl⟩, hEq.symm⟩)
            θ φ hqgt.le)
        (fun θ φ hqgt => by
          obtain ⟨_, _, _, γ, _, _, _, _, _, _, _, _, _, hγ0, hγ1, hγ_mem⟩ := s32c_puncturedTorus_path_to_seam θ φ (by
            change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith)
          have hSmall := r2b_stage1_str_torus_cap_path_uncond Qv hLift ownProbe S1 hS1_own S2_r1 S' l j
            γ hγ_mem hγ1 (hKout_cl.union hKbB_cl) hU_open hSph_avoid (fun y hy => hSph_shell y hy)
            hBase_avoid_noOwn (fun y hy => hS1_shell y hy) (fun s v hmem => by
              have hy_tor : G (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∈ G '' modelPuncturedTorus4D :=
                ⟨torusThickMap (γ s).1.1 (γ s).2.1 v.1, ⟨(γ s, v), ⟨hγ_mem s, trivial⟩, rfl⟩, rfl⟩
              rcases hmem with hKo | hKb
              · exact Set.disjoint_left.mp hTor_avoid_out hy_tor hKo
              · have hlf0 := (hlf ε hε0 (min_le_right _ _)).2.2
                have hsub : v6StepDKbB Qv ⊆ v0AllCapBdy Qv := by
                  rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
                  exact Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩
                exact Set.disjoint_left.mp hlf0
                  ⟨torusThickMap (γ s).1.1 (γ s).2.1 v.1, ⟨(γ s, v.1), ⟨hγ_mem s,
                    mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp v.2])⟩, rfl⟩, rfl⟩
                  (hsub hKb))
          have hcap_res := r2b_lift_meridian_cap_radius
            (G_rad := fun s w => G (torusThickMap θ.1 φ.1 (min s (1 + ε) • w.1)))
            (K_bad := K_av ∪ G '' modelPuncturedTorus4D) (U_shell := U_shell) ?_ hε0 ?_ ?_
          · rcases hcap_res with ⟨D, hDb, hDd, hDs⟩
            exact ⟨D, fun w => by simpa [min_self] using hDb w, hDd, hDs⟩
          · intro ε₁ ε₂ hε₁0 hε₁₂
            have ht_c : Continuous (fun p : unitInterval × BoundaryS1 =>
                min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε)) :=
              ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
                ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).min continuous_const)
            have hv_c : Continuous (fun p : unitInterval × BoundaryS1 =>
                min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) • p.2.1) :=
              ht_c.smul (continuous_subtype_val.comp continuous_snd)
            have harg : Continuous (fun p : unitInterval × BoundaryS1 =>
                torusThickMap θ.1 φ.1 (min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) • p.2.1)) :=
              hmkT_c.comp ((continuous_const (y := (θ, φ))).prodMk hv_c)
            exact ((S1.t l).htor_cd j).continuousOn.comp_continuous harg fun p =>
              hFull_sub ⟨((θ, φ), _), ⟨by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith,
                mem_closedBall_zero_iff.mpr (by
                  have hpos_m : 0 ≤ min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) :=
                    le_min (by nlinarith [p.1.2.1, p.1.2.2]) (by linarith)
                  rw [norm_smul, norm_eq_one_of_boundaryS1 p.2, mul_one, Real.norm_of_nonneg hpos_m]
                  exact (min_le_right _ _).trans (by linarith))⟩, rfl⟩
          · obtain ⟨ε₀, hε₀0, hD⟩ := hSmall
            refine ⟨min ε₀ ε, lt_min hε₀0 hε0, fun ε' hε'0 hε'le => ?_⟩
            obtain ⟨D, hDb, hDd, hDs⟩ := hD ε' hε'0 (hε'le.trans (min_le_left _ _))
            have hmin_eq : min (1 + ε') (1 + ε) = 1 + ε' := min_eq_left (by linarith [hε'le.trans (min_le_right _ _)])
            refine ⟨D, fun w => by simpa [hγ0, hmin_eq, G] using hDb w, hDd.mono_right ?_, hDs⟩
            rintro y (((hKo | hKs) | hKb) | hT)
            · exact Or.inl (Or.inl hKo)
            · exact Or.inr (hSame_sub_S1 hKs)
            · exact Or.inl (Or.inr hKb)
            · exact Or.inr (hTor_sub_S1 hT)
          · intro s hs1 hs_le w
            rw [min_eq_left hs_le]
            have hns : ‖s • w.1‖ = s := by
              rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
            have hok := hNtrim_sub_ok ⟨torusThickMap θ.1 φ.1 (s • w.1),
              ⟨((θ, φ), s • w.1), ⟨by change 1 / 16 + η_Q / 2 ≤ Qfn (θ, φ); linarith,
                mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩, rfl⟩
            refine ⟨?_, hok.1⟩
            rintro (hKa | ⟨_, ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hq', _⟩, rfl⟩, hEq⟩)
            · exact hok.2 (Or.inl hKa)
            · have hz_eq := hFull_inj
                ⟨((θ', φ'), v'.1), ⟨hq', mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp v'.2])⟩, rfl⟩
                ⟨((θ, φ), s • w.1), ⟨by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith,
                  mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩ hEq
              have hb1 : -4 < v'.1 0 ∧ -4 < v'.1 1 := by
                have h1 := mem_closedBall_zero_iff.mp v'.2
                exact ⟨by linarith [(abs_le.mp (show |v'.1 0| ≤ 1 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v'.1 0).trans h1)).1],
                  by linarith [(abs_le.mp (show |v'.1 1| ≤ 1 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v'.1 1).trans h1)).1]⟩
              have hb2 : -4 < (s • w.1) 0 ∧ -4 < (s • w.1) 1 := by
                have h1 : ‖s • w.1‖ ≤ 2 := by rw [hns]; linarith
                exact ⟨by linarith [(abs_le.mp (show |(s • w.1) 0| ≤ 2 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (s • w.1) 0).trans h1)).1],
                  by linarith [(abs_le.mp (show |(s • w.1) 1| ≤ 2 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (s • w.1) 1).trans h1)).1]⟩
              have hu1 := r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ') hb1.1 hb1.2
              have hu2 := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hb2.1 hb2.2
              have hv_eq : v'.1 = s • w.1 := by dsimp only [mkT] at hz_eq; rw [← hu1.2.1, hz_eq, hu2.2.1]
              have hv1 := mem_closedBall_zero_iff.mp v'.2
              rw [hv_eq, hns] at hv1; linarith)
    exact ⟨f', hf'_cont, fun p hpB => (hf'_bdry p hpB).trans (hf_sm_bdry p hpB), hf'_disj,
      fun p hp => hf'_shell ⟨p, hp, rfl⟩⟩
  | parallelTorus m sgn α_par ρ_par hα hρ0 hρ hA hB =>
    -- Step A: Clear the `.parallelTorus` wall band `100%` `v6StepDKbB Qv`-free via `R2B_05B3B`!
    have hf_disj_wall : Disjoint (f '' parabLens2D) ((K_outer ∪ K_same_done) ∪ v6StepDKbB Qv) := hf_disj
    have hBand_avoid : ∀ θ φ : BoundaryS1, ∀ v : ClosedD2, (7 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ →
        G (torusThickMap θ.1 φ.1 v.1) ∉ K_outer ∪ K_same_done ∧
        G (torusThickMap θ.1 φ.1 v.1) ∈ U_shell := by
      intro θ φ v h7
      have hQgt : (1 / 16 : ℝ) < Qfn (θ, φ) := by
        dsimp only [Qfn]; nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
      have hy_tor : G (torusThickMap θ.1 φ.1 v.1) ∈ G '' modelPuncturedTorus4D :=
        ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v), ⟨hQgt.le, trivial⟩, rfl⟩, rfl⟩
      refine ⟨?_, hS1_shell _ (hTor_sub_S1 hy_tor)⟩
      rintro (hKo | hKs)
      · exact Set.disjoint_left.mp hTor_avoid_out hy_tor hKo
      · exact hTor_int_avoid_same θ φ hQgt v hKs
    have hBdry_miss_tor : Disjoint (f '' parabLensBdry2D) (G '' modelPuncturedTorus4D) := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hpB, rfl⟩ hy
      rw [hf_bdry p hpB] at hy
      exact Set.disjoint_left.mp hΦ_disj_S1
        ⟨_, Metric.self_subset_thickening hρc0 parabLensBdry4D ⟨by simp, by simp, hpB.1, hpB.2⟩, rfl⟩
        (hTor_sub_S1 hy)
    obtain ⟨α₁, α_s, ε_w, hα₁0, hα₁_lt, hαs_lt, hεw0, _, hWallFree_w,
        f_w, hfw_cont, hfw_bdry, hfw_disj, hfw_shell, hfw_noWall, -⟩ :=
      r2b_parTorus_clear_wall_bB_free Qv hLift hCorner_pw S1 hKind hExt l j m sgn α_par ρ_par hα hρ0 hρ hA hB
        hkind_eq (hKout_cl.union hKsame_cl) hU_open hf_cont hf_disj_wall
        (by rintro _ ⟨p, hp, rfl⟩; exact hf_shell p hp) hBand_avoid hBdry_miss_tor
    -- Step B: Extract `η_Q` (from `f_w` avoiding `retainedBase`), `α_mid`, `ε`!
    obtain ⟨η_Q, hηQ0, _, hηQ_seam⟩ := hEx_etaQ hfw_cont (hfw_disj.mono_right (hRet_sub_same.trans
      (Set.subset_union_right.trans Set.subset_union_left)))
    let K_av : Set M := K_outer ∪ K_same_done
    have hKav_cl : IsClosed K_av := hKout_cl.union hKsame_cl
    obtain ⟨ε_tr, hεtr0, hεtr_inj, hNtrim_ok⟩ := hEx_trim_eps hηQ0 hKav_cl (fun θ φ hq v hmem => by
      have hq' : 1 / 16 + η_Q / 2 ≤ Qfn (θ, φ) := hq
      have hq16 : (1 / 16 : ℝ) ≤ Qfn (θ, φ) := by linarith
      have hy_tor : G (torusThickMap θ.1 φ.1 v.1) ∈ G '' modelPuncturedTorus4D :=
        ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v), ⟨hq16, trivial⟩, rfl⟩, rfl⟩
      rcases hmem with hKo | hKs
      · exact Set.disjoint_left.mp hTor_avoid_out hy_tor hKo
      · exact hTor_int_avoid_same θ φ (by linarith) v hKs)
    -- Also shrink `ε` so `{r2bThetaAbsAlphaClamped θ ≤ α_mid} × S¹ × closedBall 0 (1 + 2 * ε)` avoids `K_col`!
    let α_mid : ℝ := (α₁ + α_s) / 2
    have hα₁_mid : α₁ < α_mid := by dsimp only [α_mid]; linarith
    have hαmid_s : α_mid < α_s := by dsimp only [α_mid]; linarith
    have hEx_eps_wallCol : ∃ ε_wc : ℝ, 0 < ε_wc ∧
        Disjoint K_col (G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 |
          q ∈ torusPunctured2D ∧ r2bThetaAbsAlphaClamped q.1.1 ≤ α_mid} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε_wc)))) := by
      let S_w : Set (BoundaryS1 × BoundaryS1) :=
        {q | q ∈ torusPunctured2D ∧ r2bThetaAbsAlphaClamped q.1.1 ≤ α_mid}
      have hSw_cpt : IsCompact S_w :=
        isCompact_univ.of_isClosed_subset
          ((isClosed_le continuous_const hQfn_c).inter
            (isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp continuous_fst) continuous_const))
          (Set.subset_univ _)
      let W_wc : Set ((BoundaryS1 × BoundaryS1) × Euc 2) := mkT ⁻¹' (UG ∩ G ⁻¹' K_colᶜ)
      have hWwc_open : IsOpen W_wc :=
        (((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
          hKcol_cl.isOpen_compl).preimage hmkT_c
      have hSw_sub : S_w ×ˢ Metric.closedBall (0 : Euc 2) 1 ⊆ W_wc := by
        rintro ⟨⟨θ, φ⟩, v⟩ ⟨⟨hq, _⟩, hv⟩
        exact ⟨(S1.t l).htor_dom j ⟨((θ, φ), ⟨v, hv⟩), ⟨hq, trivial⟩, rfl⟩, fun hc =>
          Set.disjoint_left.mp hKcol_disj_S1 hc
            (hTor_sub_S1 ⟨torusThickMap θ.1 φ.1 v, ⟨((θ, φ), ⟨v, hv⟩), ⟨hq, trivial⟩, rfl⟩, rfl⟩)⟩
      obtain ⟨δ, hδ0, hδ_sub⟩ := (hSw_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open
        hWwc_open hSw_sub
      refine ⟨δ / 4, by positivity, ?_⟩
      rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩
      obtain ⟨v', hv'1, hdv⟩ := s32c_stage1_radial_proj_unit_dist v (2 * (δ / 4)) (by positivity)
        (mem_closedBall_zero_iff.mp hv)
      exact (hδ_sub (Metric.mem_thickening_iff.mpr ⟨((θ, φ), v'), ⟨hq, mem_closedBall_zero_iff.mpr hv'1⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; linarith⟩)).2 hy
    obtain ⟨ε_wc, hεwc0, hKcol_disj_wall⟩ := hEx_eps_wallCol
    let ε : ℝ := min (min ε_tr (ε_w / 2)) ε_wc
    have hε0 : 0 < ε := lt_min (lt_min hεtr0 (half_pos hεw0)) hεwc0
    have hε_tr : ε ≤ ε_tr := (min_le_left _ _).trans (min_le_left _ _)
    have hε_w : 2 * ε ≤ ε_w := by have : ε ≤ ε_w / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
    have hε_wc : ε ≤ ε_wc := min_le_right _ _
    have hε_inj : ε ≤ ε_inj := hε_tr.trans hεtr_inj
    have hε_half : ε < 1 / 2 := by linarith
    have hFull_sub : mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ UG :=
      ((Set.image_mono (Set.prod_mono Set.Subset.rfl (Metric.closedBall_subset_closedBall (by linarith)))).trans
        hεinj_sub).trans hrinj_sub
    have hFull_inj : Set.InjOn G (mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) :=
      hrinj.mono ((Set.image_mono (Set.prod_mono Set.Subset.rfl
        (Metric.closedBall_subset_closedBall (by linarith)))).trans hεinj_sub)
    -- Step C: Re-smooth `f_w` transverse to `G` on `{Q ≥ 1/16 + η_Q}`, keeping `K_av ∪ v6StepDKbB ∪ K_seam ∪ K_wall_cl` clear!
    let K_seam : Set M := G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧ Qfn q ≤ 1 / 16 + 2 * η_Q} ×ˢ
      Metric.closedBall (0 : Euc 2) 1))
    have hKseam_cl : IsClosed K_seam := by
      have hS_cpt : IsCompact {q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧ Qfn q ≤ 1 / 16 + 2 * η_Q} :=
        isCompact_univ.of_isClosed_subset
          ((isClosed_le continuous_const hQfn_c).inter (isClosed_le hQfn_c continuous_const)) (Set.subset_univ _)
      refine ((hS_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image hmkT_c |>.image_of_continuousOn
        (((S1.t l).htor_cd j).continuousOn.mono ?_)).isClosed
      rintro _ ⟨⟨q, v⟩, ⟨⟨hq, _⟩, hv⟩, rfl⟩
      exact hFull_sub ⟨(q, v), ⟨hq, Metric.closedBall_subset_closedBall (by linarith) hv⟩, rfl⟩
    let K_wall_cl : Set M := G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 |
      q ∈ torusPunctured2D ∧ r2bThetaAbsAlphaClamped q.1.1 ≤ α_mid} ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))
    have hKwall_cl : IsClosed K_wall_cl := by
      have hS_cpt : IsCompact {q : BoundaryS1 × BoundaryS1 |
          q ∈ torusPunctured2D ∧ r2bThetaAbsAlphaClamped q.1.1 ≤ α_mid} :=
        isCompact_univ.of_isClosed_subset
          ((isClosed_le continuous_const hQfn_c).inter
            (isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp continuous_fst) continuous_const))
          (Set.subset_univ _)
      refine ((hS_cpt.prod (isCompact_closedBall (0 : Euc 2) (1 + 2 * ε))).image hmkT_c |>.image_of_continuousOn
        (((S1.t l).htor_cd j).continuousOn.mono ?_)).isClosed
      rintro _ ⟨⟨q, v⟩, ⟨⟨hq, _⟩, hv⟩, rfl⟩
      exact hFull_sub ⟨(q, v), ⟨hq, hv⟩, rfl⟩
    let S_cov : Set (BoundaryS1 × BoundaryS1) := {q | 1 / 16 + η_Q ≤ Qfn q}
    have hScov_cpt : IsCompact S_cov :=
      isCompact_univ.of_isClosed_subset (isClosed_le continuous_const hQfn_c) (Set.subset_univ _)
    obtain ⟨B_tr, surf_tr, hsurf_sm, hsurf_cov⟩ :=
      r2b_torus_local_transv_cover ((S1.t l).htor_open j) ((S1.t l).htor_cd j) hScov_cpt fun q hq =>
        hFull_sub ⟨(q, 0), ⟨by change (1 / 16 : ℝ) ≤ Qfn q; linarith [show 1 / 16 + η_Q ≤ Qfn q from hq],
          mem_closedBall_zero_iff.mpr (by simp; linarith)⟩, rfl⟩
    let Q_core : Set M := G '' ((fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' S_cov)
    have hQcore_cl : IsClosed Q_core := by
      have hc : Continuous (fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) :=
        hmkT_c.comp (continuous_id.prodMk continuous_const)
      refine ((hScov_cpt.image hc).image_of_continuousOn (((S1.t l).htor_cd j).continuousOn.mono ?_)).isClosed
      rintro _ ⟨q, hq, rfl⟩
      exact hFull_sub ⟨(q, 0), ⟨by change (1 / 16 : ℝ) ≤ Qfn q; linarith [show 1 / 16 + η_Q ≤ Qfn q from hq],
        mem_closedBall_zero_iff.mpr (by simp; linarith)⟩, rfl⟩
    have hΦ'_disj_Kfull : Disjoint (Φ_col '' Metric.thickening ρ' parabLensBdry4D)
        (K_av ∪ v6StepDKbB Qv ∪ K_seam ∪ K_wall_cl) := by
      rw [Set.disjoint_left]; rintro y hy ((((hKo | hKs) | hKb) | hSm) | hWl)
      · exact Set.disjoint_left.mp hKcol_disj_K (Set.image_mono hth'_sub hy) (Or.inl hKo)
      · exact Set.disjoint_left.mp hKcol_disj_S1 (Set.image_mono hth'_sub hy) (hSame_sub_S1 hKs)
      · exact Set.disjoint_left.mp hKcol_disj_K (Set.image_mono hth'_sub hy) (Or.inr hKb)
      · rcases hSm with ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hq, hqle⟩, hv⟩, rfl⟩, rfl⟩
        exact hηQ_seam θ φ hq hqle ⟨v, hv⟩ (Or.inr (Set.image_mono hth'_sub hy))
      · exact Set.disjoint_left.mp hKcol_disj_wall (Set.image_mono hth'_sub hy)
          (Set.image_mono (Set.image_mono (Set.prod_mono Set.Subset.rfl
            (Metric.closedBall_subset_closedBall (by linarith)))) hWl)
    have hΦ'_disj_Q : Disjoint (Φ_col '' Metric.thickening ρ' parabLensBdry4D) Q_core := by
      rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨θ, φ⟩, hq, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp hKcol_disj_S1 (Set.image_mono hth'_sub hy)
        (hTor_sub_S1 ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩),
          ⟨by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith [show 1 / 16 + η_Q ≤ Qfn (θ, φ) from hq], trivial⟩, rfl⟩, rfl⟩)
    obtain ⟨f_sm, U_f, hUf_open, hLens_Uf, hf_cd, hf_sm_bdry, hf_sm_disj, hf_sm_shell, hf_sm_tr, -⟩ :=
      s32c_resmooth_transv_on_lens P.continuous_r hc hL hcL hη_lip
        (((hKav_cl.union hKbB_cl).union hKseam_cl).union hKwall_cl)
        hρ'0 hρ'1
        (hΦ_sm.mono (hth'_sub.trans hcth_sub))
        (hΦ_inj.mono (hth'_sub.trans hcth_sub))
        (fun z hz => hΦ_bij z (hcth_sub (hth'_sub hz)))
        hΦ'_disj_Kfull
        (fun y hy => hΦ_shell y (Set.image_mono (hth'_sub.trans hcth_sub) hy))
        hfw_cont (fun p hpB => (hfw_bdry p hpB).trans (hf_bdry p hpB))
        (Disjoint.union_right (Disjoint.union_right hfw_disj (by
          rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hq, hqle⟩, hv⟩, rfl⟩, rfl⟩
          exact hηQ_seam θ φ hq hqle ⟨v, hv⟩ (Or.inl hy))) (by
          rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨_, halp⟩, hv⟩, rfl⟩, hEq⟩
          exact hfw_noWall p hp θ φ v (lt_of_le_of_lt halp hαmid_s)
            ((mem_closedBall_zero_iff.mp hv).trans (by linarith)) hEq.symm))
        (fun p hp => hfw_shell ⟨p, hp, rfl⟩) zero_lt_one hQcore_cl hΦ'_disj_Q hsurf_sm
    -- Step D: Wall-guarded trimmed torus push-down via `R2B_05B4B1.r2b_parTorus_trimmed_pushdown_nobB`!
    have hNtrim_sub_ok : G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ Qfn q} ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell ∩ (K_av ∪ K_col)ᶜ :=
      (Set.image_mono (Set.image_mono (Set.prod_mono Set.Subset.rfl
        (Metric.closedBall_subset_closedBall (by linarith))))).trans hNtrim_ok
    have hNoWall_sm : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        r2bThetaAbsAlphaClamped θ.1 ≤ α_mid → ‖v‖ ≤ 1 + 2 * ε →
        f_sm p ≠ G (torusThickMap θ.1 φ.1 v) := by
      intro p hp θ φ v halp hv hEq
      have hgt4 : (1 / 4 : ℝ) < ‖θ.1 - torusBaseE0‖ :=
        s32c_norm_sub_e0_gt_quarter_of_absAlpha_lt_quarter (by linarith)
      have hq_mem : (θ, φ) ∈ torusPunctured2D := by
        change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
        nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
      exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
        (Or.inr ⟨torusThickMap θ.1 φ.1 v, ⟨((θ, φ), v), ⟨⟨hq_mem, halp⟩, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, hEq.symm⟩)
    obtain ⟨f', hf'_cont, hf'_bdry, hf'_disj, hf'_shell⟩ :=
      r2b_parTorus_trimmed_pushdown_nobB ((S1.t l).htor_open j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j)
        hηQ0 hε0 hε_half hα₁_mid hFull_sub hFull_inj hUf_open hLens_Uf hf_cd
        (K_avoid := K_av) (K_wallBad := v6StepDKbB Qv) (U_shell := U_shell)
        (hf_sm_disj.mono_right (Set.subset_union_left.trans Set.subset_union_left))
        (by rintro _ ⟨p, hp, rfl⟩; exact hf_sm_shell p hp)
        (Set.disjoint_left.mpr fun _ hy hK => (hNtrim_sub_ok hy).2 (Or.inl hK))
        (fun _ hy => (hNtrim_sub_ok hy).1)
        (fun θ φ halp hq v hv => (hWallFree_w θ halp φ v hq (hv.trans (by linarith))).2)
        hNoWall_sm
        (Set.disjoint_left.mpr fun _ ⟨p, hpB, hfp⟩ hy => (hNtrim_sub_ok hy).2 (Or.inr (by
          rw [← hfp, hf_sm_bdry p hpB]
          exact ⟨_, Metric.self_subset_cthickening parabLensBdry4D ⟨by simp, by simp, hpB.1, hpB.2⟩, rfl⟩)))
        (fun p hp θ φ v hq hqlt hEq =>
          Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
            (Or.inl (Or.inr ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v.1), ⟨⟨hq, by linarith⟩, v.2⟩, rfl⟩, hEq.symm⟩)))
        (fun p hp θ φ hq hEq => by
          by_contra hle; push Not at hle
          exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
            (Or.inl (Or.inr ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), 0), ⟨⟨hq, by linarith⟩,
              mem_closedBall_self zero_le_one⟩, rfl⟩, hEq.symm⟩)))
        (fun p hp θ φ hq hEq => by
          have hqgt : 1 / 16 + η_Q < Qfn (θ, φ) := by
            by_contra hle; push Not at hle
            exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
              (Or.inl (Or.inr ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), 0), ⟨⟨hq, by linarith⟩,
                mem_closedBall_self zero_le_one⟩, rfl⟩, hEq.symm⟩))
          exact hsurf_cov f_sm p (hf_sm_tr p hp ⟨torusThickMap θ.1 φ.1 0, ⟨(θ, φ), hqgt.le, rfl⟩, hEq.symm⟩)
            θ φ hqgt.le)
        (fun θ φ hqgt halp => by
          obtain ⟨γ, hγ0, hγ1, hγ_ok⟩ :=
            r2b_parTorus_punctured_cyl_path_to_seam hα₁0 (by linarith)
              (by linarith [s32c_r2bThetaAbsAlphaClamped_baseE0]) θ φ
              (by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith) halp.le
          have hSmall := r2b_stage1_str_torus_cap_path_uncond Qv hLift ownProbe S1 hS1_own S2_r1 S' l j
            γ (fun s => (hγ_ok s).1) hγ1 (hKout_cl.union hKbB_cl) hU_open hSph_avoid
            (fun y hy => hSph_shell y hy) hBase_avoid_noOwn (fun y hy => hS1_shell y hy) (fun s v hmem => by
              have hy_tor : G (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∈ G '' modelPuncturedTorus4D :=
                ⟨torusThickMap (γ s).1.1 (γ s).2.1 v.1, ⟨(γ s, v), ⟨(hγ_ok s).1, trivial⟩, rfl⟩, rfl⟩
              rcases hmem with hKo | hKb
              · exact Set.disjoint_left.mp hTor_avoid_out hy_tor hKo
              · exact (hWallFree_w (γ s).1 (hγ_ok s).2 (γ s).2 v.1 (hγ_ok s).1
                  ((mem_closedBall_zero_iff.mp v.2).trans (by linarith))).2 hKb)
          have hcap_res := r2b_lift_meridian_cap_radius
            (G_rad := fun s w => G (torusThickMap θ.1 φ.1 (min s (1 + ε) • w.1)))
            (K_bad := K_av ∪ v6StepDKbB Qv ∪ G '' modelPuncturedTorus4D) (U_shell := U_shell) ?_ hε0 ?_ ?_
          · rcases hcap_res with ⟨D, hDb, hDd, hDs⟩
            exact ⟨D, fun w => by simpa [min_self] using hDb w, hDd, hDs⟩
          · intro ε₁ ε₂ hε₁0 hε₁₂
            have ht_c : Continuous (fun p : unitInterval × BoundaryS1 =>
                min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε)) :=
              ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
                ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).min continuous_const)
            have hv_c : Continuous (fun p : unitInterval × BoundaryS1 =>
                min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) • p.2.1) :=
              ht_c.smul (continuous_subtype_val.comp continuous_snd)
            have harg : Continuous (fun p : unitInterval × BoundaryS1 =>
                torusThickMap θ.1 φ.1 (min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) • p.2.1)) :=
              hmkT_c.comp ((continuous_const (y := (θ, φ))).prodMk hv_c)
            exact ((S1.t l).htor_cd j).continuousOn.comp_continuous harg fun p =>
              hFull_sub ⟨((θ, φ), _), ⟨by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith,
                mem_closedBall_zero_iff.mpr (by
                  have hpos_m : 0 ≤ min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) :=
                    le_min (by nlinarith [p.1.2.1, p.1.2.2]) (by linarith)
                  rw [norm_smul, norm_eq_one_of_boundaryS1 p.2, mul_one, Real.norm_of_nonneg hpos_m]
                  exact (min_le_right _ _).trans (by linarith))⟩, rfl⟩
          · obtain ⟨ε₀, hε₀0, hD⟩ := hSmall
            refine ⟨min ε₀ ε, lt_min hε₀0 hε0, fun ε' hε'0 hε'le => ?_⟩
            obtain ⟨D, hDb, hDd, hDs⟩ := hD ε' hε'0 (hε'le.trans (min_le_left _ _))
            have hmin_eq : min (1 + ε') (1 + ε) = 1 + ε' := min_eq_left (by linarith [hε'le.trans (min_le_right _ _)])
            refine ⟨D, fun w => by simpa [hγ0, hmin_eq, G] using hDb w, hDd.mono_right ?_, hDs⟩
            rintro y (((hKo | hKs) | hKb) | hT)
            · exact Or.inl (Or.inl hKo)
            · exact Or.inr (hSame_sub_S1 hKs)
            · exact Or.inl (Or.inr hKb)
            · exact Or.inr (hTor_sub_S1 hT)
          · intro s hs1 hs_le w
            rw [min_eq_left hs_le]
            have hns : ‖s • w.1‖ = s := by
              rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
            have hok := hNtrim_sub_ok ⟨torusThickMap θ.1 φ.1 (s • w.1),
              ⟨((θ, φ), s • w.1), ⟨by change 1 / 16 + η_Q / 2 ≤ Qfn (θ, φ); linarith,
                mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩, rfl⟩
            refine ⟨?_, hok.1⟩
            rintro ((hKa | hKb) | ⟨_, ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hq', _⟩, rfl⟩, hEq⟩)
            · exact hok.2 (Or.inl hKa)
            · exact (hWallFree_w θ halp.le φ (s • w.1) (by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith)
                (by rw [hns]; linarith)).2 hKb
            · have hz_eq := hFull_inj
                ⟨((θ', φ'), v'.1), ⟨hq', mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp v'.2])⟩, rfl⟩
                ⟨((θ, φ), s • w.1), ⟨by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith,
                  mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩ hEq
              have hb1 : -4 < v'.1 0 ∧ -4 < v'.1 1 := by
                have h1 := mem_closedBall_zero_iff.mp v'.2
                exact ⟨by linarith [(abs_le.mp (show |v'.1 0| ≤ 1 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v'.1 0).trans h1)).1],
                  by linarith [(abs_le.mp (show |v'.1 1| ≤ 1 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v'.1 1).trans h1)).1]⟩
              have hb2 : -4 < (s • w.1) 0 ∧ -4 < (s • w.1) 1 := by
                have h1 : ‖s • w.1‖ ≤ 2 := by rw [hns]; linarith
                exact ⟨by linarith [(abs_le.mp (show |(s • w.1) 0| ≤ 2 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (s • w.1) 0).trans h1)).1],
                  by linarith [(abs_le.mp (show |(s • w.1) 1| ≤ 2 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (s • w.1) 1).trans h1)).1]⟩
              have hu1 := r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ') hb1.1 hb1.2
              have hu2 := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hb2.1 hb2.2
              have hv_eq : v'.1 = s • w.1 := by dsimp only [mkT] at hz_eq; rw [← hu1.2.1, hz_eq, hu2.2.1]
              have hv1 := mem_closedBall_zero_iff.mp v'.2
              rw [hv_eq, hns] at hv1; linarith)
    exact ⟨f', hf'_cont, fun p hpB => (hf'_bdry p hpB).trans (hf_sm_bdry p hpB), hf'_disj,
      fun p hp => hf'_shell ⟨p, hp, rfl⟩⟩

/-- **Obstruction-14-Free & `b_B`-Free Single Stage-1 Label Push-Down (`s32c_stage1_clear_one_label`)**:
Clears `S1.B.swarmRetainedBase S1.ρ l` (`S32C_06C1`) followed by all genus-`g` tori `(l, j)`
(`s32c_stage1_clear_torus_one`), clearing ALL of `(S1.T l).stage.toThickened.thickening`! -/
theorem s32c_stage1_clear_one_label
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {K_outer : Set M} (hKout_cl : IsClosed K_outer)
    (hObs_sub_K : v0Stage4Obs_noCapBdy Qv ⊆ K_outer)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) (K_outer ∪ v6StepDKbB Qv))
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_outer ∪ v6StepDKbB Qv →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hTor_avoid_out : ∀ j : Fin (S1.C l).g, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_outer)
    (hS1_shell : ∀ y ∈ (S1.T l).stage.toThickened.thickening, dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hSph_shell : ∀ y ∈ Set.range (S'.sphere l).core, dist (r p₀) (r y) < c * η_r2W (r p₀))
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj_K : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_outer ∪ v6StepDKbB Qv))
    (hΦ_disj_S1 : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (S1.T l).stage.toThickened.thickening)
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {f : Euc 2 → M}
    (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f '' parabLens2D) (K_outer ∪ v6StepDKbB Qv))
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r2W (r p₀)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D) (K_outer ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < c * η_r2W (r p₀)) := by
  classical
  have hKbB_cl : IsClosed (v6StepDKbB Qv) := s32c_v6StepDKbB_isClosed Qv
  -- Step 1: Clear `S1.B.swarmRetainedBase S1.ρ l` first!
  obtain ⟨f₀, hf0_cont, hf0_bdry, hf0_disj, hf0_shell⟩ :=
    s32c_stage1_clear_retainedBase_one Qv hLift ownProbe S1 hS1_own S2_r1 S' l
      hc hL hcL hη_lip (hKout_cl.union hKbB_cl) (hObs_sub_K.trans Set.subset_union_left)
      hSph_avoid hBase_avoid_noOwn hS1_shell hSph_shell hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
      hΦ_disj_K hΦ_disj_S1 hΦ_shell hf_cont hf_bdry hf_disj hf_shell
  -- Step 2: Induct over `k ≤ (S1.C l).g` clearing tori `j.1 < k`!
  have hRet_cl : IsClosed (S1.B.swarmRetainedBase S1.ρ l) := by
    obtain ⟨Φ, _, _, _, _, _, _, _, _, _, _, _, _, hFstr_cd, _, hKret_sub, _, hImg_eq⟩ :=
      r2b_stage1_str_baseChart Qv hLift ownProbe S1 hS1_own l
    rw [← hImg_eq]
    exact (((r2b_stage1_Aret_isCompact Qv hLift S1 l).prod (isCompact_closedBall (0 : Euc 2) 1)).image
      euc2ProdToEuc4CLM.continuous |>.image_of_continuousOn (hFstr_cd.continuousOn.mono hKret_sub)).isClosed
  have hTor_cl : ∀ j : Fin (S1.C l).g, IsClosed ((S1.t l).torusMap j '' modelPuncturedTorus4D) := fun j =>
    (v0_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  let K_pref : ℕ → Set M := fun k =>
    S1.B.swarmRetainedBase S1.ρ l ∪ ⋃ j : {j : Fin (S1.C l).g // j.1 < k}, (S1.t l).torusMap j.1 '' modelPuncturedTorus4D
  have hLoop : ∀ k : ℕ, k ≤ (S1.C l).g →
      ∃ f_k : Euc 2 → M,
        ContinuousOn f_k parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f_k p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f_k '' parabLens2D) (K_outer ∪ K_pref k ∪ v6StepDKbB Qv) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f_k p)) < c * η_r2W (r p₀)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨f₀, hf0_cont, hf0_bdry, ?_, hf0_shell⟩
      rw [Set.disjoint_left]; rintro y hy (((hKo | (hRb | hEmpty)) | hKb))
      · exact Set.disjoint_left.mp hf0_disj hy (Or.inl (Or.inl hKo))
      · exact Set.disjoint_left.mp hf0_disj hy (Or.inr hRb)
      · rcases Set.mem_iUnion.mp hEmpty with ⟨⟨j, hj0⟩, _⟩; exact (Nat.not_lt_zero _ hj0).elim
      · exact Set.disjoint_left.mp hf0_disj hy (Or.inl (Or.inr hKb))
    | succ k ih =>
      intro hk_le
      obtain ⟨f_k, hfk_cont, hfk_bdry, hfk_disj, hfk_shell⟩ := ih (Nat.le_of_succ_le hk_le)
      let j_cur : Fin (S1.C l).g := ⟨k, hk_le⟩
      have hKpref_cl : IsClosed (K_pref k) :=
        hRet_cl.union (isClosed_iUnion_of_finite fun m => hTor_cl m.1)
      have hKpref_sub : K_pref k ⊆ (S1.T l).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq l]
        refine Set.union_subset Set.subset_union_left ?_
        rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨m.1, hm⟩)
      have hTor_int_avoid : ∀ θ φ : BoundaryS1,
          (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 → ∀ v : ClosedD2,
          (S1.t l).torusMap j_cur (torusThickMap θ.1 φ.1 v.1) ∉ K_pref k := by
        intro θ φ hgt v hmem
        rcases hmem with hRb | hPrev
        · exact s32c_stage1_torus_gt_sixteenth_not_mem_base Qv hLift S1 l j_cur hgt v hRb
        · rcases Set.mem_iUnion.mp hPrev with ⟨⟨m, hmlt⟩, hm⟩
          have hne : j_cur ≠ m := fun h => by
            have := congrArg Fin.val h; dsimp only [j_cur] at this; omega
          exact Set.disjoint_left.mp ((S1.t l).htor_pw hne)
            ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v), ⟨hgt.le, trivial⟩, rfl⟩, rfl⟩ hm
      obtain ⟨f_nxt, hfn_cont, hfn_bdry, hfn_disj, hfn_shell⟩ :=
        s32c_stage1_clear_torus_one Qv hLift hCorner_pw ownProbe S1 hS1_own hKind hExt S2_r1 S' l j_cur
          hc hL hcL hη_lip hKout_cl hKpref_cl Set.subset_union_left hKpref_sub hSph_avoid
          (fun u hu hret v hmem => hBase_avoid_noOwn u hu (fun m => (hret m).le) v hmem)
          (hTor_avoid_out j_cur) hTor_int_avoid hS1_shell hSph_shell hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
          hΦ_disj_K hΦ_disj_S1 hΦ_shell hfk_cont hfk_bdry hfk_disj hfk_shell
      refine ⟨f_nxt, hfn_cont, hfn_bdry, ?_, hfn_shell⟩
      refine hfn_disj.mono_right ?_
      rintro y (((hKo | (hRb | hT)) | hKb))
      · exact Or.inl (Or.inl (Or.inl hKo))
      · exact Or.inl (Or.inl (Or.inr (Or.inl hRb)))
      · rcases Set.mem_iUnion.mp hT with ⟨⟨m, hmlt⟩, hm⟩
        by_cases hmk : m.1 < k
        · exact Or.inl (Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hmk⟩, hm⟩))))
        · have hmeq : m = j_cur := Fin.ext (by dsimp only [j_cur]; omega)
          have hm' : y ∈ (S1.t l).torusMap j_cur '' modelPuncturedTorus4D := by
            rwa [← hmeq]
          exact Or.inr hm'
      · exact Or.inl (Or.inr hKb)
  obtain ⟨f', hf'_cont, hf'_bdry, hf'_disj, hf'_shell⟩ := hLoop (S1.C l).g le_rfl
  refine ⟨f', hf'_cont, hf'_bdry, ?_, hf'_shell⟩
  refine hf'_disj.mono_right ?_
  rintro y ((hKo | hKb) | hS1)
  · exact Or.inl (Or.inl hKo)
  · exact Or.inr hKb
  · rw [S1.stage1_thickening_eq l] at hS1
    rcases hS1 with hRb | hT
    · exact Or.inl (Or.inr (Or.inl hRb))
    · rcases Set.mem_iUnion.mp hT with ⟨j, hj⟩
      exact Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, j.2⟩, hj⟩)))

end Stage1SingleTorusAndLabel

/-! ## Section 3: Global Pass 1 Stage-1 Push-Down (`s32c_stage1_pushdown_all_bB_free`) -/

section Stage1GlobalPass1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **Global Pass 1 `b_B`-Free & Obstruction-14-Free Stage-1 Push-Down (`s32c_stage1_pushdown_all_bB_free`)**:
Takes ANY raw Round-2 Whitney disc `f_raw` in `< (1 / 10) * extra05_r2WhitRadius η_fill (r p₀)`
avoiding `v0Stage4Obs Qv` (matching `Φ_col` on `parabLensBdry2D`), and produces:
1. A finite set `F_S2 : Finset Qv.Q.S.κ` whose EVERY `S1.T k` lies in `< (241/1000) * R`, EVERY
   `S'.sphere k` lies in `< (37/100) * R`, and EVERY Stage-2 body `GA k j ∪ GB k j` lies in `< (37/100) * R`;
2. Continuous `f_stage1` on `parabLens2D` matching `Φ_col` on `parabLensBdry2D`, staying strictly
   inside `< (1 / 4) * R`, and **100% DISJOINT** from
   `v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪ (⋃ l, S1.T l) ∪ K_s2_far(F_S2)`! -/
theorem s32c_stage1_pushdown_all_bB_free
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W.M_B)
    (hS'_capBdy : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    {p₀ : M} {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj_obs : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (v0Stage4Obs Qv))
    (hΦ_disj_full : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s32cFullObstacle Qv hLift S1 S2_r1))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    {f_raw : Euc 2 → M}
    (hf_cont : ContinuousOn f_raw parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f_raw p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj_obs : Disjoint (f_raw '' parabLens2D) (v0Stage4Obs Qv))
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f_raw p)) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) :
    ∃ (F_S2 : Finset Qv.Q.S.κ) (f_stage1 : Euc 2 → M),
      (∀ k ∈ F_S2,
        (∀ y ∈ (S1.T k).stage.toThickened.thickening,
          dist (r p₀) (r y) < (241 / 1000 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) ∧
        (∀ y ∈ Set.range (S'.sphere k).core,
          dist (r p₀) (r y) < (37 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) ∧
        (∀ j : Fin (S1.T k).stage.toThickened.genus,
          ∀ y ∈ (S2_r1.GA k j).bodyCarrier ∪ (S2_r1.GB k j).bodyCarrier,
            dist (r p₀) (r y) < (37 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))) ∧
      IsClosed (⋃ k : {k : Qv.Q.S.κ // k ∉ F_S2},
        ⋃ j : Fin (S1.T k.1).stage.toThickened.genus,
          ((S2_r1.GA k.1 j).bodyCarrier ∪ (S2_r1.GB k.1 j).bodyCarrier)) ∧
      ContinuousOn f_stage1 parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_stage1 p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f_stage1 '' parabLens2D)
        (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
          (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
          (⋃ k : {k : Qv.Q.S.κ // k ∉ F_S2},
            ⋃ j : Fin (S1.T k.1).stage.toThickened.genus,
              ((S2_r1.GA k.1 j).bodyCarrier ∪ (S2_r1.GB k.1 j).bodyCarrier))) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f_stage1 p)) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) := by
  classical
  set R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
  have hR_pos : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  have hLF := s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1
  have hr_proper : IsProperMap r := isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
  let K_sh2 : Set M := r ⁻¹' Metric.closedBall (r p₀) ((105 / 1000 : ℝ) * R)
  have hKsh2_cpt : IsCompact K_sh2 := by
    have hcb : IsCompact (Metric.closedBall (r p₀) ((105 / 1000 : ℝ) * R)) := by
      have hsub : ((↑) : HalfLine → ℝ) '' Metric.closedBall (r p₀) ((105 / 1000 : ℝ) * R) =
          Set.Ici (0 : ℝ) ∩ Metric.closedBall (r p₀ : ℝ) ((105 / 1000 : ℝ) * R) := by
        ext x; constructor
        · rintro ⟨s, hs, rfl⟩; exact ⟨s.2, hs⟩
        · rintro ⟨hx0, hxB⟩; exact ⟨⟨x, hx0⟩, hxB, rfl⟩
      exact (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr
        (hsub ▸ (isCompact_closedBall (r p₀ : ℝ) _).inter_left isClosed_Ici)
    exact hr_proper.isCompact_preimage hcb
  have hfin2_all := hLF.finite_nonempty_inter_compact hKsh2_cpt
  let S_S2 : Set Qv.Q.S.κ :=
    {k : Qv.Q.S.κ | ∃ y ∈ (S1.T k).stage.toThickened.thickening ∪
      (⋃ j, (S2_r1.GA k j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB k j).bodyCarrier),
      dist (r p₀) (r y) < (105 / 1000 : ℝ) * R}
  have hS2_fin : S_S2.Finite := hfin2_all.subset fun k ⟨y, hy, hd⟩ =>
    ⟨y, hy, by change dist (r y) (r p₀) ≤ (105 / 1000 : ℝ) * R; rw [dist_comm]; exact hd.le⟩
  let F_S2 : Finset Qv.Q.S.κ := hS2_fin.toFinset
  let S_S1 : Set Qv.Q.S.κ :=
    {l : Qv.Q.S.κ | ∃ y ∈ (S1.T l).stage.toThickened.thickening, dist (r p₀) (r y) < (1 / 10 : ℝ) * R}
  have hS1_sub_S2 : S_S1 ⊆ S_S2 := fun l ⟨y, hy, hd⟩ =>
    ⟨y, Or.inl (Or.inl hy), lt_trans hd (by nlinarith)⟩
  have hS1_fin : S_S1.Finite := hS2_fin.subset hS1_sub_S2
  let F_S1 : Finset Qv.Q.S.κ := hS1_fin.toFinset
  have hF1_sub_F2 : F_S1 ⊆ F_S2 := fun l hl =>
    hS2_fin.mem_toFinset.mpr (hS1_sub_S2 (hS1_fin.mem_toFinset.mp hl))
  -- Shell bounds for every `k ∈ F_S2`:
  have hF2_shell : ∀ k ∈ F_S2,
      (∀ y ∈ (S1.T k).stage.toThickened.thickening, dist (r p₀) (r y) < (241 / 1000 : ℝ) * R) ∧
      (∀ y ∈ Set.range (S'.sphere k).core, dist (r p₀) (r y) < (37 / 100 : ℝ) * R) ∧
      (∀ j : Fin (S1.T k).stage.toThickened.genus,
        ∀ y ∈ (S2_r1.GA k j).bodyCarrier ∪ (S2_r1.GB k j).bodyCarrier,
          dist (r p₀) (r y) < (37 / 100 : ℝ) * R) := by
    intro k hk
    obtain ⟨y₁, hy₁, hd₁⟩ := hS2_fin.mem_toFinset.mp hk
    have hS1_and_sph :
        (∀ y ∈ (S1.T k).stage.toThickened.thickening, dist (r p₀) (r y) < (241 / 1000 : ℝ) * R) ∧
        (∀ y ∈ Set.range (S'.sphere k).core, dist (r p₀) (r y) < (37 / 100 : ℝ) * R) := by
      rcases hy₁ with (hyS1 | hyA) | hyB
      · have hη₁ := s32c_r2Whit_le_of_shell (η_fill := η_fill) hd₁
        have hS1_b : ∀ y ∈ (S1.T k).stage.toThickened.thickening, dist (r p₀) (r y) < (11 / 100 : ℝ) * R := fun y hy => by
          have hd12 : dist (r y₁) (r y) < extra05_r2WhitRadius η_fill (r y₁) / 10000 :=
            (S1.stage1_small_capSep k y₁ hyS1 y hy).trans_le (s32c_stage1_capSep_le_r2Whit_div η_fill (r y₁))
          have htri := dist_triangle (r p₀) (r y₁) (r y)
          linarith
        refine ⟨fun y hy => lt_trans (hS1_b y hy) (by nlinarith), fun y hy => ?_⟩
        let y_hit : M := (S'.sphere k).core (S'.u_hit k)
        have hy_hit_S1 : y_hit ∈ (S1.T k).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq k]; exact Or.inl (S'.hHit_mem_base k)
        have hd_hit := hS1_b y_hit hy_hit_S1
        have hηh := s32c_r2Whit_le_of_shell (η_fill := η_fill) hd_hit
        have hd23 : dist (r y_hit) (r y) < extra05_r2WhitRadius η_fill (r y_hit) / 8 := by
          have h := S'.hSmall k y_hit ((S'.sphere k).range_core_subset ⟨S'.u_hit k, rfl⟩) y
            ((S'.sphere k).range_core_subset hy)
          rwa [s32c_chain2_r2Whit_eq_div] at h
        have htri := dist_triangle (r p₀) (r y_hit) (r y)
        linarith
      · rcases Set.mem_iUnion.mp hyA with ⟨j₀, hj₀⟩
        have h := s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell Qv hLift S1 S2_r1 W S'.toV0SecondSphereFamilyGen
          k j₀ false hj₀ (lt_trans hd₁ (by nlinarith))
        exact ⟨h.2.1, h.2.2⟩
      · rcases Set.mem_iUnion.mp hyB with ⟨j₀, hj₀⟩
        have h := s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell Qv hLift S1 S2_r1 W S'.toV0SecondSphereFamilyGen
          k j₀ true hj₀ (lt_trans hd₁ (by nlinarith))
        exact ⟨h.2.1, h.2.2⟩
    refine ⟨hS1_and_sph.1, hS1_and_sph.2, fun j y hy => ?_⟩
    let a₀ : attachingRegion :=
      ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    rcases hy with hyA | hyB
    · let y₂ := ((S1.T k).stage.toThickened.basisA j).map a₀
      have hy2_S1 : y₂ ∈ (S1.T k).stage.toThickened.thickening := (S1.T k).stage.toThickened.basisA_subset j ⟨a₀, rfl⟩
      have hy2_A : y₂ ∈ (S2_r1.GA k j).bodyCarrier :=
        ((S2_r1.GA k j).stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) ⟨a₀, rfl⟩
      have hd2 := hS1_and_sph.1 y₂ hy2_S1
      have hη2 := s32c_r2Whit_le_of_shell (η_fill := η_fill) hd2
      have hd2y : dist (r y₂) (r y) < extra05_r2WhitRadius η_fill (r y₂) / 8 := by
        have h := (W.hBody_small k j).1 y₂ hy2_A y hyA
        rwa [s32c_chain2_r2Whit_eq_div] at h
      have htri := dist_triangle (r p₀) (r y₂) (r y)
      linarith
    · let y₂ := ((S1.T k).stage.toThickened.basisB j).map a₀
      have hy2_S1 : y₂ ∈ (S1.T k).stage.toThickened.thickening := (S1.T k).stage.toThickened.basisB_subset j ⟨a₀, rfl⟩
      have hy2_B : y₂ ∈ (S2_r1.GB k j).bodyCarrier :=
        ((S2_r1.GB k j).stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) ⟨a₀, rfl⟩
      have hd2 := hS1_and_sph.1 y₂ hy2_S1
      have hη2 := s32c_r2Whit_le_of_shell (η_fill := η_fill) hd2
      have hd2y : dist (r y₂) (r y) < extra05_r2WhitRadius η_fill (r y₂) / 8 := by
        have h := (W.hBody_small k j).2 y₂ hy2_B y hyB
        rwa [s32c_chain2_r2Whit_eq_div] at h
      have htri := dist_triangle (r p₀) (r y₂) (r y)
      linarith
  -- Closed far obstacles `K_s2_far` and `K_s1_far`:
  let K_s2_far : Set M := ⋃ k : {k : Qv.Q.S.κ // k ∉ F_S2},
    ⋃ j : Fin (S1.T k.1).stage.toThickened.genus,
      ((S2_r1.GA k.1 j).bodyCarrier ∪ (S2_r1.GB k.1 j).bodyCarrier)
  have hKs2_cl : IsClosed K_s2_far := by
    have hLF_sub : LocallyFinite (fun k : {k : Qv.Q.S.κ // k ∉ F_S2} =>
        ⋃ j : Fin (S1.T k.1).stage.toThickened.genus,
          ((S2_r1.GA k.1 j).bodyCarrier ∪ (S2_r1.GB k.1 j).bodyCarrier)) :=
      (hLF.comp_injective Subtype.val_injective).subset fun k => by
        rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨j, hA | hB⟩
        · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hA⟩))
        · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hB⟩)
    refine hLF_sub.isClosed_iUnion fun k => isClosed_iUnion_of_finite fun j => ?_
    exact (S2_r1.GA k.1 j).isCompact_bodyCarrier.isClosed.union (S2_r1.GB k.1 j).isCompact_bodyCarrier.isClosed
  let K_s1_far : Set M := ⋃ l : {l : Qv.Q.S.κ // l ∉ F_S1}, (S1.T l.1).stage.toThickened.thickening
  have hKs1_cl : IsClosed K_s1_far := by
    have hLF_sub : LocallyFinite (fun l : {l : Qv.Q.S.κ // l ∉ F_S1} =>
        (S1.T l.1).stage.toThickened.thickening) :=
      (hLF.comp_injective Subtype.val_injective).subset fun l =>
        Set.subset_union_left.trans Set.subset_union_left
    exact hLF_sub.isClosed_iUnion fun l => (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed
  have hObs_cl : IsClosed (v0Stage4Obs_noCapBdy Qv) := v0Stage4Obs_noCapBdy_isClosed Qv hLift
  have hKbB_cl : IsClosed (v6StepDKbB Qv) := s32c_v6StepDKbB_isClosed Qv
  -- Base obstacle `K_base := v0Stage4Obs_noCapBdy Qv ∪ K_s1_far ∪ K_s2_far`:
  let K_base : Set M := v0Stage4Obs_noCapBdy Qv ∪ K_s1_far ∪ K_s2_far
  have hKbase_cl : IsClosed K_base := (hObs_cl.union hKs1_cl).union hKs2_cl
  have hv0Obs_sub : v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ⊆ v0Stage4Obs Qv := by
    rintro y (((hW | hCol) | hNS) | hKb)
    · exact Or.inl (Or.inl (Or.inl hW))
    · exact Or.inl (Or.inl (Or.inr hCol))
    · exact Or.inr hNS
    · rcases Set.mem_iUnion.mp hKb with ⟨m, hm⟩
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩))
  have hf_raw_disj_base : Disjoint (f_raw '' parabLens2D) (K_base ∪ v6StepDKbB Qv) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ (((hObs | hS1f) | hS2f) | hKb)
    · exact Set.disjoint_left.mp hf_disj_obs ⟨p, hp, rfl⟩ (hv0Obs_sub (Or.inl hObs))
    · rcases Set.mem_iUnion.mp hS1f with ⟨⟨l, hl⟩, hyl⟩
      exact hl (hS1_fin.mem_toFinset.mpr ⟨f_raw p, hyl, hf_shell p hp⟩)
    · rcases Set.mem_iUnion.mp hS2f with ⟨⟨k, hk⟩, hjk⟩
      rcases Set.mem_iUnion.mp hjk with ⟨j, hA | hB⟩
      · exact hk (hS2_fin.mem_toFinset.mpr ⟨f_raw p, Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hA⟩)),
          lt_trans (hf_shell p hp) (by nlinarith)⟩)
      · exact hk (hS2_fin.mem_toFinset.mpr ⟨f_raw p, Or.inr (Set.mem_iUnion.mpr ⟨j, hB⟩),
          lt_trans (hf_shell p hp) (by nlinarith)⟩)
    · exact Set.disjoint_left.mp hf_disj_obs ⟨p, hp, rfl⟩ (hv0Obs_sub (Or.inr hKb))
  have hΦ_disj_base : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_base ∪ v6StepDKbB Qv) := by
    rw [Set.disjoint_left]; rintro y hy (((hObs | hS1f) | hS2f) | hKb)
    · exact Set.disjoint_left.mp hΦ_disj_obs hy (hv0Obs_sub (Or.inl hObs))
    · rcases Set.mem_iUnion.mp hS1f with ⟨⟨l, _⟩, hyl⟩
      exact Set.disjoint_left.mp hΦ_disj_full hy (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hyl⟩))))
    · rcases Set.mem_iUnion.mp hS2f with ⟨⟨k, _⟩, hjk⟩
      rcases Set.mem_iUnion.mp hjk with ⟨j, hA | hB⟩
      · exact Set.disjoint_left.mp hΦ_disj_full hy
          (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, Or.inl (Set.mem_iUnion.mpr ⟨j, hA⟩)⟩)))
      · exact Set.disjoint_left.mp hΦ_disj_full hy
          (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, Or.inr (Set.mem_iUnion.mpr ⟨j, hB⟩)⟩)))
    · exact Set.disjoint_left.mp hΦ_disj_obs hy (hv0Obs_sub (Or.inr hKb))
  -- Finset induction over `G_done ⊆ F_S1`!
  have hInd : ∀ G_done : Finset Qv.Q.S.κ, G_done ⊆ F_S1 →
      ∃ f_g : Euc 2 → M,
        ContinuousOn f_g parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f_g p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f_g '' parabLens2D)
          (K_base ∪ (⋃ m ∈ G_done, (S1.T m).stage.toThickened.thickening) ∪ v6StepDKbB Qv) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f_g p)) < (1 / 4 : ℝ) * R) := by
    intro G_done
    induction G_done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f_raw, hf_cont, hf_bdry, ?_, fun p hp => lt_trans (hf_shell p hp) (by nlinarith)⟩
      rw [Set.disjoint_left]; rintro y hy ((hB | hE) | hKb)
      · exact Set.disjoint_left.mp hf_raw_disj_base hy (Or.inl hB)
      · simp at hE
      · exact Set.disjoint_left.mp hf_raw_disj_base hy (Or.inr hKb)
    | insert l G_prev hl_not ih =>
      intro hsub
      have hl_F1 : l ∈ F_S1 := hsub (Finset.mem_insert_self l G_prev)
      have hl_F2 : l ∈ F_S2 := hF1_sub_F2 hl_F1
      obtain ⟨f_p, hfp_cont, hfp_bdry, hfp_disj, hfp_shell⟩ :=
        ih (fun m hm => hsub (Finset.mem_insert_of_mem hm))
      let K_done : Set M := ⋃ m ∈ G_prev, (S1.T m).stage.toThickened.thickening
      have hKdone_cl : IsClosed K_done :=
        isClosed_biUnion_finset fun m _ => (S1.T m).stage.toThickened.isCompact_thickening.isClosed
      obtain ⟨y₁, hy₁_S1, hd₁_S1⟩ := hS1_fin.mem_toFinset.mp hl_F1
      have hSh_l := s32c_stage1_and_sphere_in_quarter_shell Qv hLift S1 S2_r1 S'.toV0SecondSphereFamilyGen
        l hy₁_S1 hd₁_S1
      have hSph_avoid : Disjoint (Set.range (S'.sphere l).core) ((K_base ∪ K_done) ∪ v6StepDKbB Qv) := by
        rw [Set.disjoint_left]; rintro y hy ((((((hW | hCol) | hNS) | hS1f) | hS2f) | hDn) | hKb)
        · exact Set.disjoint_left.mp (S'.sphere l).disjoint_K ((S'.sphere l).range_core_subset hy) hW
        · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
          exact Set.disjoint_left.mp (S'.hDisj_collar l m) hy (Set.image_subset_range _ _ hm)
        · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
          exact Set.disjoint_left.mp (S'.hDisj_neckSlab l m) hy hm
        · rcases Set.mem_iUnion.mp hS1f with ⟨⟨m, hm_not⟩, hym⟩
          have hlm : l ≠ m := fun h => hm_not (h ▸ hl_F1)
          rw [S1.stage1_thickening_eq m] at hym
          rcases hym with hRb | hT
          · exact Set.disjoint_left.mp (S'.hDisj_foreignBase l m hlm) hy hRb
          · rcases Set.mem_iUnion.mp hT with ⟨j, hj⟩
            exact Set.disjoint_left.mp (S'.hDisj_tor l m j) hy hj
        · rcases Set.mem_iUnion.mp hS2f with ⟨⟨k, _⟩, hjk⟩
          rcases Set.mem_iUnion.mp hjk with ⟨j, hj⟩
          exact Set.disjoint_left.mp (S'.hDisj_s2Body l k j) hy hj
        · rcases Set.mem_iUnion₂.mp hDn with ⟨m, hmG, hym⟩
          have hlm : l ≠ m := fun h => hl_not (h ▸ hmG)
          rw [S1.stage1_thickening_eq m] at hym
          rcases hym with hRb | hT
          · exact Set.disjoint_left.mp (S'.hDisj_foreignBase l m hlm) hy hRb
          · rcases Set.mem_iUnion.mp hT with ⟨j, hj⟩
            exact Set.disjoint_left.mp (S'.hDisj_tor l m j) hy hj
        · rcases Set.mem_iUnion.mp hKb with ⟨m, hm⟩
          exact Set.disjoint_left.mp (hS'_capBdy l m) hy (Or.inr hm)
      have hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
          (∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖) → ∀ v : ClosedD2,
          (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ (K_base ∪ K_done) ∪ v6StepDKbB Qv →
            (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l := by
        intro u hu1 hret v hmem
        have hno := r2b_stage1_base_lt1_avoid_obs_noOwnNeck Qv hLift S1 S2_r1 W l hu1 hret v
        have hy_S1 : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ (S1.T l).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq l]
          exact Or.inl ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, v),
            ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, v), hret, rfl⟩, rfl⟩
        rcases hmem with ((((((hW | hCol) | hNS) | hS1f) | hS2f) | hDn) | hKb)
        · exact (hno.1 hW).elim
        · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩; exact (hno.2.1 m hm).elim
        · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
          by_cases hml : m = l
          · rw [hml] at hm; exact hm
          · exact (hno.2.2.1 m hml hm).elim
        · rcases Set.mem_iUnion.mp hS1f with ⟨⟨m, hm_not⟩, hym⟩
          have hlm : l ≠ m := fun h => hm_not (h ▸ hl_F1)
          exact (Set.disjoint_left.mp (S1.stage1_pw hlm) hy_S1 hym).elim
        · rcases Set.mem_iUnion.mp hS2f with ⟨⟨k, hk_not⟩, hjk⟩
          have hlk : l ≠ k := fun h => hk_not (h ▸ hl_F2)
          rcases Set.mem_iUnion.mp hjk with ⟨j, hA | hB⟩
          · exact (Set.disjoint_left.mp (S2_r1.branchBodyDisjointForeignStage1 k l hlk.symm (Sum.inl j)) hA hy_S1).elim
          · exact (Set.disjoint_left.mp (S2_r1.branchBodyDisjointForeignStage1 k l hlk.symm (Sum.inr j)) hB hy_S1).elim
        · rcases Set.mem_iUnion₂.mp hDn with ⟨m, hmG, hym⟩
          have hlm : l ≠ m := fun h => hl_not (h ▸ hmG)
          exact (Set.disjoint_left.mp (S1.stage1_pw hlm) hy_S1 hym).elim
        · rcases Set.mem_iUnion.mp hKb with ⟨m, hm⟩
          exact (hno.2.2.2 (Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩)).elim
      have hTor_avoid_out : ∀ j : Fin (S1.C l).g,
          Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) (K_base ∪ K_done) := by
        intro j; rw [Set.disjoint_left]
        rintro y hy (((((hW | hCol) | hNS) | hS1f) | hS2f) | hDn)
        · exact Set.disjoint_left.mp ((S1.t l).htor_K j) hy hW
        · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
          by_cases hml : m = l
          · subst hml; exact Set.disjoint_left.mp (S1.torus_own_collar m j) hy hm
          · exact Set.disjoint_left.mp (S1.torus_foreign_collar l m (Ne.symm hml) j) hy (Set.image_subset_range _ _ hm)
        · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
          exact Set.disjoint_left.mp (hTorNS m l j) hy hm
        · rcases Set.mem_iUnion.mp hS1f with ⟨⟨m, hm_not⟩, hym⟩
          have hlm : l ≠ m := fun h => hm_not (h ▸ hl_F1)
          have hyS1 : y ∈ (S1.T l).stage.toThickened.thickening := by
            rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
          exact Set.disjoint_left.mp (S1.stage1_pw hlm) hyS1 hym
        · rcases Set.mem_iUnion.mp hS2f with ⟨⟨k, hk_not⟩, hjk⟩
          have hlk : l ≠ k := fun h => hk_not (h ▸ hl_F2)
          have hyS1 : y ∈ (S1.T l).stage.toThickened.thickening := by
            rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
          rcases Set.mem_iUnion.mp hjk with ⟨j', hA | hB⟩
          · exact Set.disjoint_left.mp (S2_r1.branchBodyDisjointForeignStage1 k l hlk.symm (Sum.inl j')) hA hyS1
          · exact Set.disjoint_left.mp (S2_r1.branchBodyDisjointForeignStage1 k l hlk.symm (Sum.inr j')) hB hyS1
        · rcases Set.mem_iUnion₂.mp hDn with ⟨m, hmG, hym⟩
          have hlm : l ≠ m := fun h => hl_not (h ▸ hmG)
          have hyS1 : y ∈ (S1.T l).stage.toThickened.thickening := by
            rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
          exact Set.disjoint_left.mp (S1.stage1_pw hlm) hyS1 hym
      have hΦ_disj_Kout : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) ((K_base ∪ K_done) ∪ v6StepDKbB Qv) := by
        rw [Set.disjoint_left]; rintro y hy ((hB | hD) | hKb)
        · exact Set.disjoint_left.mp hΦ_disj_base hy (Or.inl hB)
        · rcases Set.mem_iUnion₂.mp hD with ⟨m, _, hym⟩
          exact Set.disjoint_left.mp hΦ_disj_full hy (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hym⟩))))
        · exact Set.disjoint_left.mp hΦ_disj_base hy (Or.inr hKb)
      have hΦ_disj_S1l : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (S1.T l).stage.toThickened.thickening :=
        hΦ_disj_full.mono_right fun y hy => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hy⟩)))
      obtain ⟨f_n, hfn_cont, hfn_bdry, hfn_disj, hfn_shell⟩ :=
        s32c_stage1_clear_one_label Qv hLift hCorner_pw ownProbe S1 hS1_own hKind hExt S2_r1
          S'.toV0SecondSphereFamilyGen l (η_r2W := extra05_r2WhitRadius η_fill)
          (c := 1 / 4) (L := 1 / 12) (by norm_num) (by norm_num) (by norm_num)
          (s32c_r2Whit_lipschitz η_fill) (hKbase_cl.union hKdone_cl)
          ((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left)
          hSph_avoid hBase_avoid_noOwn hTor_avoid_out
          (fun y hy => lt_trans (hSh_l.1 y hy) (by nlinarith))
          (fun y hy => lt_trans (hSh_l.2 y hy) (by nlinarith))
          hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj_Kout hΦ_disj_S1l
          (fun y hy => lt_trans (hΦ_shell y hy) (by nlinarith))
          hfp_cont hfp_bdry hfp_disj hfp_shell
      refine ⟨f_n, hfn_cont, hfn_bdry, ?_, hfn_shell⟩
      refine hfn_disj.mono_right ?_
      rintro y ((hB | hIns) | hKb)
      · exact Or.inl (Or.inl (Or.inl hB))
      · rcases Set.mem_iUnion₂.mp hIns with ⟨m, hm, hym⟩
        rcases Finset.mem_insert.mp hm with rfl | hmP
        · exact Or.inr hym
        · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hmP, hym⟩)))
      · exact Or.inl (Or.inr hKb)
  obtain ⟨f_s1, hfs1_cont, hfs1_bdry, hfs1_disj, hfs1_shell⟩ := hInd F_S1 (Finset.Subset.refl _)
  refine ⟨F_S2, f_s1, hF2_shell, hKs2_cl, hfs1_cont, hfs1_bdry, ?_, hfs1_shell⟩
  refine hfs1_disj.mono_right ?_
  rintro y (((hObs | hKb) | hS1all) | hS2f)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hObs)))
  · exact Or.inr hKb
  · rcases Set.mem_iUnion.mp hS1all with ⟨l, hyl⟩
    by_cases hl : l ∈ F_S1
    · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hl, hyl⟩))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hl⟩, hyl⟩))))
  · exact Or.inl (Or.inl (Or.inr hS2f))

end Stage1GlobalPass1

#print axioms s32c_r2bThetaAbsAlphaClamped_baseE0
#print axioms s32c_norm_sub_e0_gt_quarter_of_absAlpha_lt_quarter
#print axioms s32c_stage1_torus_seam_mem_base
#print axioms s32c_stage1_torus_gt_sixteenth_not_mem_base
#print axioms s32c_stage1_clear_torus_one
#print axioms s32c_stage1_clear_one_label
#print axioms s32c_stage1_pushdown_all_bB_free

end Poincare4DModern.Core
