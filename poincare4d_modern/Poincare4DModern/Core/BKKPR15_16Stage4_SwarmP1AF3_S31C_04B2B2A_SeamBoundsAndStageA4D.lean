import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B1_SeamTransitionChart4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01A0_TurnPrimitives4D

/-!
# Frontier #3 `Sub2.5` `ChildB` Meridian Tube — Module 04B2B2A: Seam Transition Uniform Bounds & Stage-A Vertical Adapter
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B2A_SeamBoundsAndStageA4D`)

Provides the first half of the seam-crossing adapter connecting `ChildBAnn_01B`'s flat downward collar
`(a_exit + δ_out • tgReflY2D flipW w, R_out • û)` in `F_base`-coordinates to `S31C_04B2A2`'s vertical
`+r` tail in `s31cMerTubeChart4D`-coordinates via the compiled transition chart `Φ_tr` (`S31C_04B2B1`):

1. **Section 1**: Linear fiber blocks (`s31cSeamL`, `s31cSeamIn1/2`, `s31cSeamBox`, `s31cSeamAT/CT1/BT2/DT2`),
   uniform compact `C²` & invertibility bounds `s31c_seamTrans_uniform_bounds` on `Φ_tr`, Taylor/MVT
   estimates `s31c_seamTrans_CT1_le`, `s31c_seamTrans_DT2_sub_id_le`, `s31c_seamTrans_T1_approx`,
   `s31c_seamTrans_T2_approx`, outward half-space estimate `s31c_seamTrans_T1_outward`, and sign
   constancy `s31c_seamTrans_det_const_sign`.
2. **Section 2 (`s31c_seam_stageA_adapter4D`)**: Pure 3D→4D vertical slide + `GL⁺(2)` framing rotation
   (`childBAnn_exists_gl2_pos_path` + `childBAnn_verticalDrop3D_bij` + `childBAnn_baseLift4D_regular`)
   from `(a_exit + δ_out • tgReflY2D flipW w, R_out • û)` down to `(a_tgt + δ_t • M_tgt w, r_mid • û)`
   strictly inside any convex open `H_out`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Linear Blocks, Compact Box, and Uniform `C²` Bounds on `Φ_tr` -/

section SeamTransBounds

lemma s31c_euc4Fst_euc2Prod (p : Euc 2 × Euc 2) :
    euc4FstCLM (euc2ProdToEuc4 p) = p.1 := by
  ext i; fin_cases i <;> rfl

lemma s31c_euc4Snd_euc2Prod (p : Euc 2 × Euc 2) :
    euc4SndCLM (euc2ProdToEuc4 p) = p.2 := by
  ext i; fin_cases i <;> rfl

/-- Linear frame map `w ↦ ![(if sgn then 1 else -1) * w 1, w 0]` matching `S31C_04B2A2`'s `+r` tail. -/
def s31cSeamL (sgn : Bool) : Euc 2 →L[ℝ] Euc 2 :=
  childBAnnMat2 0 (if sgn then (1 : ℝ) else -1) 1 0

lemma s31cSeamL_apply (sgn : Bool) (w : Euc 2) :
    s31cSeamL sgn w = WithLp.toLp 2 ![(if sgn then (1 : ℝ) else -1) * w 1, w 0] := by
  ext i; fin_cases i <;> simp [s31cSeamL, childBAnnMat2_apply]

lemma s31cSeamL_norm (sgn : Bool) (w : Euc 2) : ‖s31cSeamL sgn w‖ = ‖w‖ := by
  have hsq : ‖s31cSeamL sgn w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [s31cSeamL_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs : (if sgn then (1 : ℝ) else -1) ^ 2 = 1 := by cases sgn <;> norm_num
    calc ((if sgn then (1 : ℝ) else -1) * w 1) ^ 2 + w 0 ^ 2 =
          (if sgn then (1 : ℝ) else -1) ^ 2 * w 1 ^ 2 + w 0 ^ 2 := by ring
      _ = w 0 ^ 2 + w 1 ^ 2 := by rw [hs, one_mul]; ring
  nlinarith only [hsq, norm_nonneg (s31cSeamL sgn w), norm_nonneg w]

lemma s31cSeamL_opNorm_le (sgn : Bool) : ‖s31cSeamL sgn‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w => by rw [s31cSeamL_norm, one_mul])

lemma s31cSeamL_bijective (sgn : Bool) : Function.Bijective (s31cSeamL sgn) := by
  apply childBAnnMat2_bijective
  cases sgn <;> norm_num

/-- Canonical 2D-into-4D inclusions `q ↦ (q, 0)` and `v ↦ (0, v)`. -/
def s31cSeamIn1 : Euc 2 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))

def s31cSeamIn2 : Euc 2 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))

lemma s31cSeamIn1_apply (q : Euc 2) : s31cSeamIn1 q = euc2ProdToEuc4 (q, 0) := rfl
lemma s31cSeamIn2_apply (v : Euc 2) : s31cSeamIn2 v = euc2ProdToEuc4 (0, v) := rfl

lemma s31c_norm_euc4Fst_le (z : Euc4) : ‖euc4FstCLM z‖ ≤ ‖z‖ := by
  have hsq := v0_euc4_norm_sq_split z
  nlinarith only [hsq, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z), norm_nonneg z]

lemma s31c_norm_euc4Snd_le (z : Euc4) : ‖euc4SndCLM z‖ ≤ ‖z‖ := by
  have hsq := v0_euc4_norm_sq_split z
  nlinarith only [hsq, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z), norm_nonneg z]

lemma s31c_euc4FstCLM_opNorm_le : ‖euc4FstCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simpa using s31c_norm_euc4Fst_le z)

lemma s31c_euc4SndCLM_opNorm_le : ‖euc4SndCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simpa using s31c_norm_euc4Snd_le z)

lemma s31c_norm_euc2ProdToEuc4_sq (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have h := v0_euc4_norm_sq_split (euc2ProdToEuc4 (u, v))
  rwa [s31c_euc4Fst_euc2Prod, s31c_euc4Snd_euc2Prod] at h

lemma s31c_norm_euc2ProdToEuc4_le (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq := s31c_norm_euc2ProdToEuc4_sq u v
  nlinarith only [hsq, norm_nonneg u, norm_nonneg v, norm_nonneg (euc2ProdToEuc4 (u, v))]

lemma s31cSeamIn1_norm (q : Euc 2) : ‖s31cSeamIn1 q‖ = ‖q‖ := by
  have hsq := s31c_norm_euc2ProdToEuc4_sq q 0
  rw [norm_zero, zero_pow two_ne_zero, add_zero] at hsq
  rw [s31cSeamIn1_apply]
  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (q, 0)), norm_nonneg q]

lemma s31cSeamIn2_norm (v : Euc 2) : ‖s31cSeamIn2 v‖ = ‖v‖ := by
  have hsq := s31c_norm_euc2ProdToEuc4_sq 0 v
  rw [norm_zero, zero_pow two_ne_zero, zero_add] at hsq
  rw [s31cSeamIn2_apply]
  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (0, v)), norm_nonneg v]

lemma s31cSeamIn1_opNorm_le : ‖s31cSeamIn1‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by rw [s31cSeamIn1_norm, one_mul])

lemma s31cSeamIn2_opNorm_le : ‖s31cSeamIn2‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by rw [s31cSeamIn2_norm, one_mul])

/-- Base seam point `p₀ = (α_seam, 0)` in `(α, ψ)`-coordinates. -/
def s31cSeamP0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]

/-- Compact convex product cylinder `closedBall p δ × closedBall 0 R` in `Euc4`. -/
def s31cSeamBox (p : Euc 2) (δ R : ℝ) : Set Euc4 :=
  {z : Euc4 | ‖euc4FstCLM z - p‖ ≤ δ ∧ ‖euc4SndCLM z‖ ≤ R}

lemma s31cSeamBox_convex (p : Euc 2) (δ R : ℝ) : Convex ℝ (s31cSeamBox p δ R) := by
  have h1 : Convex ℝ {z : Euc4 | ‖euc4FstCLM z - p‖ ≤ δ} := by
    have : {z : Euc4 | ‖euc4FstCLM z - p‖ ≤ δ} = euc4FstCLM ⁻¹' Metric.closedBall p δ := by
      ext z; simp [Metric.mem_closedBall, dist_eq_norm]
    rw [this]; exact (convex_closedBall p δ).linear_preimage euc4FstCLM.toLinearMap
  have h2 : Convex ℝ {z : Euc4 | ‖euc4SndCLM z‖ ≤ R} := by
    have : {z : Euc4 | ‖euc4SndCLM z‖ ≤ R} = euc4SndCLM ⁻¹' Metric.closedBall (0 : Euc 2) R := by
      ext z; simp [Metric.mem_closedBall, dist_eq_norm]
    rw [this]; exact (convex_closedBall (0 : Euc 2) R).linear_preimage euc4SndCLM.toLinearMap
  exact h1.inter h2

lemma s31cSeamBox_isCompact (p : Euc 2) (δ R : ℝ) : IsCompact (s31cSeamBox p δ R) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_le (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isClosed_le euc4SndCLM.continuous.norm continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := ‖p‖ + max δ 0 + max R 0)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hfst : ‖euc4FstCLM z‖ ≤ ‖p‖ + δ := by
      have := norm_add_le (euc4FstCLM z - p) p
      rw [sub_add_cancel] at this; linarith [hz.1]
    have hsplit : ‖z‖ ≤ ‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ := by
      have hsq := v0_euc4_norm_sq_split z
      nlinarith only [hsq, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z), norm_nonneg z]
    linarith [hz.2, le_max_left δ 0, le_max_left R 0]

/-- The four `2 × 2` blocks of `fderiv ℝ Φ_tr z`. -/
def s31cSeamAT (Φ_tr : Euc4 → Euc4) (z : Euc4) : Euc 2 →L[ℝ] Euc 2 :=
  s31cSeamBlockU Φ_tr z

def s31cSeamCT1 (Φ_tr : Euc4 → Euc4) (z : Euc4) : Euc 2 →L[ℝ] Euc 2 :=
  euc4FstCLM.comp ((fderiv ℝ Φ_tr z).comp s31cSeamIn2)

def s31cSeamBT2 (Φ_tr : Euc4 → Euc4) (z : Euc4) : Euc 2 →L[ℝ] Euc 2 :=
  euc4SndCLM.comp ((fderiv ℝ Φ_tr z).comp s31cSeamIn1)

def s31cSeamDT2 (Φ_tr : Euc4 → Euc4) (z : Euc4) : Euc 2 →L[ℝ] Euc 2 :=
  euc4SndCLM.comp ((fderiv ℝ Φ_tr z).comp s31cSeamIn2)

lemma s31cSeamAT_eq (Φ_tr : Euc4 → Euc4) (z : Euc4) :
    s31cSeamAT Φ_tr z = euc4FstCLM.comp ((fderiv ℝ Φ_tr z).comp s31cSeamIn1) := rfl

lemma s31cSeam_block_diff_le {Φ_tr : Euc4 → Euc4} {z₁ z₂ : Euc4} {B : ℝ}
    (hB : ‖fderiv ℝ Φ_tr z₁ - fderiv ℝ Φ_tr z₂‖ ≤ B) :
    ‖s31cSeamAT Φ_tr z₁ - s31cSeamAT Φ_tr z₂‖ ≤ B ∧
    ‖s31cSeamCT1 Φ_tr z₁ - s31cSeamCT1 Φ_tr z₂‖ ≤ B ∧
    ‖s31cSeamBT2 Φ_tr z₁ - s31cSeamBT2 Φ_tr z₂‖ ≤ B ∧
    ‖s31cSeamDT2 Φ_tr z₁ - s31cSeamDT2 Φ_tr z₂‖ ≤ B := by
  have hhelp : ∀ (P : Euc4 →L[ℝ] Euc 2) (Q : Euc 2 →L[ℝ] Euc4),
      ‖P‖ ≤ 1 → ‖Q‖ ≤ 1 →
      ‖P.comp ((fderiv ℝ Φ_tr z₁).comp Q) - P.comp ((fderiv ℝ Φ_tr z₂).comp Q)‖ ≤ B := by
    intro P Q hP hQ
    have hEq : P.comp ((fderiv ℝ Φ_tr z₁).comp Q) - P.comp ((fderiv ℝ Φ_tr z₂).comp Q) =
        P.comp ((fderiv ℝ Φ_tr z₁ - fderiv ℝ Φ_tr z₂).comp Q) := by
      ext v; simp
    rw [hEq]
    calc ‖P.comp ((fderiv ℝ Φ_tr z₁ - fderiv ℝ Φ_tr z₂).comp Q)‖
        ≤ ‖P‖ * ‖(fderiv ℝ Φ_tr z₁ - fderiv ℝ Φ_tr z₂).comp Q‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖fderiv ℝ Φ_tr z₁ - fderiv ℝ Φ_tr z₂‖ * ‖Q‖) := by
          refine mul_le_mul hP (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (B * 1) := by
          rw [one_mul, one_mul]
          exact mul_le_mul hB hQ (norm_nonneg _) ((norm_nonneg _).trans hB)
      _ = B := by ring
  exact ⟨hhelp _ _ s31c_euc4FstCLM_opNorm_le s31cSeamIn1_opNorm_le,
         hhelp _ _ s31c_euc4FstCLM_opNorm_le s31cSeamIn2_opNorm_le,
         hhelp _ _ s31c_euc4SndCLM_opNorm_le s31cSeamIn1_opNorm_le,
         hhelp _ _ s31c_euc4SndCLM_opNorm_le s31cSeamIn2_opNorm_le⟩

lemma s31cSeam_block_norm_le {Φ_tr : Euc4 → Euc4} {z : Euc4} {M : ℝ}
    (hM : ‖fderiv ℝ Φ_tr z‖ ≤ M) :
    ‖s31cSeamAT Φ_tr z‖ ≤ M ∧ ‖s31cSeamCT1 Φ_tr z‖ ≤ M ∧
    ‖s31cSeamBT2 Φ_tr z‖ ≤ M ∧ ‖s31cSeamDT2 Φ_tr z‖ ≤ M := by
  have hhelp : ∀ (P : Euc4 →L[ℝ] Euc 2) (Q : Euc 2 →L[ℝ] Euc4),
      ‖P‖ ≤ 1 → ‖Q‖ ≤ 1 → ‖P.comp ((fderiv ℝ Φ_tr z).comp Q)‖ ≤ M := by
    intro P Q hP hQ
    calc ‖P.comp ((fderiv ℝ Φ_tr z).comp Q)‖
        ≤ ‖P‖ * (‖fderiv ℝ Φ_tr z‖ * ‖Q‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (M * 1) := by
          refine mul_le_mul hP (mul_le_mul hM hQ (norm_nonneg _) ((norm_nonneg _).trans hM))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = M := by ring
  exact ⟨hhelp _ _ s31c_euc4FstCLM_opNorm_le s31cSeamIn1_opNorm_le,
         hhelp _ _ s31c_euc4FstCLM_opNorm_le s31cSeamIn2_opNorm_le,
         hhelp _ _ s31c_euc4SndCLM_opNorm_le s31cSeamIn1_opNorm_le,
         hhelp _ _ s31c_euc4SndCLM_opNorm_le s31cSeamIn2_opNorm_le⟩

/-- Radial projection onto `ClosedD2 = closedBall 0 1` in `Euc 2`. -/
def s31cRadProj2 (v : Euc 2) : Euc 2 :=
  if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v

lemma s31cRadProj2_norm_le (v : Euc 2) : ‖s31cRadProj2 v‖ ≤ 1 := by
  unfold s31cRadProj2; split_ifs with h
  · exact h
  · have hpos : 0 < ‖v‖ := by linarith
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

lemma s31cRadProj2_sub_norm (v : Euc 2) : ‖v - s31cRadProj2 v‖ = max 0 (‖v‖ - 1) := by
  unfold s31cRadProj2; split_ifs with h
  · rw [sub_self, norm_zero, max_eq_left (by linarith)]
  · have hpos : 0 < ‖v‖ := by linarith
    have hgt : 0 < ‖v‖ - 1 := by linarith
    have heq : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (by
      have : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith)]
    rw [sub_mul, one_mul, inv_mul_cancel₀ hpos.ne', max_eq_right hgt.le]

/-- **Uniform Compact `C²` & Invertibility Bounds on `Φ_tr` (`s31c_seamTrans_uniform_bounds`)**:
Produces a compact convex cylinder `s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) ⊆ W_tr` on which `fderiv Φ_tr`
is bounded and `M_T`-Lipschitz, `s31cSeamAT Φ_tr z` is uniformly `c_A`-bounded below, and the outward
normal slope `inner (A_T (p₀, v) e₀) z_seam` is uniformly bounded below by `c_out > 0`. -/
theorem s31c_seamTrans_uniform_bounds
    {z_seam : BoundaryS1} {W_tr : Set Euc4} {Φ_tr : Euc4 → Euc4}
    (hW_open : IsOpen W_tr) (hW_disc : s31cSeamDisc4D ⊆ W_tr)
    (hΦ_cd : ContDiffOn ℝ ∞ Φ_tr W_tr)
    (hΦ_deriv : ∀ (v : Euc 2), ‖v‖ ≤ 1 →
      (∀ dv : Euc 2, fderiv ℝ Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (euc2ProdToEuc4 (0, dv)) =
        euc2ProdToEuc4 (0, dv)) ∧
      Function.Bijective (s31cSeamBlockU Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v))) ∧
      inner ℝ (s31cSeamBlockU Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![0, 1])) z_seam.1 = 0 ∧
      0 < inner ℝ (s31cSeamBlockU Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![1, 0])) z_seam.1) :
    ∃ (δ₀ ε₀ c_A c_out M_T : ℝ),
      0 < δ₀ ∧ δ₀ ≤ 1 / 16 ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      0 < c_A ∧ 0 < c_out ∧ 1 ≤ M_T ∧
      s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) ⊆ W_tr ∧
      (∀ z ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀), ‖fderiv ℝ Φ_tr z‖ ≤ M_T) ∧
      (∀ z₁ ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀), ∀ z₂ ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀),
        ‖fderiv ℝ Φ_tr z₁ - fderiv ℝ Φ_tr z₂‖ ≤ M_T * ‖z₁ - z₂‖) ∧
      (∀ z ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀), ∀ h : Euc 2, c_A * ‖h‖ ≤ ‖s31cSeamAT Φ_tr z h‖) ∧
      (∀ v : Euc 2, ‖v‖ ≤ 1 →
        c_out ≤ inner ℝ (s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![1, 0])) z_seam.1) := by
  obtain ⟨r₁, hr₁0, hr₁_sub⟩ := s31cSeamDisc4D_isCompact.exists_thickening_subset_open hW_open hW_disc
  let r₂ : ℝ := min (r₁ / 4) (1 / 16)
  have hr₂0 : 0 < r₂ := lt_min (by positivity) (by norm_num)
  have hr₂_le : r₂ ≤ 1 / 16 := min_le_right _ _
  have hK₂_sub : s31cSeamBox s31cSeamP0 r₂ (1 + r₂) ⊆ W_tr := fun z hz => by
    apply hr₁_sub
    rw [Metric.mem_thickening_iff]
    let v_p := s31cRadProj2 (euc4SndCLM z)
    refine ⟨euc2ProdToEuc4 (s31cSeamP0, v_p),
      ⟨(s31cSeamP0, v_p), ⟨rfl, mem_closedBall_zero_iff.mpr (s31cRadProj2_norm_le _)⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsplit : z - euc2ProdToEuc4 (s31cSeamP0, v_p) =
        euc2ProdToEuc4 (euc4FstCLM z - s31cSeamP0, euc4SndCLM z - v_p) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      change euc2ProdToEuc4CLM (euc4FstCLM z, euc4SndCLM z) - euc2ProdToEuc4CLM (s31cSeamP0, v_p) =
        euc2ProdToEuc4CLM (euc4FstCLM z - s31cSeamP0, euc4SndCLM z - v_p)
      rw [← map_sub]; rfl
    rw [hsplit]
    have h1 := s31c_norm_euc2ProdToEuc4_le (euc4FstCLM z - s31cSeamP0) (euc4SndCLM z - v_p)
    have h2 : ‖euc4SndCLM z - v_p‖ ≤ r₂ := by
      rw [s31cRadProj2_sub_norm]; exact max_le hr₂0.le (by linarith [hz.2])
    have hr₂_r₁ : r₂ ≤ r₁ / 4 := min_le_left _ _
    linarith [hz.1]
  have hK₂_cpt : IsCompact (s31cSeamBox s31cSeamP0 r₂ (1 + r₂)) := s31cSeamBox_isCompact _ _ _
  have hK₂_ne : (s31cSeamBox s31cSeamP0 r₂ (1 + r₂)).Nonempty :=
    ⟨euc2ProdToEuc4 (s31cSeamP0, 0), by simp [s31cSeamBox, s31c_euc4Fst_euc2Prod, s31c_euc4Snd_euc2Prod, hr₂0.le]; linarith⟩
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ Φ_tr) W_tr := hΦ_cd.fderiv_of_isOpen hW_open (by simp)
  have hfd2_cd : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ Φ_tr)) W_tr := hfd_cd.fderiv_of_isOpen hW_open (by simp)
  obtain ⟨z₁, _, hz₁_max⟩ := hK₂_cpt.exists_isMaxOn hK₂_ne (hfd_cd.continuousOn.norm.mono hK₂_sub)
  obtain ⟨z₂, _, hz₂_max⟩ := hK₂_cpt.exists_isMaxOn hK₂_ne (hfd2_cd.continuousOn.norm.mono hK₂_sub)
  let M_T : ℝ := max 1 (max ‖fderiv ℝ Φ_tr z₁‖ ‖fderiv ℝ (fderiv ℝ Φ_tr) z₂‖)
  have hMT1 : 1 ≤ M_T := le_max_left _ _
  have hfd_bd : ∀ z ∈ s31cSeamBox s31cSeamP0 r₂ (1 + r₂), ‖fderiv ℝ Φ_tr z‖ ≤ M_T := fun z hz =>
    (hz₁_max hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hfd2_bd : ∀ z ∈ s31cSeamBox s31cSeamP0 r₂ (1 + r₂), ‖fderiv ℝ (fderiv ℝ Φ_tr) z‖ ≤ M_T := fun z hz =>
    (hz₂_max hz).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hfd_lip : ∀ z₁' ∈ s31cSeamBox s31cSeamP0 r₂ (1 + r₂),
      ∀ z₂' ∈ s31cSeamBox s31cSeamP0 r₂ (1 + r₂),
      ‖fderiv ℝ Φ_tr z₁' - fderiv ℝ Φ_tr z₂'‖ ≤ M_T * ‖z₁' - z₂'‖ := fun z₁' hz₁' z₂' hz₂' =>
    (s31cSeamBox_convex s31cSeamP0 r₂ (1 + r₂)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hfd_cd.contDiffAt (hW_open.mem_nhds (hK₂_sub hz))).differentiableAt (by simp))
      hfd2_bd hz₂' hz₁'
  -- Uniform lower bound `2 * c_A > 0` for `‖s31cSeamAT Φ_tr (p₀, v) h‖` on `ClosedD2 × S¹`:
  let gA : Euc 2 × Euc 2 → ℝ := fun p => ‖s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, p.1)) p.2‖
  have hgA_cont : ContinuousOn gA (ClosedD2 ×ˢ Metric.sphere (0 : Euc 2) 1) := by
    have hq : Continuous (fun p : Euc 2 × Euc 2 => euc2ProdToEuc4 (s31cSeamP0, p.1)) :=
      euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_fst)
    have hfd_on : ContinuousOn (fun p : Euc 2 × Euc 2 => fderiv ℝ Φ_tr (euc2ProdToEuc4 (s31cSeamP0, p.1)))
        (ClosedD2 ×ˢ Metric.sphere (0 : Euc 2) 1) :=
      hfd_cd.continuousOn.comp hq.continuousOn (fun p hp => hW_disc ⟨(s31cSeamP0, p.1), ⟨rfl, hp.1⟩, rfl⟩)
    have hAT_on : ContinuousOn (fun p : Euc 2 × Euc 2 =>
        s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, p.1)) p.2)
        (ClosedD2 ×ˢ Metric.sphere (0 : Euc 2) 1) := by
      have h1 := hfd_on.clm_apply (s31cSeamIn1.continuous.comp continuous_snd).continuousOn
      exact euc4FstCLM.continuous.comp_continuousOn h1
    exact hAT_on.norm
  have hCS_cpt : IsCompact (ClosedD2 ×ˢ Metric.sphere (0 : Euc 2) 1) :=
    (isCompact_closedBall (0 : Euc 2) 1).prod (isCompact_sphere 0 1)
  have hCS_ne : (ClosedD2 ×ˢ Metric.sphere (0 : Euc 2) 1).Nonempty :=
    ⟨(0, WithLp.toLp 2 ![1, 0]), by simp [ClosedD2],
      by rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hCS_cpt.exists_isMinOn hCS_ne hgA_cont
  have hgA_pos : 0 < gA p_min := by
    have hbij := (hΦ_deriv p_min.1 (mem_closedBall_zero_iff.mp hp_min_mem.1)).2.1
    have hne0 : p_min.2 ≠ 0 := by
      intro h0; have := mem_sphere_zero_iff_norm.mp hp_min_mem.2; rw [h0, norm_zero] at this; norm_num at this
    have hval_ne : s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, p_min.1)) p_min.2 ≠ 0 := by
      intro h0; exact hne0 ((injective_iff_map_eq_zero _).mp hbij.1 p_min.2 h0)
    exact norm_pos_iff.mpr hval_ne
  let c_A : ℝ := gA p_min / 2
  have hcA0 : 0 < c_A := half_pos hgA_pos
  -- Uniform lower bound `c_out > 0` for `inner (A_T (p₀, v) e₀) z_seam` on `ClosedD2`:
  let gOut : Euc 2 → ℝ := fun v =>
    inner ℝ (s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![1, 0])) z_seam.1
  have hgOut_cont : ContinuousOn gOut ClosedD2 := by
    have hq : Continuous (fun v : Euc 2 => euc2ProdToEuc4 (s31cSeamP0, v)) :=
      euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id)
    have hfd_on : ContinuousOn (fun v : Euc 2 => fderiv ℝ Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v))) ClosedD2 :=
      hfd_cd.continuousOn.comp hq.continuousOn (fun v hv => hW_disc ⟨(s31cSeamP0, v), ⟨rfl, hv⟩, rfl⟩)
    have hv_on : ContinuousOn (fun v : Euc 2 =>
        s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![1, 0])) ClosedD2 :=
      euc4FstCLM.continuous.comp_continuousOn (hfd_on.clm_apply continuousOn_const)
    exact hv_on.inner continuousOn_const
  obtain ⟨v_min, hv_min_mem, hv_min⟩ :=
    (isCompact_closedBall (0 : Euc 2) 1).exists_isMinOn ⟨0, by simp⟩ hgOut_cont
  let c_out : ℝ := gOut v_min
  have hcout0 : 0 < c_out := (hΦ_deriv v_min (mem_closedBall_zero_iff.mp hv_min_mem)).2.2.2
  -- Shrink `δ₀ = ε₀` so `‖A_T z - A_T (p₀, v_p)‖ ≤ c_A` on `s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀)`:
  let δ₀ : ℝ := min r₂ (c_A / (4 * M_T))
  have hδ₀0 : 0 < δ₀ := lt_min hr₂0 (by positivity)
  have hδ₀_r₂ : δ₀ ≤ r₂ := min_le_left _ _
  have hδ₀_cA : δ₀ ≤ c_A / (4 * M_T) := min_le_right _ _
  have hBox_sub_K2 : s31cSeamBox s31cSeamP0 δ₀ (1 + δ₀) ⊆ s31cSeamBox s31cSeamP0 r₂ (1 + r₂) :=
    fun z hz => ⟨hz.1.trans hδ₀_r₂, by linarith [hz.2, hδ₀_r₂]⟩
  refine ⟨δ₀, δ₀, c_A, c_out, M_T, hδ₀0, hδ₀_r₂.trans hr₂_le, hδ₀0, hδ₀_r₂.trans hr₂_le,
    hcA0, hcout0, hMT1, hBox_sub_K2.trans hK₂_sub,
    fun z hz => hfd_bd z (hBox_sub_K2 hz),
    fun z₁' hz₁' z₂' hz₂' => hfd_lip z₁' (hBox_sub_K2 hz₁') z₂' (hBox_sub_K2 hz₂'),
    ?_, fun v hv => hv_min (mem_closedBall_zero_iff.mpr hv)⟩
  intro z hz h
  by_cases hh : h = 0
  · rw [hh, norm_zero, mul_zero]; exact norm_nonneg _
  · have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    let u_h : Euc 2 := ‖h‖⁻¹ • h
    have huh1 : ‖u_h‖ = 1 := by
      dsimp only [u_h]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhpos.le), inv_mul_cancel₀ hhpos.ne']
    let v_p : Euc 2 := s31cRadProj2 (euc4SndCLM z)
    let z_p : Euc4 := euc2ProdToEuc4 (s31cSeamP0, v_p)
    have hzp_box : z_p ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + δ₀) := by
      refine ⟨by simp [z_p, s31c_euc4Fst_euc2Prod, hδ₀0.le], ?_⟩
      simp only [z_p, s31c_euc4Snd_euc2Prod]
      linarith [s31cRadProj2_norm_le (euc4SndCLM z), hδ₀0]
    have hdist_zp : ‖z - z_p‖ ≤ 2 * δ₀ := by
      have hsplit : z - z_p = euc2ProdToEuc4 (euc4FstCLM z - s31cSeamP0, euc4SndCLM z - v_p) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
        change euc2ProdToEuc4CLM (euc4FstCLM z, euc4SndCLM z) - euc2ProdToEuc4CLM (s31cSeamP0, v_p) =
          euc2ProdToEuc4CLM (euc4FstCLM z - s31cSeamP0, euc4SndCLM z - v_p)
        rw [← map_sub]; rfl
      rw [hsplit]
      have h1 := s31c_norm_euc2ProdToEuc4_le (euc4FstCLM z - s31cSeamP0) (euc4SndCLM z - v_p)
      have h2 : ‖euc4SndCLM z - v_p‖ ≤ δ₀ := by
        rw [s31cRadProj2_sub_norm]; exact max_le hδ₀0.le (by linarith [hz.2])
      linarith [hz.1]
    have hAT_diff : ‖s31cSeamAT Φ_tr z - s31cSeamAT Φ_tr z_p‖ ≤ c_A / 2 := by
      have h1 := (s31cSeam_block_diff_le (hfd_lip z (hBox_sub_K2 hz) z_p (hBox_sub_K2 hzp_box))).1
      have h2 : M_T * ‖z - z_p‖ ≤ M_T * (2 * δ₀) := mul_le_mul_of_nonneg_left hdist_zp (by linarith)
      have h3 : M_T * (2 * δ₀) ≤ c_A / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_T)).mp hδ₀_cA
        nlinarith only [this]
      exact h1.trans (h2.trans h3)
    have hbase : 2 * c_A ≤ ‖s31cSeamAT Φ_tr z_p u_h‖ := by
      have hmem : (v_p, u_h) ∈ ClosedD2 ×ˢ Metric.sphere (0 : Euc 2) 1 :=
        ⟨mem_closedBall_zero_iff.mpr (s31cRadProj2_norm_le _), mem_sphere_zero_iff_norm.mpr huh1⟩
      have hm : gA p_min ≤ gA (v_p, u_h) := hp_min hmem
      have h2 : 2 * c_A = gA p_min := by dsimp only [c_A]; ring
      exact h2.le.trans hm
    have herr : ‖(s31cSeamAT Φ_tr z - s31cSeamAT Φ_tr z_p) u_h‖ ≤ c_A / 2 := by
      calc ‖(s31cSeamAT Φ_tr z - s31cSeamAT Φ_tr z_p) u_h‖
          ≤ ‖s31cSeamAT Φ_tr z - s31cSeamAT Φ_tr z_p‖ * ‖u_h‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (c_A / 2) * 1 := by rw [huh1]; exact mul_le_mul_of_nonneg_right hAT_diff zero_le_one
        _ = c_A / 2 := mul_one _
    have hunit : c_A ≤ ‖s31cSeamAT Φ_tr z u_h‖ := by
      have htri := norm_add_le (s31cSeamAT Φ_tr z u_h) ((s31cSeamAT Φ_tr z_p - s31cSeamAT Φ_tr z) u_h)
      have hsub : s31cSeamAT Φ_tr z u_h + (s31cSeamAT Φ_tr z_p - s31cSeamAT Φ_tr z) u_h = s31cSeamAT Φ_tr z_p u_h := by
        simp
      rw [hsub] at htri
      have hsym : ‖(s31cSeamAT Φ_tr z_p - s31cSeamAT Φ_tr z) u_h‖ =
          ‖(s31cSeamAT Φ_tr z - s31cSeamAT Φ_tr z_p) u_h‖ := by
        rw [← norm_neg]; congr 1; simp
      linarith
    have hscale : h = ‖h‖ • u_h := by
      dsimp only [u_h]; rw [smul_smul, mul_inv_cancel₀ hhpos.ne', one_smul]
    conv_rhs => rw [hscale, map_smul, norm_smul, Real.norm_of_nonneg hhpos.le]
    nlinarith only [hunit, hhpos]

/-- Block estimate `‖C_T1(q, v)‖ ≤ M_T (‖q - p₀‖ + max 0 (‖v‖ - 1))` on `s31cSeamBox`. -/
lemma s31c_seamTrans_CT1_le
    {Φ_tr : Euc4 → Euc4} {δ₀ ε₀ M_T : ℝ} (hδ₀ : 0 < δ₀) (hε₀ : 0 < ε₀) (hMT : 0 ≤ M_T)
    (hLip : ∀ z₁ ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀), ∀ z₂ ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀),
      ‖fderiv ℝ Φ_tr z₁ - fderiv ℝ Φ_tr z₂‖ ≤ M_T * ‖z₁ - z₂‖)
    (hD0 : ∀ v : Euc 2, ‖v‖ ≤ 1 → ∀ dv : Euc 2,
      fderiv ℝ Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (euc2ProdToEuc4 (0, dv)) = euc2ProdToEuc4 (0, dv))
    {q v : Euc 2} (hq : ‖q - s31cSeamP0‖ ≤ δ₀) (hv : ‖v‖ ≤ 1 + ε₀) :
    ‖s31cSeamCT1 Φ_tr (euc2ProdToEuc4 (q, v))‖ ≤ M_T * (‖q - s31cSeamP0‖ + max 0 (‖v‖ - 1)) := by
  let v_p := s31cRadProj2 v
  have h0 : s31cSeamCT1 Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v_p)) = 0 := by
    ext dv i
    change (euc4FstCLM (fderiv ℝ Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v_p)) (euc2ProdToEuc4 (0, dv)))) i = 0
    rw [hD0 v_p (s31cRadProj2_norm_le v) dv, s31c_euc4Fst_euc2Prod]; rfl
  have hz1 : euc2ProdToEuc4 (q, v) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := by
    simp [s31cSeamBox, s31c_euc4Fst_euc2Prod, s31c_euc4Snd_euc2Prod, hq, hv]
  have hz2 : euc2ProdToEuc4 (s31cSeamP0, v_p) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := by
    simp only [s31cSeamBox, mem_ofPred_eq, s31c_euc4Fst_euc2Prod, s31c_euc4Snd_euc2Prod, sub_self, norm_zero]
    exact ⟨hδ₀.le, (s31cRadProj2_norm_le v).trans (by linarith)⟩
  have h1 := (s31cSeam_block_diff_le (hLip _ hz1 _ hz2)).2.1
  rw [h0, sub_zero] at h1
  have hdist : ‖euc2ProdToEuc4 (q, v) - euc2ProdToEuc4 (s31cSeamP0, v_p)‖ ≤
      ‖q - s31cSeamP0‖ + max 0 (‖v‖ - 1) := by
    have hsub : euc2ProdToEuc4 (q, v) - euc2ProdToEuc4 (s31cSeamP0, v_p) =
        euc2ProdToEuc4 (q - s31cSeamP0, v - v_p) := by
      change euc2ProdToEuc4CLM (q, v) - euc2ProdToEuc4CLM (s31cSeamP0, v_p) = _
      rw [← map_sub]; rfl
    rw [hsub, ← s31cRadProj2_sub_norm v]
    exact s31c_norm_euc2ProdToEuc4_le _ _
  exact h1.trans (mul_le_mul_of_nonneg_left hdist hMT)

/-- Block estimate `‖D_T2(q, v) - id‖ ≤ M_T (‖q - p₀‖ + max 0 (‖v‖ - 1))` on `s31cSeamBox`. -/
lemma s31c_seamTrans_DT2_sub_id_le
    {Φ_tr : Euc4 → Euc4} {δ₀ ε₀ M_T : ℝ} (hδ₀ : 0 < δ₀) (hε₀ : 0 < ε₀) (hMT : 0 ≤ M_T)
    (hLip : ∀ z₁ ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀), ∀ z₂ ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀),
      ‖fderiv ℝ Φ_tr z₁ - fderiv ℝ Φ_tr z₂‖ ≤ M_T * ‖z₁ - z₂‖)
    (hD0 : ∀ v : Euc 2, ‖v‖ ≤ 1 → ∀ dv : Euc 2,
      fderiv ℝ Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (euc2ProdToEuc4 (0, dv)) = euc2ProdToEuc4 (0, dv))
    {q v : Euc 2} (hq : ‖q - s31cSeamP0‖ ≤ δ₀) (hv : ‖v‖ ≤ 1 + ε₀) :
    ‖s31cSeamDT2 Φ_tr (euc2ProdToEuc4 (q, v)) - ContinuousLinearMap.id ℝ (Euc 2)‖ ≤
      M_T * (‖q - s31cSeamP0‖ + max 0 (‖v‖ - 1)) := by
  let v_p := s31cRadProj2 v
  have hid : s31cSeamDT2 Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v_p)) = ContinuousLinearMap.id ℝ (Euc 2) := by
    ext dv; change (euc4SndCLM (fderiv ℝ Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v_p)) (euc2ProdToEuc4 (0, dv)))) _ = _
    rw [hD0 v_p (s31cRadProj2_norm_le v) dv, s31c_euc4Snd_euc2Prod]; rfl
  have hz1 : euc2ProdToEuc4 (q, v) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := by
    simp [s31cSeamBox, s31c_euc4Fst_euc2Prod, s31c_euc4Snd_euc2Prod, hq, hv]
  have hz2 : euc2ProdToEuc4 (s31cSeamP0, v_p) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := by
    simp only [s31cSeamBox, mem_ofPred_eq, s31c_euc4Fst_euc2Prod, s31c_euc4Snd_euc2Prod, sub_self, norm_zero]
    exact ⟨hδ₀.le, (s31cRadProj2_norm_le v).trans (by linarith)⟩
  have h1 := (s31cSeam_block_diff_le (hLip _ hz1 _ hz2)).2.2.2
  rw [hid] at h1
  have hdist : ‖euc2ProdToEuc4 (q, v) - euc2ProdToEuc4 (s31cSeamP0, v_p)‖ ≤
      ‖q - s31cSeamP0‖ + max 0 (‖v‖ - 1) := by
    have hsub : euc2ProdToEuc4 (q, v) - euc2ProdToEuc4 (s31cSeamP0, v_p) =
        euc2ProdToEuc4 (q - s31cSeamP0, v - v_p) := by
      change euc2ProdToEuc4CLM (q, v) - euc2ProdToEuc4CLM (s31cSeamP0, v_p) = _
      rw [← map_sub]; rfl
    rw [hsub, ← s31cRadProj2_sub_norm v]
    exact s31c_norm_euc2ProdToEuc4_le _ _
  exact h1.trans (mul_le_mul_of_nonneg_left hdist hMT)

/-- First-order Taylor estimate for `T₁(q, v) = euc4FstCLM (Φ_tr (q, v))` on `s31cSeamBox`. -/
lemma s31c_seamTrans_T1_approx
    {u_seam : Euc 2} {W_tr : Set Euc4} {Φ_tr : Euc4 → Euc4} {δ₀ ε₀ M_T : ℝ}
    (hδ₀ : 0 < δ₀) (hε₀ : 0 < ε₀) (hMT : 0 ≤ M_T)
    (hW_open : IsOpen W_tr) (hBox_sub : s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) ⊆ W_tr)
    (hΦ_cd : ContDiffOn ℝ ∞ Φ_tr W_tr)
    (hΦ_disc : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) = euc2ProdToEuc4 (u_seam, v))
    (hLip : ∀ z₁ ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀), ∀ z₂ ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀),
      ‖fderiv ℝ Φ_tr z₁ - fderiv ℝ Φ_tr z₂‖ ≤ M_T * ‖z₁ - z₂‖)
    (hD0 : ∀ v : Euc 2, ‖v‖ ≤ 1 → ∀ dv : Euc 2,
      fderiv ℝ Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (euc2ProdToEuc4 (0, dv)) = euc2ProdToEuc4 (0, dv))
    {q v : Euc 2} (hq : ‖q - s31cSeamP0‖ ≤ δ₀) (hv : ‖v‖ ≤ 1 + ε₀) :
    let ρ := max 0 (‖v‖ - 1)
    ‖euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam -
      s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, s31cRadProj2 v)) (q - s31cSeamP0)‖ ≤
      M_T * (ρ ^ 2 + ρ * ‖q - s31cSeamP0‖ + ‖q - s31cSeamP0‖ ^ 2) := by
  intro ρ
  let v_p := s31cRadProj2 v
  have hvp_le : ‖v_p‖ ≤ 1 := s31cRadProj2_norm_le v
  have hρ_eq : ‖v - v_p‖ = ρ := s31cRadProj2_sub_norm v
  -- Step 1: `‖T₁(p₀, v) - u_seam‖ ≤ M_T * ρ^2` along segment `[v_p, v]`:
  have hstep1 : ‖euc4FstCLM (Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v))) - u_seam‖ ≤ M_T * ρ ^ 2 := by
    let g₁ : Euc 2 → Euc 2 := fun w => euc4FstCLM (Φ_tr (euc2ProdToEuc4 (s31cSeamP0, w)))
    have hg1_vp : g₁ v_p = u_seam := by
      dsimp only [g₁]; rw [hΦ_disc v_p hvp_le, s31c_euc4Fst_euc2Prod]
    rw [← hg1_vp]
    have hseg_box : ∀ w ∈ segment ℝ v_p v, ‖w‖ ≤ 1 + ρ ∧ ‖w‖ ≤ 1 + ε₀ := fun w hw => by
      rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
      have hρ0 : 0 ≤ ρ := le_max_left _ _
      have hnv : ‖v‖ ≤ 1 + ρ := by dsimp only [ρ]; linarith [le_max_right (0 : ℝ) (‖v‖ - 1)]
      have h1 : ‖a • v_p + b • v‖ ≤ a * ‖v_p‖ + b * ‖v‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      exact ⟨by nlinarith only [h1, ha, hb, hab, hvp_le, hnv, hρ0], by nlinarith only [h1, ha, hb, hab, hvp_le, hv, hε₀]⟩
    have hm := (convex_segment v_p v).norm_image_sub_le_of_norm_fderiv_le (f := g₁) (C := M_T * ρ)
      (fun w hw => by
        have hmem : euc2ProdToEuc4 (s31cSeamP0, w) ∈ W_tr := hBox_sub ⟨by simp [s31c_euc4Fst_euc2Prod, hδ₀.le],
          by simp [s31c_euc4Snd_euc2Prod, (hseg_box w hw).2]⟩
        have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ (fun u : Euc 2 => euc2ProdToEuc4 (s31cSeamP0, u)) w :=
          (s31cSeamIn2.differentiableAt.const_add (euc2ProdToEuc4 (s31cSeamP0, 0))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun u => by
              change euc2ProdToEuc4CLM (s31cSeamP0, u) = euc2ProdToEuc4CLM (s31cSeamP0, 0) + euc2ProdToEuc4CLM (0, u)
              rw [← map_add]; simp)
        exact euc4FstCLM.differentiableAt.comp _ (h1.comp w h2))
      (fun w hw => by
        have hmem : euc2ProdToEuc4 (s31cSeamP0, w) ∈ W_tr := hBox_sub ⟨by simp [s31c_euc4Fst_euc2Prod, hδ₀.le],
          by simp [s31c_euc4Snd_euc2Prod, (hseg_box w hw).2]⟩
        have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by simp)
        have h2 : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (s31cSeamP0, u)) s31cSeamIn2 w := by
          have := (s31cSeamIn2.hasFDerivAt (x := w)).const_add (euc2ProdToEuc4 (s31cSeamP0, 0))
          exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
            change euc2ProdToEuc4CLM (s31cSeamP0, u) = euc2ProdToEuc4CLM (s31cSeamP0, 0) + euc2ProdToEuc4CLM (0, u)
            rw [← map_add]; simp)
        have hfd : fderiv ℝ g₁ w = s31cSeamCT1 Φ_tr (euc2ProdToEuc4 (s31cSeamP0, w)) :=
          ((euc4FstCLM.hasFDerivAt.comp _ (h1.hasFDerivAt.comp w h2))).fderiv
        rw [hfd]
        have hbd := s31c_seamTrans_CT1_le hδ₀ hε₀ hMT hLip hD0 (q := s31cSeamP0) (v := w)
          (by simp [hδ₀.le]) (hseg_box w hw).2
        simp only [sub_self, norm_zero, zero_add] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_left (max_le (le_max_left 0 _) (by linarith [(hseg_box w hw).1])) hMT))
      (left_mem_segment ℝ v_p v) (right_mem_segment ℝ v_p v)
    rw [hρ_eq] at hm; nlinarith only [hm]
  -- Step 2: `‖T₁(q, v) - T₁(p₀, v) - A_T(p₀, v_p)(q - p₀)‖ ≤ M_T * (ρ + ‖q - p₀‖) * ‖q - p₀‖` along `[p₀, q]`:
  have hstep2 : ‖euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - euc4FstCLM (Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v))) -
      s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v_p)) (q - s31cSeamP0)‖ ≤
      M_T * (ρ + ‖q - s31cSeamP0‖) * ‖q - s31cSeamP0‖ := by
    let A0 := s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v_p))
    let g₂ : Euc 2 → Euc 2 := fun r => euc4FstCLM (Φ_tr (euc2ProdToEuc4 (r, v))) - A0 (r - s31cSeamP0)
    have hEq : g₂ q - g₂ s31cSeamP0 =
        euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - euc4FstCLM (Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v))) -
          A0 (q - s31cSeamP0) := by
      dsimp only [g₂]; simp; abel
    rw [← hEq]
    have hseg_q : ∀ r ∈ segment ℝ s31cSeamP0 q, ‖r - s31cSeamP0‖ ≤ ‖q - s31cSeamP0‖ := fun r hr => by
      rcases hr with ⟨a, b, ha, hb, hab, rfl⟩
      have heq : a • s31cSeamP0 + b • q - s31cSeamP0 = b • (q - s31cSeamP0) := by
        have ha' : a = 1 - b := by linarith
        rw [ha', sub_smul, one_smul, smul_sub]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact (convex_segment s31cSeamP0 q).norm_image_sub_le_of_norm_fderiv_le (f := g₂)
      (C := M_T * (ρ + ‖q - s31cSeamP0‖))
      (fun r hr => by
        have hr_box : euc2ProdToEuc4 (r, v) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) :=
          ⟨by simpa [s31c_euc4Fst_euc2Prod] using (hseg_q r hr).trans hq, by simpa [s31c_euc4Snd_euc2Prod] using hv⟩
        have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds (hBox_sub hr_box))).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ (fun u : Euc 2 => euc2ProdToEuc4 (u, v)) r :=
          (s31cSeamIn1.differentiableAt.add (differentiableAt_const (euc2ProdToEuc4 (0, v)))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun u => by
              change euc2ProdToEuc4CLM (u, v) = euc2ProdToEuc4CLM (u, 0) + euc2ProdToEuc4CLM (0, v)
              rw [← map_add]; simp)
        exact (euc4FstCLM.differentiableAt.comp _ (h1.comp r h2)).sub
          (A0.differentiableAt.comp r (differentiableAt_id.sub (differentiableAt_const _))))
      (fun r hr => by
        have hr_box : euc2ProdToEuc4 (r, v) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) :=
          ⟨by simpa [s31c_euc4Fst_euc2Prod] using (hseg_q r hr).trans hq, by simpa [s31c_euc4Snd_euc2Prod] using hv⟩
        have hp_box : euc2ProdToEuc4 (s31cSeamP0, v_p) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) :=
          ⟨by simp [s31c_euc4Fst_euc2Prod, hδ₀.le], by simp [s31c_euc4Snd_euc2Prod]; linarith [hvp_le, hε₀]⟩
        have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds (hBox_sub hr_box))).differentiableAt (by simp)
        have h2 : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (u, v)) s31cSeamIn1 r := by
          have := (s31cSeamIn1.hasFDerivAt (x := r)).add_const (euc2ProdToEuc4 (0, v))
          exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
            change euc2ProdToEuc4CLM (u, v) = euc2ProdToEuc4CLM (u, 0) + euc2ProdToEuc4CLM (0, v)
            rw [← map_add]; simp)
        have h3 : HasFDerivAt (fun u : Euc 2 => A0 (u - s31cSeamP0)) A0 r :=
          (A0.hasFDerivAt.sub_const (A0 s31cSeamP0)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun u => by simp [map_sub])
        have hfd : fderiv ℝ g₂ r = s31cSeamAT Φ_tr (euc2ProdToEuc4 (r, v)) - A0 :=
          ((euc4FstCLM.hasFDerivAt.comp _ (h1.hasFDerivAt.comp r h2)).sub h3).fderiv
        rw [hfd]
        have hbd := (s31cSeam_block_diff_le (hLip _ hr_box _ hp_box)).1
        have hdist : ‖euc2ProdToEuc4 (r, v) - euc2ProdToEuc4 (s31cSeamP0, v_p)‖ ≤ ρ + ‖q - s31cSeamP0‖ := by
          have hsub : euc2ProdToEuc4 (r, v) - euc2ProdToEuc4 (s31cSeamP0, v_p) =
              euc2ProdToEuc4 (r - s31cSeamP0, v - v_p) := by
            change euc2ProdToEuc4CLM (r, v) - euc2ProdToEuc4CLM (s31cSeamP0, v_p) = _
            rw [← map_sub]; rfl
          rw [hsub]
          have := s31c_norm_euc2ProdToEuc4_le (r - s31cSeamP0) (v - v_p)
          rw [hρ_eq] at this; linarith [hseg_q r hr]
        exact hbd.trans (mul_le_mul_of_nonneg_left hdist hMT))
      (left_mem_segment ℝ s31cSeamP0 q) (right_mem_segment ℝ s31cSeamP0 q)
  have htri := norm_add_le
    (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - euc4FstCLM (Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v))) -
      s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v_p)) (q - s31cSeamP0))
    (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v))) - u_seam)
  have hsum : euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - euc4FstCLM (Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v))) -
      s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v_p)) (q - s31cSeamP0) +
      (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v))) - u_seam) =
      euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam -
      s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v_p)) (q - s31cSeamP0) := by abel
  rw [hsum] at htri
  nlinarith only [htri, hstep1, hstep2]

/-- Normal-fiber approximation `‖T₂(q, v) - v‖ ≤ M_T (‖q - p₀‖ + (max 0 (‖v‖ - 1))²)` on `s31cSeamBox`. -/
lemma s31c_seamTrans_T2_approx
    {u_seam : Euc 2} {W_tr : Set Euc4} {Φ_tr : Euc4 → Euc4} {δ₀ ε₀ M_T : ℝ}
    (hδ₀ : 0 < δ₀) (hε₀ : 0 < ε₀) (hMT : 0 ≤ M_T)
    (hW_open : IsOpen W_tr) (hBox_sub : s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) ⊆ W_tr)
    (hΦ_cd : ContDiffOn ℝ ∞ Φ_tr W_tr)
    (hΦ_disc : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) = euc2ProdToEuc4 (u_seam, v))
    (hBd : ∀ z ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀), ‖fderiv ℝ Φ_tr z‖ ≤ M_T)
    (hLip : ∀ z₁ ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀), ∀ z₂ ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀),
      ‖fderiv ℝ Φ_tr z₁ - fderiv ℝ Φ_tr z₂‖ ≤ M_T * ‖z₁ - z₂‖)
    (hD0 : ∀ v : Euc 2, ‖v‖ ≤ 1 → ∀ dv : Euc 2,
      fderiv ℝ Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (euc2ProdToEuc4 (0, dv)) = euc2ProdToEuc4 (0, dv))
    {q v : Euc 2} (hq : ‖q - s31cSeamP0‖ ≤ δ₀) (hv : ‖v‖ ≤ 1 + ε₀) :
    ‖euc4SndCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - v‖ ≤
      M_T * (‖q - s31cSeamP0‖ + (max 0 (‖v‖ - 1)) ^ 2) := by
  let v_p := s31cRadProj2 v
  let ρ := max 0 (‖v‖ - 1)
  have hvp_le : ‖v_p‖ ≤ 1 := s31cRadProj2_norm_le v
  have hρ_eq : ‖v - v_p‖ = ρ := s31cRadProj2_sub_norm v
  -- Step 1: `‖T₂(p₀, v) - v‖ ≤ M_T * ρ^2` along `[v_p, v]`:
  have hstep1 : ‖euc4SndCLM (Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v))) - v‖ ≤ M_T * ρ ^ 2 := by
    let g₁ : Euc 2 → Euc 2 := fun w => euc4SndCLM (Φ_tr (euc2ProdToEuc4 (s31cSeamP0, w))) - w
    have hg1_vp : g₁ v_p = 0 := by
      dsimp only [g₁]; rw [hΦ_disc v_p hvp_le, s31c_euc4Snd_euc2Prod, sub_self]
    have hEq : euc4SndCLM (Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v))) - v = g₁ v - g₁ v_p := by
      rw [hg1_vp, sub_zero]
    rw [hEq]
    have hseg_box : ∀ w ∈ segment ℝ v_p v, ‖w‖ ≤ 1 + ρ ∧ ‖w‖ ≤ 1 + ε₀ := fun w hw => by
      rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
      have hρ0 : 0 ≤ ρ := le_max_left _ _
      have hnv : ‖v‖ ≤ 1 + ρ := by dsimp only [ρ]; linarith [le_max_right (0 : ℝ) (‖v‖ - 1)]
      have h1 : ‖a • v_p + b • v‖ ≤ a * ‖v_p‖ + b * ‖v‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      exact ⟨by nlinarith only [h1, ha, hb, hab, hvp_le, hnv, hρ0], by nlinarith only [h1, ha, hb, hab, hvp_le, hv, hε₀]⟩
    have hm := (convex_segment v_p v).norm_image_sub_le_of_norm_fderiv_le (f := g₁) (C := M_T * ρ)
      (fun w hw => by
        have hmem : euc2ProdToEuc4 (s31cSeamP0, w) ∈ W_tr := hBox_sub ⟨by simp [s31c_euc4Fst_euc2Prod, hδ₀.le],
          by simp [s31c_euc4Snd_euc2Prod, (hseg_box w hw).2]⟩
        have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ (fun u : Euc 2 => euc2ProdToEuc4 (s31cSeamP0, u)) w :=
          (s31cSeamIn2.differentiableAt.const_add (euc2ProdToEuc4 (s31cSeamP0, 0))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun u => by
              change euc2ProdToEuc4CLM (s31cSeamP0, u) = euc2ProdToEuc4CLM (s31cSeamP0, 0) + euc2ProdToEuc4CLM (0, u)
              rw [← map_add]; simp)
        exact (euc4SndCLM.differentiableAt.comp _ (h1.comp w h2)).sub differentiableAt_id)
      (fun w hw => by
        have hmem : euc2ProdToEuc4 (s31cSeamP0, w) ∈ W_tr := hBox_sub ⟨by simp [s31c_euc4Fst_euc2Prod, hδ₀.le],
          by simp [s31c_euc4Snd_euc2Prod, (hseg_box w hw).2]⟩
        have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by simp)
        have h2 : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (s31cSeamP0, u)) s31cSeamIn2 w := by
          have := (s31cSeamIn2.hasFDerivAt (x := w)).const_add (euc2ProdToEuc4 (s31cSeamP0, 0))
          exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
            change euc2ProdToEuc4CLM (s31cSeamP0, u) = euc2ProdToEuc4CLM (s31cSeamP0, 0) + euc2ProdToEuc4CLM (0, u)
            rw [← map_add]; simp)
        have hfd : fderiv ℝ g₁ w = s31cSeamDT2 Φ_tr (euc2ProdToEuc4 (s31cSeamP0, w)) - ContinuousLinearMap.id ℝ (Euc 2) :=
          ((euc4SndCLM.hasFDerivAt.comp _ (h1.hasFDerivAt.comp w h2)).sub (hasFDerivAt_id w)).fderiv
        rw [hfd]
        have hbd := s31c_seamTrans_DT2_sub_id_le hδ₀ hε₀ hMT hLip hD0 (q := s31cSeamP0) (v := w)
          (by simp [hδ₀.le]) (hseg_box w hw).2
        simp only [sub_self, norm_zero, zero_add] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_left (max_le (le_max_left 0 _) (by linarith [(hseg_box w hw).1])) hMT))
      (left_mem_segment ℝ v_p v) (right_mem_segment ℝ v_p v)
    rw [hρ_eq] at hm; nlinarith only [hm]
  -- Step 2: `‖T₂(q, v) - T₂(p₀, v)‖ ≤ M_T * ‖q - p₀‖` along `[p₀, q]`:
  have hstep2 : ‖euc4SndCLM (Φ_tr (euc2ProdToEuc4 (q, v))) -
      euc4SndCLM (Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)))‖ ≤ M_T * ‖q - s31cSeamP0‖ := by
    let g₂ : Euc 2 → Euc 2 := fun r => euc4SndCLM (Φ_tr (euc2ProdToEuc4 (r, v)))
    have hseg_q : ∀ r ∈ segment ℝ s31cSeamP0 q, ‖r - s31cSeamP0‖ ≤ δ₀ := fun r hr => by
      rcases hr with ⟨a, b, ha, hb, hab, rfl⟩
      have heq : a • s31cSeamP0 + b • q - s31cSeamP0 = b • (q - s31cSeamP0) := by
        have ha' : a = 1 - b := by linarith
        rw [ha', sub_smul, one_smul, smul_sub]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg hb]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hq
    exact (convex_segment s31cSeamP0 q).norm_image_sub_le_of_norm_fderiv_le (f := g₂) (C := M_T)
      (fun r hr => by
        have hr_box : euc2ProdToEuc4 (r, v) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) :=
          ⟨by simpa [s31c_euc4Fst_euc2Prod] using hseg_q r hr, by simpa [s31c_euc4Snd_euc2Prod] using hv⟩
        have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds (hBox_sub hr_box))).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ (fun u : Euc 2 => euc2ProdToEuc4 (u, v)) r :=
          (s31cSeamIn1.differentiableAt.add (differentiableAt_const (euc2ProdToEuc4 (0, v)))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun u => by
              change euc2ProdToEuc4CLM (u, v) = euc2ProdToEuc4CLM (u, 0) + euc2ProdToEuc4CLM (0, v)
              rw [← map_add]; simp)
        exact euc4SndCLM.differentiableAt.comp _ (h1.comp r h2))
      (fun r hr => by
        have hr_box : euc2ProdToEuc4 (r, v) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) :=
          ⟨by simpa [s31c_euc4Fst_euc2Prod] using hseg_q r hr, by simpa [s31c_euc4Snd_euc2Prod] using hv⟩
        have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds (hBox_sub hr_box))).differentiableAt (by simp)
        have h2 : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (u, v)) s31cSeamIn1 r := by
          have := (s31cSeamIn1.hasFDerivAt (x := r)).add_const (euc2ProdToEuc4 (0, v))
          exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
            change euc2ProdToEuc4CLM (u, v) = euc2ProdToEuc4CLM (u, 0) + euc2ProdToEuc4CLM (0, v)
            rw [← map_add]; simp)
        have hfd : fderiv ℝ g₂ r = s31cSeamBT2 Φ_tr (euc2ProdToEuc4 (r, v)) :=
          (euc4SndCLM.hasFDerivAt.comp _ (h1.hasFDerivAt.comp r h2)).fderiv
        rw [hfd]
        exact (s31cSeam_block_norm_le (hBd _ hr_box)).2.2.1)
      (left_mem_segment ℝ s31cSeamP0 q) (right_mem_segment ℝ s31cSeamP0 q)
  have htri := norm_add_le
    (euc4SndCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - euc4SndCLM (Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v))))
    (euc4SndCLM (Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v))) - v)
  rw [sub_add_sub_cancel] at htri
  nlinarith only [htri, hstep1, hstep2]

/-- Outward half-space estimate for `T₁(q, v)` on `s31cSeamBox`. -/
lemma s31c_seamTrans_T1_outward
    {u_seam : Euc 2} {z_seam : BoundaryS1} {W_tr : Set Euc4} {Φ_tr : Euc4 → Euc4}
    {δ₀ ε₀ c_out M_T : ℝ} (hδ₀ : 0 < δ₀) (hε₀ : 0 < ε₀) (hMT : 0 ≤ M_T)
    (hW_open : IsOpen W_tr) (hBox_sub : s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) ⊆ W_tr)
    (hΦ_cd : ContDiffOn ℝ ∞ Φ_tr W_tr)
    (hΦ_disc : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) = euc2ProdToEuc4 (u_seam, v))
    (hBd : ∀ z ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀), ‖fderiv ℝ Φ_tr z‖ ≤ M_T)
    (hLip : ∀ z₁ ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀), ∀ z₂ ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀),
      ‖fderiv ℝ Φ_tr z₁ - fderiv ℝ Φ_tr z₂‖ ≤ M_T * ‖z₁ - z₂‖)
    (hD0 : ∀ v : Euc 2, ‖v‖ ≤ 1 → ∀ dv : Euc 2,
      fderiv ℝ Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (euc2ProdToEuc4 (0, dv)) = euc2ProdToEuc4 (0, dv))
    (hOrth : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      inner ℝ (s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![0, 1])) z_seam.1 = 0)
    (hOut : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      c_out ≤ inner ℝ (s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![1, 0])) z_seam.1)
    {q v : Euc 2} (hq : ‖q - s31cSeamP0‖ ≤ δ₀) (hv : ‖v‖ ≤ 1 + ε₀)
    (hα_nn : 0 ≤ q 0 - s31cMerTubeSeamAlpha) :
    let ρ := max 0 (‖v‖ - 1)
    c_out * (q 0 - s31cMerTubeSeamAlpha) -
        M_T * (ρ ^ 2 + ρ * ‖q - s31cSeamP0‖ + ‖q - s31cSeamP0‖ ^ 2) ≤
      inner ℝ (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam) z_seam.1 ∧
    ‖euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam‖ ≤
      M_T * (‖q - s31cSeamP0‖ + ρ ^ 2 + ρ * ‖q - s31cSeamP0‖ + ‖q - s31cSeamP0‖ ^ 2) := by
  intro ρ
  let v_p := s31cRadProj2 v
  have hvp_le : ‖v_p‖ ≤ 1 := s31cRadProj2_norm_le v
  let A0 := s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v_p))
  have happ := s31c_seamTrans_T1_approx hδ₀ hε₀ hMT hW_open hBox_sub hΦ_cd hΦ_disc hLip hD0 hq hv
  have hq_decomp : q - s31cSeamP0 =
      (q 0 - s31cMerTubeSeamAlpha) • (WithLp.toLp 2 ![(1 : ℝ), 0]) + (q 1) • (WithLp.toLp 2 ![(0 : ℝ), 1]) := by
    ext i; fin_cases i <;> simp [s31cSeamP0]
  have hlin_in : inner ℝ (A0 (q - s31cSeamP0)) z_seam.1 =
      (q 0 - s31cMerTubeSeamAlpha) * inner ℝ (A0 (WithLp.toLp 2 ![1, 0])) z_seam.1 := by
    rw [hq_decomp, map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
      hOrth v_p hvp_le, mul_zero, add_zero]; simp
  have hz1 : ‖z_seam.1‖ = 1 := norm_eq_one_of_boundaryS1 z_seam
  have hrem_in : |inner ℝ (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam - A0 (q - s31cSeamP0)) z_seam.1| ≤
      M_T * (ρ ^ 2 + ρ * ‖q - s31cSeamP0‖ + ‖q - s31cSeamP0‖ ^ 2) := by
    calc |inner ℝ _ z_seam.1| ≤ ‖euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam - A0 (q - s31cSeamP0)‖ * ‖z_seam.1‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam - A0 (q - s31cSeamP0)‖ := by rw [hz1, mul_one]
      _ ≤ M_T * (ρ ^ 2 + ρ * ‖q - s31cSeamP0‖ + ‖q - s31cSeamP0‖ ^ 2) := happ
  constructor
  · have hsub_in : inner ℝ (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam) z_seam.1 =
        inner ℝ (A0 (q - s31cSeamP0)) z_seam.1 +
        inner ℝ (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam - A0 (q - s31cSeamP0)) z_seam.1 := by
      rw [← inner_add_left, add_sub_cancel]
    rw [hsub_in, hlin_in]
    have h1 := mul_le_mul_of_nonneg_left (hOut v_p hvp_le) hα_nn
    linarith [(abs_le.mp hrem_in).1]
  · have hp_box : euc2ProdToEuc4 (s31cSeamP0, v_p) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) :=
      ⟨by simp [s31c_euc4Fst_euc2Prod, hδ₀.le], by simp [s31c_euc4Snd_euc2Prod]; linarith [hvp_le, hε₀]⟩
    have hA0_le : ‖A0 (q - s31cSeamP0)‖ ≤ M_T * ‖q - s31cSeamP0‖ :=
      (ContinuousLinearMap.le_opNorm A0 _).trans
        (mul_le_mul_of_nonneg_right (s31cSeam_block_norm_le (hBd _ hp_box)).1 (norm_nonneg _))
    have htri := norm_add_le (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam - A0 (q - s31cSeamP0))
      (A0 (q - s31cSeamP0))
    rw [sub_add_cancel] at htri
    nlinarith only [htri, happ, hA0_le]

/-- Sign constancy of `det (A_T(q, 0) ∘ L_sgn ∘ tgReflY2D flipW)` across `closedBall s31cSeamP0 δ₀`. -/
lemma s31c_seamTrans_det_const_sign
    {W_tr : Set Euc4} {Φ_tr : Euc4 → Euc4} {δ₀ ε₀ c_A : ℝ}
    (_hδ₀ : 0 < δ₀) (hε₀ : 0 < ε₀) (hcA : 0 < c_A)
    (hW_open : IsOpen W_tr) (hBox_sub : s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) ⊆ W_tr)
    (hΦ_cd : ContDiffOn ℝ ∞ Φ_tr W_tr)
    (hAT_low : ∀ z ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀), ∀ h : Euc 2, c_A * ‖h‖ ≤ ‖s31cSeamAT Φ_tr z h‖)
    (sgn flipW : Bool)
    (hdet0 : 0 < LinearMap.det ((s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, 0))).comp
      ((s31cSeamL sgn).comp (tgReflY2D flipW))).toLinearMap)
    {q : Euc 2} (hq : ‖q - s31cSeamP0‖ ≤ δ₀) :
    0 < LinearMap.det ((s31cSeamAT Φ_tr (euc2ProdToEuc4 (q, 0))).comp
      ((s31cSeamL sgn).comp (tgReflY2D flipW))).toLinearMap := by
  let L0 := (s31cSeamL sgn).comp (tgReflY2D flipW)
  let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (s31cSeamP0 + t • (q - s31cSeamP0), 0)
  let e0 : Euc 2 := WithLp.toLp 2 ![1, 0]
  let e1 : Euc 2 := WithLp.toLp 2 ![0, 1]
  let d_fn : ℝ → ℝ := fun t =>
    LinearMap.det ((s31cSeamAT Φ_tr (γ t)).comp L0).toLinearMap
  have hγ_box : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := fun t ht => by
    refine ⟨?_, by simp [γ, s31c_euc4Snd_euc2Prod]; linarith⟩
    simp only [γ, s31c_euc4Fst_euc2Prod, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hq
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ Φ_tr) W_tr := hΦ_cd.fderiv_of_isOpen hW_open (by simp)
  have hd_cont : ContinuousOn d_fn (Set.Icc 0 1) := by
    have hγ_cont : Continuous γ :=
      euc2ProdToEuc4CLM.continuous.comp ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const)
    have hfd_on : ContinuousOn (fun t => fderiv ℝ Φ_tr (γ t)) (Set.Icc 0 1) :=
      hfd_cd.continuousOn.comp hγ_cont.continuousOn (fun t ht => hBox_sub (hγ_box t ht))
    have hcol : ∀ u : Euc 2, ContinuousOn (fun t => ((s31cSeamAT Φ_tr (γ t)).comp L0) u) (Set.Icc 0 1) := fun u =>
      euc4FstCLM.continuous.comp_continuousOn (hfd_on.clm_apply continuousOn_const)
    have hdet_eq : ∀ t : ℝ, d_fn t =
        (((s31cSeamAT Φ_tr (γ t)).comp L0) e0) 0 * (((s31cSeamAT Φ_tr (γ t)).comp L0) e1) 1 -
        (((s31cSeamAT Φ_tr (γ t)).comp L0) e1) 0 * (((s31cSeamAT Φ_tr (γ t)).comp L0) e0) 1 := fun t => by
      let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      have hb0 : b2 0 = e0 := by ext i; fin_cases i <;> simp [b2, e0, EuclideanSpace.basisFun_apply]
      have hb1 : b2 1 = e1 := by ext i; fin_cases i <;> simp [b2, e1, EuclideanSpace.basisFun_apply]
      dsimp only [d_fn]; rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
      simp only [LinearMap.toMatrix_apply, b2]
      change (((s31cSeamAT Φ_tr (γ t)).comp L0) (b2 0)) 0 * (((s31cSeamAT Φ_tr (γ t)).comp L0) (b2 1)) 1 -
        (((s31cSeamAT Φ_tr (γ t)).comp L0) (b2 1)) 0 * (((s31cSeamAT Φ_tr (γ t)).comp L0) (b2 0)) 1 = _
      rw [hb0, hb1]
    have hcont' : ContinuousOn (fun t =>
        (((s31cSeamAT Φ_tr (γ t)).comp L0) e0) 0 * (((s31cSeamAT Φ_tr (γ t)).comp L0) e1) 1 -
        (((s31cSeamAT Φ_tr (γ t)).comp L0) e1) 0 * (((s31cSeamAT Φ_tr (γ t)).comp L0) e0) 1) (Set.Icc 0 1) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn (hcol e0)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn (hcol e1))).sub
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn (hcol e1)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn (hcol e0)))
    exact hcont'.congr fun t _ => hdet_eq t
  have hd_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, d_fn t ≠ 0 := fun t ht => by
    have hAT_inj : Function.Injective (s31cSeamAT Φ_tr (γ t)) := by
      rw [injective_iff_map_eq_zero]; intro h hh
      have hlo := hAT_low (γ t) (hγ_box t ht) h
      rw [hh, norm_zero] at hlo
      exact norm_eq_zero.mp (le_antisymm (by nlinarith only [hlo, hcA]) (norm_nonneg h))
    have hR_bij : Function.Bijective (tgReflY2D flipW) :=
      Function.bijective_iff_has_inverse.mpr ⟨tgReflY2D flipW, tgReflY2D_invol flipW, tgReflY2D_invol flipW⟩
    have hcomp_inj : Function.Injective ((s31cSeamAT Φ_tr (γ t)).comp L0).toLinearMap :=
      hAT_inj.comp ((s31cSeamL_bijective sgn).1.comp hR_bij.1)
    have hcomp_bij : Function.Bijective ((s31cSeamAT Φ_tr (γ t)).comp L0).toLinearMap :=
      ⟨hcomp_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hcomp_inj⟩
    let e := LinearEquiv.ofBijective _ hcomp_bij
    intro h0
    have hid : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext x; simp
    have h1 := LinearMap.det_comp e.toLinearMap e.symm.toLinearMap
    rw [hid, LinearMap.det_id] at h1
    change LinearMap.det e.toLinearMap = 0 at h0
    rw [h0, zero_mul] at h1; norm_num at h1
  have hd0 : 0 < d_fn 0 := by simpa [d_fn, γ, L0] using hdet0
  have hd1_eq : d_fn 1 = LinearMap.det ((s31cSeamAT Φ_tr (euc2ProdToEuc4 (q, 0))).comp L0).toLinearMap := by
    simp [d_fn, γ]
  rw [← hd1_eq]
  by_contra hle; push Not at hle
  have hlt : d_fn 1 < 0 := lt_of_le_of_ne hle (hd_ne 1 ⟨zero_le_one, le_rfl⟩)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (d_fn 1) (d_fn 0) := ⟨hlt.le, hd0.le⟩
  obtain ⟨t, ht, hdt⟩ := intermediate_value_Icc' zero_le_one hd_cont h0_mem
  exact hd_ne t ht hdt

/-- Pick `flipW : Bool` so that `det (A_T(p₀, 0) ∘ L_sgn ∘ tgReflY2D flipW) > 0`. -/
lemma s31c_exists_seam_flipW
    {M : Euc 2 →L[ℝ] Euc 2} (hM_bij : Function.Bijective M) :
    ∃ flipW : Bool, 0 < LinearMap.det (M.comp (tgReflY2D flipW)).toLinearMap := by
  have hdet_ne : LinearMap.det M.toLinearMap ≠ 0 := by
    let e := LinearEquiv.ofBijective M.toLinearMap hM_bij
    intro h0
    have hid : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext x; simp
    have h1 := LinearMap.det_comp e.toLinearMap e.symm.toLinearMap
    rw [hid, LinearMap.det_id] at h1
    change LinearMap.det e.toLinearMap = 0 at h0
    rw [h0, zero_mul] at h1; norm_num at h1
  by_cases hpos : 0 < LinearMap.det M.toLinearMap
  · refine ⟨true, ?_⟩
    have hid : tgReflY2D true = ContinuousLinearMap.id ℝ (Euc 2) := by
      ext v i; fin_cases i <;> simp [tgReflY2D]
    rw [hid, ContinuousLinearMap.comp_id]; exact hpos
  · refine ⟨false, ?_⟩
    have hneg : LinearMap.det M.toLinearMap < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hdet_ne
    have hdet_f : LinearMap.det (tgReflY2D false).toLinearMap = -1 := by
      let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
      simp only [LinearMap.toMatrix_apply, b2]
      have h0 : tgReflY2D false (b2 0) = b2 0 := by
        ext i; fin_cases i <;> simp [tgReflY2D, b2, EuclideanSpace.basisFun_apply]
      have h1 : tgReflY2D false (b2 1) = -(b2 1) := by
        ext i; fin_cases i <;> simp [tgReflY2D, b2, EuclideanSpace.basisFun_apply]
      change (tgReflY2D false (b2 0)) 0 * (tgReflY2D false (b2 1)) 1 -
        (tgReflY2D false (b2 1)) 0 * (tgReflY2D false (b2 0)) 1 = -1
      rw [h0, h1]; simp [b2, EuclideanSpace.basisFun_apply]
    have hmul : LinearMap.det (M.comp (tgReflY2D false)).toLinearMap =
        LinearMap.det M.toLinearMap * LinearMap.det (tgReflY2D false).toLinearMap :=
      LinearMap.det_comp M.toLinearMap (tgReflY2D false).toLinearMap
    rw [hmul, hdet_f]; linarith

end SeamTransBounds

/-! ## Section 2: Stage-A Vertical Slide + `GL⁺(2)` Framing Rotation (`s31c_seam_stageA_adapter4D`) -/

section StageAAdapter

/-- **Stage-A Vertical Slide + `GL⁺(2)` Rotation Adapter (`s31c_seam_stageA_adapter4D`)**:
Connects `(a_exit + δ_out • tgReflY2D flipW w, R_out • û)` at `‖u‖ = 1` smoothly, regularly,
and injectively down to `(a_tgt + δ_t • M_tgt w, r_mid • û)` at `‖u‖ = 3/2`, staying strictly
inside any convex open `H_out` with strictly decreasing normal radius `r_mid ≤ ‖v‖ ≤ R_out`. -/
theorem s31c_seam_stageA_adapter4D
    {a_exit a_tgt : Euc 2} {δ_out δ_t r_mid R_out : ℝ}
    (hδout0 : 0 < δ_out) (hδt0 : 0 < δ_t) (hrmid1 : 1 < r_mid) (hr_lt : r_mid < R_out)
    {H_out : Set (Euc 2)} (hH_open : IsOpen H_out) (hH_conv : Convex ℝ H_out)
    (hH_exit : Metric.closedBall a_exit δ_out ⊆ H_out)
    {M_tgt : Euc 2 →L[ℝ] Euc 2}
    (hH_tgt : ∀ w : Euc 2, ‖w‖ ≤ 1 → a_tgt + δ_t • M_tgt w ∈ H_out)
    (flipW : Bool)
    (hdet : 0 < LinearMap.det (M_tgt.comp (tgReflY2D flipW)).toLinearMap) :
    ∃ (U_A : Set Euc4) (Φ_A : Euc4 → Euc4),
      IsOpen U_A ∧ cdx25B_annulus ⊆ U_A ∧
      ContDiffOn ℝ ∞ Φ_A U_A ∧
      (∀ z ∈ U_A, Function.Bijective (fderiv ℝ Φ_A z)) ∧
      Set.InjOn Φ_A cdx25B_annulus ∧
      (∀ q : attachingRegion,
        Φ_A (handleToEuc4 q.1) =
          euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        Φ_A (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 (a_tgt + δ_t • M_tgt q.1.2.1, r_mid • q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        (euc4ToEuc2Prod (Φ_A z)).1 ∈ H_out ∧
        r_mid ≤ ‖(euc4ToEuc2Prod (Φ_A z)).2‖ ∧
        ‖(euc4ToEuc2Prod (Φ_A z)).2‖ ≤ R_out ∧
        (1 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod (Φ_A z)).2‖ < R_out) ∧
        (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → r_mid < ‖(euc4ToEuc2Prod (Φ_A z)).2‖)) := by
  have ha_exit_H : a_exit ∈ H_out := hH_exit (Metric.mem_closedBall_self hδout0.le)
  have ha_tgt_H : a_tgt ∈ H_out := by simpa using hH_tgt 0 (by simp)
  have hseg_sub : segment ℝ a_exit a_tgt ⊆ H_out := hH_conv.segment_subset ha_exit_H ha_tgt_H
  have hseg_cpt : IsCompact (segment ℝ a_exit a_tgt) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const))
  obtain ⟨d_seg, hdseg0, hdseg_sub⟩ := hseg_cpt.exists_thickening_subset_open hH_open hseg_sub
  obtain ⟨A_path, C_A, hCA1, hA_cd, hA_0, hA_1, hA_bij, hA_bd⟩ :=
    childBAnn_exists_gl2_pos_path (M_tgt.comp (tgReflY2D flipW)) hdet
  let δ_tiny : ℝ := min δ_out (min δ_t (d_seg / (2 * C_A)))
  have hδtiny0 : 0 < δ_tiny := lt_min hδout0 (lt_min hδt0 (by positivity))
  have hδtiny_out : δ_tiny ≤ δ_out := min_le_left _ _
  have hδtiny_t : δ_tiny ≤ δ_t := (min_le_right _ _).trans (min_le_left _ _)
  have hδtiny_seg : δ_tiny * C_A ≤ d_seg / 2 := by
    have h1 : δ_tiny ≤ d_seg / (2 * C_A) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C_A)).mp h1
    linarith
  -- Smooth switches on 3 non-overlapping subintervals of `[1, 3/2]`:
  -- Phase 1 `[1 + 1/48, 7/6 - 1/48]`: shrink `δ_out → δ_tiny` at `a_exit` with `tgReflY2D flipW`
  -- Phase 2 `[7/6, 8/6]`: slide `a_exit → a_tgt` and rotate `tgReflY2D flipW → M_tgt` at width `δ_tiny`
  -- Phase 3 `[8/6 + 1/48, 3/2 - 1/48]`: expand `δ_tiny → δ_t` at `a_tgt` with `M_tgt`
  let χ₁ (s : ℝ) : ℝ := Real.smoothTransition (8 * (s - (1 + 1 / 48)))
  let χ₂ (s : ℝ) : ℝ := Real.smoothTransition (6 * (s - 7 / 6))
  let χ₃ (s : ℝ) : ℝ := Real.smoothTransition (8 * (s - (8 / 6 + 1 / 48)))
  have hχ₁_cd : ContDiff ℝ ∞ χ₁ := Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hχ₂_cd : ContDiff ℝ ∞ χ₂ := Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hχ₃_cd : ContDiff ℝ ∞ χ₃ := Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  let c_A (s : ℝ) : Euc 2 := (1 - χ₂ s) • a_exit + χ₂ s • a_tgt
  let M_A (s : ℝ) : Euc 2 →L[ℝ] Euc 2 := (A_path (χ₂ s)).comp (tgReflY2D flipW)
  let ρ_A (s : ℝ) : ℝ := (1 - χ₁ s) * δ_out + (χ₁ s - χ₃ s) * δ_tiny + χ₃ s * δ_t
  let r_A (s : ℝ) : ℝ := R_out - 2 * (R_out - r_mid) * (s - 1)
  have hρA_pos : ∀ s : ℝ, 0 < ρ_A s := fun s => by
    have h10 := Real.smoothTransition.nonneg (8 * (s - (1 + 1 / 48)))
    have h11 := Real.smoothTransition.le_one (8 * (s - (1 + 1 / 48)))
    have h30 := Real.smoothTransition.nonneg (8 * (s - (8 / 6 + 1 / 48)))
    have h31 := Real.smoothTransition.le_one (8 * (s - (8 / 6 + 1 / 48)))
    have h3_le_1 : χ₃ s ≤ χ₁ s := by
      by_cases hs : s ≤ 7 / 6
      · have h3z : χ₃ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [h3z]; exact h10
      · have h1o : χ₁ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        rw [h1o]; exact h31
    dsimp only [ρ_A, χ₁, χ₃] at h3_le_1 ⊢
    nlinarith only [h10, h11, h30, h31, h3_le_1, hδout0, hδtiny0, hδt0, hδtiny_out, hδtiny_t]
  have hMA_bij : ∀ s : ℝ, Function.Bijective (M_A s) := fun s =>
    (hA_bij (χ₂ s)).comp (Function.bijective_iff_has_inverse.mpr
      ⟨tgReflY2D flipW, tgReflY2D_invol flipW, tgReflY2D_invol flipW⟩)
  let H_A (s : ℝ) (w : Euc 2) : Euc 2 := c_A s + ρ_A s • M_A s w
  let G_A (p : Euc 3) : Euc 3 :=
    let w : Euc 2 := WithLp.toLp 2 ![p 1, p 2]
    WithLp.toLp 2 ![(H_A (p 0) w) 0, (H_A (p 0) w) 1, r_A (p 0)]
  let U_3 : Set (Euc 3) := {p : Euc 3 | 0 < r_A (p 0)}
  have hU3_open : IsOpen U_3 :=
    isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.sub continuous_const)))
  have hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := fun p hp => by
    change 0 < R_out - 2 * (R_out - r_mid) * (p 0 - 1); nlinarith only [hp.1, hp.2.1, hrmid1, hr_lt]
  have hGA_cd : ContDiff ℝ ∞ G_A := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hw_cd : ContDiff ℝ ∞ (fun p : Euc 3 => (WithLp.toLp 2 ![p 1, p 2] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by fin_cases i; exact hp1; exact hp2)
    have hcA_cd : ContDiff ℝ ∞ (fun p : Euc 3 => c_A (p 0)) :=
      ((contDiff_const.sub (hχ₂_cd.comp hp0)).smul contDiff_const).add ((hχ₂_cd.comp hp0).smul contDiff_const)
    have hρA_cd : ContDiff ℝ ∞ (fun p : Euc 3 => ρ_A (p 0)) :=
      (((contDiff_const.sub (hχ₁_cd.comp hp0)).mul contDiff_const).add
        (((hχ₁_cd.comp hp0).sub (hχ₃_cd.comp hp0)).mul contDiff_const)).add ((hχ₃_cd.comp hp0).mul contDiff_const)
    have hMA_cd : ContDiff ℝ ∞ (fun p : Euc 3 => M_A (p 0)) :=
      ((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2) (Euc 2)).flip (tgReflY2D flipW)).contDiff.comp
        (hA_cd.comp (hχ₂_cd.comp hp0))
    have hHA_cd : ContDiff ℝ ∞ (fun p : Euc 3 => H_A (p 0) (WithLp.toLp 2 ![p 1, p 2])) :=
      hcA_cd.add (hρA_cd.smul (hMA_cd.clm_apply hw_cd))
    have hrA_cd : ContDiff ℝ ∞ (fun p : Euc 3 => r_A (p 0)) :=
      contDiff_const.sub (contDiff_const.mul (hp0.sub contDiff_const))
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hHA_cd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hHA_cd
    · exact hrA_cd
  have hGA_bij : ∀ p ∈ U_3, Function.Bijective (fderiv ℝ G_A p) := fun p _ => by
    have hr_d : HasDerivAt r_A (-(2 * (R_out - r_mid))) (p 0) := by
      have h1 := (hasDerivAt_const (p 0) R_out).sub (((hasDerivAt_id (p 0)).sub_const 1).const_mul (2 * (R_out - r_mid)))
      exact h1.congr_deriv (by ring)
    have hH_d : HasFDerivAt (H_A (p 0)) (ρ_A (p 0) • M_A (p 0)) (WithLp.toLp 2 ![p 1, p 2]) :=
      ((M_A (p 0)).hasFDerivAt.const_smul (ρ_A (p 0))).const_add (c_A (p 0))
    have hH_bij : Function.Bijective (fderiv ℝ (H_A (p 0)) (WithLp.toLp 2 ![p 1, p 2])) := by
      rw [hH_d.fderiv]
      have hinj : Function.Injective (ρ_A (p 0) • M_A (p 0)) := by
        intro w₁ w₂ hEq
        exact (hMA_bij (p 0)).1 (smul_right_injective (Euc 2) (hρA_pos (p 0)).ne' hEq)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    exact childBAnn_verticalDrop3D_bij (hGA_cd.differentiable (by simp) p) hr_d (by linarith)
      hH_d.differentiableAt hH_bij
  have hGA_inj : Set.InjOn G_A {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro p₁ _ p₂ _ hEq
    have h2 : r_A (p₁ 0) = r_A (p₂ 0) := by
      simpa [G_A] using congrArg (fun v : Euc 3 => v 2) hEq
    have hs_eq : p₁ 0 = p₂ 0 := by dsimp only [r_A] at h2; nlinarith only [h2, hr_lt]
    have hH_eq : H_A (p₁ 0) (WithLp.toLp 2 ![p₁ 1, p₁ 2]) = H_A (p₁ 0) (WithLp.toLp 2 ![p₂ 1, p₂ 2]) := by
      ext i; fin_cases i
      · simpa [G_A, hs_eq] using congrArg (fun v : Euc 3 => v 0) hEq
      · simpa [G_A, hs_eq] using congrArg (fun v : Euc 3 => v 1) hEq
    have hw_eq : (WithLp.toLp 2 ![p₁ 1, p₁ 2] : Euc 2) = WithLp.toLp 2 ![p₂ 1, p₂ 2] :=
      (hMA_bij (p₁ 0)).1 (smul_right_injective (Euc 2) (hρA_pos (p₁ 0)).ne' (add_left_cancel hH_eq))
    ext i; fin_cases i
    · exact hs_eq
    · simpa using congrArg (fun w : Euc 2 => w 0) hw_eq
    · simpa using congrArg (fun w : Euc 2 => w 1) hw_eq
  obtain ⟨hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj⟩ :=
    childBAnn_baseLift4D_regular (a := 1) (b := 3 / 2) zero_lt_one (by norm_num)
      hU3_open hU3_sub hGA_cd.contDiffOn hGA_bij hGA_inj (fun _ hp => hp)
  let toP3 : Euc4 → Euc 3 := fun z =>
    WithLp.toLp 2 ![‖(euc4ToEuc2Prod z).1‖, (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1]
  let Φ_A : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let g := G_A (toP3 z)
    euc2ProdToEuc4 (WithLp.toLp 2 ![g 0, g 1], ((g 2) / ‖u‖) • u)
  let U_A : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ toP3 ⁻¹' U_3
  have hM_end : M_A (3 / 2) = M_tgt := by
    have h2 : χ₂ (3 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    ext w i; dsimp only [M_A]; rw [h2, hA_1 1 le_rfl]
    simp [tgReflY2D_invol]
  refine ⟨U_A, Φ_A, hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj, ?_, ?_, ?_⟩
  · -- Exact inner boundary `‖u‖ = 1`:
    intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have h1z : χ₁ 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h2z : χ₂ 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h3z : χ₃ 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hP : toP3 (handleToEuc4 q.1) = WithLp.toLp 2 ![1, q.1.2.1 0, q.1.2.1 1] := by
      ext i; fin_cases i <;> simp [toP3, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hu1]
    have hw_eq : (WithLp.toLp 2 ![q.1.2.1 0, q.1.2.1 1] : Euc 2) = q.1.2.1 := by
      ext i; fin_cases i <;> rfl
    change euc2ProdToEuc4 (WithLp.toLp 2 ![(G_A (toP3 (handleToEuc4 q.1))) 0, (G_A (toP3 (handleToEuc4 q.1))) 1],
      ((G_A (toP3 (handleToEuc4 q.1))) 2 / ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).1‖) • (euc4ToEuc2Prod (handleToEuc4 q.1)).1) = _
    rw [hP]
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hu1, div_one]
    congr 1; apply Prod.ext
    · ext i; fin_cases i <;> simp [G_A, H_A, hw_eq, c_A, ρ_A, M_A, h1z, h2z, h3z, hA_0 0 le_rfl]
    · simp [G_A, r_A]
  · -- Exact outer boundary `‖u‖ = 3/2`:
    intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hu32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1, mul_one]
    have h1o : χ₁ (3 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have h2o : χ₂ (3 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have h3o : χ₃ (3 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hP : toP3 (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        WithLp.toLp 2 ![3 / 2, q.1.2.1 0, q.1.2.1 1] := by
      ext i; fin_cases i <;> simp [toP3, euc4ToEuc2Prod_euc2ProdToEuc4, hu32]
    have hw_eq : (WithLp.toLp 2 ![q.1.2.1 0, q.1.2.1 1] : Euc 2) = q.1.2.1 := by
      ext i; fin_cases i <;> rfl
    change euc2ProdToEuc4 (WithLp.toLp 2 ![(G_A (toP3 _)) 0, (G_A (toP3 _)) 1],
      ((G_A (toP3 _)) 2 / ‖(euc4ToEuc2Prod _).1‖) • (euc4ToEuc2Prod _).1) = _
    rw [hP]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hu32]
    congr 1; apply Prod.ext
    · ext i; fin_cases i <;> simp [G_A, H_A, hw_eq, c_A, ρ_A, h1o, h2o, h3o, hM_end]
    · simp only [G_A, r_A, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_smul]
      congr 1; ring
  · -- Global range containment & monotonic normal radius:
    intro z hz
    set s := ‖(euc4ToEuc2Prod z).1‖
    set w := (euc4ToEuc2Prod z).2
    have hfst : (euc4ToEuc2Prod (Φ_A z)).1 = H_A s w := by
      ext i; fin_cases i <;> simp [Φ_A, G_A, toP3, s, w, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hr_pos : 0 < r_A s := by dsimp only [r_A]; nlinarith only [hz.1, hz.2.1, hrmid1, hr_lt]
    have hsnd_norm : ‖(euc4ToEuc2Prod (Φ_A z)).2‖ = r_A s := by
      dsimp only [Φ_A, G_A, toP3]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hspos : 0 < s := by linarith [hz.1]
      change ‖(r_A s / s) • (euc4ToEuc2Prod z).1‖ = r_A s
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hspos.le), div_mul_cancel₀ _ hspos.ne']
    rw [hfst, hsnd_norm]
    refine ⟨?_, by dsimp only [r_A]; nlinarith only [hz.2.1, hr_lt],
      by dsimp only [r_A]; nlinarith only [hz.1, hr_lt],
      fun hgt => by dsimp only [r_A]; nlinarith only [hgt, hr_lt],
      fun hlt => by dsimp only [r_A]; nlinarith only [hlt, hr_lt]⟩
    -- Prove `H_A s w ∈ H_out` across the 3 phases:
    by_cases h1 : s ≤ 7 / 6
    · have h2z : χ₂ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have h3z : χ₃ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have hρ_le : ρ_A s ≤ δ_out := by
        have h10 := Real.smoothTransition.nonneg (8 * (s - (1 + 1 / 48)))
        have h11 := Real.smoothTransition.le_one (8 * (s - (1 + 1 / 48)))
        dsimp only [ρ_A]; rw [h3z]; dsimp only [χ₁]; nlinarith only [h10, h11, hδtiny_out]
      have hM : M_A s = tgReflY2D flipW := by
        ext v i; dsimp only [M_A]; rw [h2z, hA_0 0 le_rfl]; simp
      have hc : c_A s = a_exit := by dsimp only [c_A]; rw [h2z]; simp
      apply hH_exit
      rw [Metric.mem_closedBall, dist_eq_norm]
      dsimp only [H_A]; rw [hc, hM, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hρA_pos s).le, tgReflY2D_norm]
      exact (mul_le_of_le_one_right (hρA_pos s).le hz.2.2).trans hρ_le
    · push Not at h1
      by_cases h2 : s ≤ 8 / 6
      · have h1o : χ₁ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have h3z : χ₃ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        have hρ_eq : ρ_A s = δ_tiny := by dsimp only [ρ_A]; rw [h1o, h3z]; ring
        have hc_mem : c_A s ∈ segment ℝ a_exit a_tgt :=
          ⟨1 - χ₂ s, χ₂ s, sub_nonneg.mpr (Real.smoothTransition.le_one _),
           Real.smoothTransition.nonneg _, sub_add_cancel _ _, rfl⟩
        apply hdseg_sub
        rw [Metric.mem_thickening_iff]
        refine ⟨c_A s, hc_mem, ?_⟩
        rw [dist_eq_norm]
        dsimp only [H_A]; rw [hρ_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδtiny0.le]
        have hMw : ‖M_A s w‖ ≤ C_A := by
          calc ‖A_path (χ₂ s) (tgReflY2D flipW w)‖ ≤ ‖A_path (χ₂ s)‖ * ‖tgReflY2D flipW w‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ C_A * 1 := by rw [tgReflY2D_norm]; exact mul_le_mul (hA_bd _) hz.2.2 (norm_nonneg w) (by linarith)
            _ = C_A := mul_one _
        calc δ_tiny * ‖M_A s w‖ ≤ δ_tiny * C_A := mul_le_mul_of_nonneg_left hMw hδtiny0.le
          _ ≤ d_seg / 2 := hδtiny_seg
          _ < d_seg := half_lt_self hdseg0
      · push Not at h2
        have h1o : χ₁ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have h2o : χ₂ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have hc : c_A s = a_tgt := by dsimp only [c_A]; rw [h2o]; simp
        have hM : M_A s = M_tgt := by
          ext v i; dsimp only [M_A]; rw [h2o, hA_1 1 le_rfl]; simp [tgReflY2D_invol]
        have hρ_le : ρ_A s ≤ δ_t := by
          have h30 := Real.smoothTransition.nonneg (8 * (s - (8 / 6 + 1 / 48)))
          have h31 := Real.smoothTransition.le_one (8 * (s - (8 / 6 + 1 / 48)))
          dsimp only [ρ_A]; rw [h1o]; dsimp only [χ₃]; nlinarith only [h30, h31, hδtiny_t]
        let t_sc : ℝ := ρ_A s / δ_t
        have ht_nn : 0 ≤ t_sc := div_nonneg (hρA_pos s).le hδt0.le
        have ht_le : t_sc ≤ 1 := (div_le_one hδt0).mpr hρ_le
        have hpt : H_A s w = a_tgt + δ_t • M_tgt (t_sc • w) := by
          dsimp only [H_A]; rw [hc, hM, map_smul, smul_smul]
          congr 2; dsimp only [t_sc]; field_simp [hδt0.ne']
        rw [hpt]
        apply hH_tgt
        rw [norm_smul, Real.norm_of_nonneg ht_nn]
        exact (mul_le_of_le_one_left (norm_nonneg w) ht_le).trans hz.2.2

end StageAAdapter

#print axioms s31c_seamTrans_uniform_bounds
#print axioms s31c_seamTrans_T1_outward
#print axioms s31c_seamTrans_det_const_sign
#print axioms s31c_seam_stageA_adapter4D

end Poincare4DModern.Core
