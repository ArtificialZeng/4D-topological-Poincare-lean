import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Factory Dual (Module 1a) — Exterior `torusThickMap` Helpers, Orthogonal Frame & Seam Taylor Lemmas
(`OAI_SwarmSep_FactoryDual_SeamHelpers4D`)

Compact, zero-warning calculus and `Euc2`/`Euc4` coordinate helpers used by the exterior
normal-shell parallel-stage construction:
- `fd_torusThickMap_mem_openDom_ext`, `fd_torusThickInv_leftInverse_ext`, `fd_contDiff_torusThickMap`
- `fdPerp2D`, `fd_euc2_decomp_unit`, `fd_hasDerivAt_rotAngle2D_zero`
- `fd_norm_euc2ProdToEuc4_le`, `fd_norm_euc2ProdToEuc4_fst`, `fd_norm_euc2ProdToEuc4_snd`,
  `fd_norm_fst_le`, `fd_norm_snd_le`, `fd_hasFDerivAt_norm_euc2`
- `fdRadScale`, `fdRadScale4D`, `fd_hasFDerivAt_radScale`, `fd_fderiv_radScale_apply_rad`,
  `fd_fderiv_radScale_apply_perp`
- `fd_isCompact_seam`, `fd_fderiv_id_on_seam`, `fd_smoothTransition_deriv_nonneg`,
  `fd_exists_smoothTransition_deriv_bound`

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `instance`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff RealInnerProductSpace

section ExtTorusAndRadScale

lemma fd_torusThickMap_mem_openDom_ext {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 3 / 2) :
    torusThickMap θ φ v ∈ torusThickOpenDom := by
  have hv0 : |v 0| < 3 / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_lt hv
  have hv1 : |v 1| < 3 / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_lt hv
  have h0b := abs_lt.mp hv0
  have h1b := abs_lt.mp hv1
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hθ, mul_one, abs_of_pos hc0]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hφ, mul_one, abs_of_pos hc1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma fd_torusThickInv_leftInverse_ext {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 3 / 2) :
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hv0 : |v 0| < 3 / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_lt hv
  have hv1 : |v 1| < 3 / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_lt hv
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hθ, mul_one, abs_of_pos hc0]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hφ, mul_one, abs_of_pos hc1]
  refine ⟨?_, ?_, ?_⟩
  · unfold torusThickInvTheta
    rw [hn1]; unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
  · unfold torusThickInvPhi
    rw [hn2]; unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc1.ne', one_smul]
  · ext i
    unfold torusThickInvV
    rw [hn1, hn2]
    fin_cases i <;> simp

lemma fd_contDiff_torusThickMap :
    ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => torusThickMap p.1.1 p.1.2 p.2) := by
  unfold torusThickMap
  have hθ : ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => p.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hφ : ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => p.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hv0 : ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hv1 : ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  exact euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul hv0)).smul hθ).prodMk
     ((contDiff_const.add (contDiff_const.mul hv1)).smul hφ))

/-- Unit-orthogonal 2D rotation `(-u 1, u 0)`. -/
def fdPerp2D (u : Euc2) : Euc2 :=
  WithLp.toLp 2 ![-(u 1), u 0]

lemma fdPerp2D_inner_self (u : Euc2) : inner ℝ (fdPerp2D u) u = 0 := by
  rw [PiLp.inner_apply]; simp [fdPerp2D, Fin.sum_univ_two]; ring

lemma fdPerp2D_norm (u : Euc2) : ‖fdPerp2D u‖ = ‖u‖ := by
  have hsq : ‖fdPerp2D u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [euc2_norm_sq_expand, euc2_norm_sq_expand]; simp [fdPerp2D]; ring
  nlinarith [norm_nonneg (fdPerp2D u), norm_nonneg u]

lemma fd_euc2_decomp_unit {s : Euc2} (hs : ‖s‖ = 1) (w : Euc2) :
    w = inner ℝ w s • s + inner ℝ w (fdPerp2D s) • fdPerp2D s := by
  have hsq : s 0 ^ 2 + s 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hs]; norm_num
  have h1 : inner ℝ w s = w 0 * s 0 + w 1 * s 1 := by
    rw [PiLp.inner_apply]; simp [Fin.sum_univ_two]; ring
  have h2 : inner ℝ w (fdPerp2D s) = -(w 0 * s 1) + w 1 * s 0 := by
    rw [PiLp.inner_apply]; simp [fdPerp2D, Fin.sum_univ_two]; ring
  ext i; fin_cases i
  · change w 0 = (inner ℝ w s • s + inner ℝ w (fdPerp2D s) • fdPerp2D s) 0
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, h1, h2]
    have hp0 : fdPerp2D s 0 = -s 1 := rfl
    rw [hp0]; linear_combination -w 0 * hsq
  · change w 1 = (inner ℝ w s • s + inner ℝ w (fdPerp2D s) • fdPerp2D s) 1
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, h1, h2]
    have hp1 : fdPerp2D s 1 = s 0 := rfl
    rw [hp1]; linear_combination -w 1 * hsq

lemma fd_hasDerivAt_rotAngle2D_zero (s : Euc2) :
    HasDerivAt (fun t : ℝ => rotAngle2D t s) (fdPerp2D s) 0 := by
  have hfun : (fun t : ℝ => rotAngle2D t s) =
      fun t : ℝ => Real.cos t • s + Real.sin t • fdPerp2D s := by
    funext t; ext i; fin_cases i <;>
      simp [rotAngle2D, fdPerp2D, PiLp.add_apply, PiLp.smul_apply] <;> ring
  rw [hfun]
  have h : HasDerivAt (fun t : ℝ => Real.cos t • s + Real.sin t • fdPerp2D s)
      ((-Real.sin 0) • s + Real.cos 0 • fdPerp2D s) 0 :=
    ((Real.hasDerivAt_cos 0).smul_const s).add ((Real.hasDerivAt_sin 0).smul_const (fdPerp2D s))
  simpa only [Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, one_smul, zero_add] using h

lemma fd_norm_euc2ProdToEuc4_le (u v : Euc2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, v)), norm_nonneg u, norm_nonneg v]

lemma fd_norm_euc2ProdToEuc4_fst (u : Euc2) :
    ‖euc2ProdToEuc4 (u, 0)‖ = ‖u‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, 0)‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, 0)), norm_nonneg u]

lemma fd_norm_euc2ProdToEuc4_snd (v : Euc2) :
    ‖euc2ProdToEuc4 (0, v)‖ = ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (0, v)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v)), norm_nonneg v]

lemma fd_norm_fst_le (z : Euc4) : ‖(euc4ToEuc2Prod z).1‖ ≤ ‖z‖ := by
  have hsq : ‖(euc4ToEuc2Prod z).1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four, Fin.sum_univ_two, euc4ToEuc2Prod, mkEuc2,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
  nlinarith [norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg z]

lemma fd_norm_snd_le (z : Euc4) : ‖(euc4ToEuc2Prod z).2‖ ≤ ‖z‖ := by
  have hsq : ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four, Fin.sum_univ_two, euc4ToEuc2Prod, mkEuc2,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  nlinarith [norm_nonneg (euc4ToEuc2Prod z).2, norm_nonneg z]

lemma fd_hasFDerivAt_norm_euc2 {u : Euc2} (hu : u ≠ 0) :
    HasFDerivAt (fun x : Euc2 => ‖x‖) ((‖u‖⁻¹) • innerSL ℝ u) u := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hsq : HasFDerivAt (fun x : Euc2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
    have hi : HasFDerivAt (fun t : Euc2 => inner ℝ t t)
        (fderivInnerCLM ℝ (u, u) ∘L (ContinuousLinearMap.id ℝ Euc2).prod (ContinuousLinearMap.id ℝ Euc2)) u :=
      (hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)
    have hi' : HasFDerivAt (fun x : Euc2 => ‖x‖ ^ 2)
        (fderivInnerCLM ℝ (u, u) ∘L (ContinuousLinearMap.id ℝ Euc2).prod (ContinuousLinearMap.id ℝ Euc2)) u := by
      refine hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      exact (real_inner_self_eq_norm_sq x).symm
    convert hi' using 1
    ext v; simp [real_inner_comm]; ring
  have hsqrt := (Real.hasDerivAt_sqrt (pow_pos hn 2).ne').comp_hasFDerivAt u hsq
  have hsqrt' : HasFDerivAt (fun x : Euc2 => ‖x‖) _ u :=
    hsqrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (Real.sqrt_sq (norm_nonneg x)).symm)
  rw [Real.sqrt_sq hn.le] at hsqrt'
  convert hsqrt' using 1
  ext v; simp; field_simp

/-- Smooth radial collar rescaling `(1 + κ * (‖u‖ - 1)) • (‖u‖⁻¹ • u)` on `{u ≠ 0}`. -/
def fdRadScale (κ : ℝ) (u : Euc2) : Euc2 :=
  (1 + κ * (‖u‖ - 1)) • (‖u‖⁻¹ • u)

lemma fdRadScale_eq_self {κ : ℝ} {u : Euc2} (hu : ‖u‖ = 1) :
    fdRadScale κ u = u := by
  simp [fdRadScale, hu]

lemma fdRadScale_smul_unit {κ r : ℝ} (hr : 0 < r) {e : Euc2} (he : ‖e‖ = 1) :
    fdRadScale κ (r • e) = (1 + κ * (r - 1)) • e := by
  unfold fdRadScale
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, he, mul_one, smul_smul, smul_smul]
  congr 1; field_simp [hr.ne']

lemma fdRadScale_contDiffOn (κ : ℝ) :
    ContDiffOn ℝ ∞ (fdRadScale κ) {u : Euc2 | u ≠ 0} := by
  intro u hu
  have hnorm : ContDiffAt ℝ ∞ (fun x : Euc2 => ‖x‖) u := contDiffAt_norm ℝ hu
  exact ((contDiffAt_const.add (contDiffAt_const.mul (hnorm.sub contDiffAt_const))).smul
    ((hnorm.inv (norm_ne_zero_iff.mpr hu)).smul contDiffAt_id)).contDiffWithinAt

lemma fdRadScale_norm_sub_self {κ : ℝ} {u : Euc2} (hu : u ≠ 0) :
    ‖fdRadScale κ u - u‖ = |κ - 1| * |‖u‖ - 1| := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu_id : ‖u‖ • (‖u‖⁻¹ • u) = u := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have heq : fdRadScale κ u - u = ((κ - 1) * (‖u‖ - 1)) • (‖u‖⁻¹ • u) := by
    unfold fdRadScale
    conv_lhs => rhs; rw [← hu_id]
    rw [← sub_smul]; congr 1; ring
  rw [heq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_inv, abs_of_pos hn, inv_mul_cancel₀ hn.ne', mul_one, abs_mul]

lemma fd_hasFDerivAt_radScale {κ : ℝ} {u : Euc2} (hu : u ≠ 0) :
    HasFDerivAt (fdRadScale κ)
      (((1 + κ * (‖u‖ - 1)) / ‖u‖) • ContinuousLinearMap.id ℝ Euc2 +
        (((κ - 1) / ‖u‖ ^ 3) • (innerSL ℝ u).smulRight u)) u := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hrewrite : fdRadScale κ = fun x : Euc2 => (κ + (1 - κ) * ‖x‖⁻¹) • x := by
    funext x
    by_cases hx : x = 0
    · simp [fdRadScale, hx]
    · have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      unfold fdRadScale; rw [smul_smul]; congr 1; field_simp; ring
  rw [hrewrite]
  have hinv : HasFDerivAt (fun x : Euc2 => ‖x‖⁻¹) (-(‖u‖ ^ 3)⁻¹ • innerSL ℝ u) u := by
    have h1 := (hasDerivAt_inv hn.ne').comp_hasFDerivAt u (fd_hasFDerivAt_norm_euc2 hu)
    have hL : (-(‖u‖ ^ 2)⁻¹ • ‖u‖⁻¹ • innerSL ℝ u) = -(‖u‖ ^ 3)⁻¹ • innerSL ℝ u := by
      rw [smul_smul]; congr 1; field_simp [hn.ne']
    rw [hL] at h1
    exact h1
  have hsc : HasFDerivAt (fun x : Euc2 => κ + (1 - κ) * ‖x‖⁻¹)
      (((κ - 1) / ‖u‖ ^ 3) • innerSL ℝ u) u := by
    have h1 := (hinv.const_mul (1 - κ)).const_add κ
    have hL : ((1 - κ) • (-(‖u‖ ^ 3)⁻¹ • innerSL ℝ u)) = ((κ - 1) / ‖u‖ ^ 3) • innerSL ℝ u := by
      rw [smul_smul]; congr 1; field_simp [hn.ne']; ring
    rw [hL] at h1
    exact h1
  have hprod : HasFDerivAt (fun x : Euc2 => (κ + (1 - κ) * ‖x‖⁻¹) • x) _ u :=
    hsc.smul (hasFDerivAt_id u)
  have hL : (κ + (1 - κ) * ‖u‖⁻¹) • ContinuousLinearMap.id ℝ Euc2 +
        (((κ - 1) / ‖u‖ ^ 3) • innerSL ℝ u).smulRight u =
      ((1 + κ * (‖u‖ - 1)) / ‖u‖) • ContinuousLinearMap.id ℝ Euc2 +
        ((κ - 1) / ‖u‖ ^ 3) • (innerSL ℝ u).smulRight u := by
    ext v i
    simp [ContinuousLinearMap.smulRight_apply]
    have hcoeff : κ + (1 - κ) * ‖u‖⁻¹ = (1 + κ * (‖u‖ - 1)) / ‖u‖ := by
      field_simp [hn.ne']; ring
    rw [hcoeff]; ring
  rw [← hL]
  exact hprod

lemma fd_fderiv_radScale_apply_rad {κ : ℝ} {u : Euc2} (hu : u ≠ 0) :
    fderiv ℝ (fdRadScale κ) u (‖u‖⁻¹ • u) = κ • (‖u‖⁻¹ • u) := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [(fd_hasFDerivAt_radScale hu).fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  rw [inner_smul_right, real_inner_self_eq_norm_sq, smul_smul, smul_smul, smul_smul, ← add_smul]
  congr 1; field_simp [hn.ne']; ring

lemma fd_fderiv_radScale_apply_perp {κ : ℝ} {u : Euc2} (hu : u ≠ 0) :
    fderiv ℝ (fdRadScale κ) u (fdPerp2D (‖u‖⁻¹ • u)) =
      ((1 + κ * (‖u‖ - 1)) / ‖u‖) • fdPerp2D (‖u‖⁻¹ • u) := by
  have horth : inner ℝ u (fdPerp2D (‖u‖⁻¹ • u)) = 0 := by
    rw [real_inner_comm]
    have hp : fdPerp2D (‖u‖⁻¹ • u) = ‖u‖⁻¹ • fdPerp2D u := by
      ext i; fin_cases i <;> simp [fdPerp2D, PiLp.smul_apply]
    rw [hp, inner_smul_left, fdPerp2D_inner_self, mul_zero]
  rw [(fd_hasFDerivAt_radScale hu).fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, horth, zero_smul, smul_zero, add_zero]

/-- 4D lift `(u, v) ↦ (fdRadScale κ u, v)`. -/
def fdRadScale4D (κ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (fdRadScale κ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)

lemma fdRadScale4D_contDiffOn (κ : ℝ) :
    ContDiffOn ℝ ∞ (fdRadScale4D κ) {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} :=
  euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (((fdRadScale_contDiffOn κ).comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz).prodMk
      euc4SndCLM.contDiff.contDiffOn)

lemma fd_bijective_of_injective_euc4 (L : Euc4 →L[ℝ] Euc4) (h : Function.Injective L) :
    Function.Bijective L :=
  ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp h⟩

lemma fd_isCompact_seam :
    IsCompact {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
  have heq : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} =
      euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ Metric.closedBall (0 : Euc2) 1) := by
    ext z; constructor
    · intro hz
      exact ⟨euc4ToEuc2Prod z, ⟨mem_sphere_zero_iff_norm.mpr hz.1,
        mem_closedBall_zero_iff.mpr hz.2⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      show ‖(euc4ToEuc2Prod (euc2ProdToEuc4 p)).1‖ = 1 ∧ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 p)).2‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨mem_sphere_zero_iff_norm.mp h1, mem_closedBall_zero_iff.mp h2⟩
  rw [heq]
  exact ((isCompact_sphere (0 : Euc2) 1).prod (isCompact_closedBall (0 : Euc2) 1)).image
    euc2ProdToEuc4CLM.continuous

lemma fd_fderiv_id_on_seam {U_Ψ : Set Euc4} {Ψ : Euc4 → Euc4}
    (hU_open : IsOpen U_Ψ)
    (hK_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_Ψ)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ U_Ψ)
    (hΨ_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → Ψ z = z)
    {s v : Euc2} (hs : ‖s‖ = 1) (hv : ‖v‖ ≤ 1) :
    fderiv ℝ Ψ (euc2ProdToEuc4 (s, v)) (euc2ProdToEuc4 (fdPerp2D s, 0)) =
      euc2ProdToEuc4 (fdPerp2D s, 0) ∧
    (∀ w : Euc2, fderiv ℝ Ψ (euc2ProdToEuc4 (s, v)) (euc2ProdToEuc4 (0, w)) =
      euc2ProdToEuc4 (0, w)) := by
  have hz_mem : ∀ w : Euc2, ‖w‖ ≤ 1 → euc2ProdToEuc4 (s, w) ∈ U_Ψ := fun w hw =>
    hK_sub (show ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (s, w))).1‖ = 1 ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (s, w))).2‖ ≤ 1 by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨hs, hw⟩)
  constructor
  · let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (rotAngle2D t s, v)
    have hγ0 : γ 0 = euc2ProdToEuc4 (s, v) := by simp [γ, rotAngle2D_zero]
    have hγd : HasDerivAt γ (euc2ProdToEuc4 (fdPerp2D s, 0)) 0 :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0
        ((fd_hasDerivAt_rotAngle2D_zero s).prodMk (hasDerivAt_const 0 v))
    have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (γ 0)) (γ 0) :=
      ((hΨ_cd.contDiffAt (hU_open.mem_nhds (hγ0 ▸ hz_mem v hv))).differentiableAt
        (by simp)).hasFDerivAt
    have hcomp : HasDerivAt (Ψ ∘ γ) (fderiv ℝ Ψ (γ 0) (euc2ProdToEuc4 (fdPerp2D s, 0))) 0 :=
      hΨd.comp_hasDerivAt 0 hγd
    have heq : Ψ ∘ γ = γ := funext fun t => by
      dsimp only [Function.comp_apply, γ]
      apply hΨ_id
      · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D, hs]
      · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv
    rw [heq] at hcomp
    rw [← hγ0]; exact hcomp.unique hγd
  · intro w
    have hopen_case : ∀ v' : Euc2, ‖v'‖ < 1 →
        fderiv ℝ Ψ (euc2ProdToEuc4 (s, v')) (euc2ProdToEuc4 (0, w)) =
          euc2ProdToEuc4 (0, w) := by
      intro v' hv'
      let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (s, v' + t • w)
      have hγ0 : γ 0 = euc2ProdToEuc4 (s, v') := by simp [γ]
      have h1 : HasDerivAt (fun t : ℝ => v' + t • w) w 0 := by
        have h : HasDerivAt (fun t : ℝ => v' + t • w) (0 + (1 : ℝ) • w) 0 :=
          (hasDerivAt_const (0 : ℝ) v').add ((hasDerivAt_id (0 : ℝ)).smul_const w)
        simpa only [zero_add, one_smul] using h
      have hγd : HasDerivAt γ (euc2ProdToEuc4 (0, w)) 0 :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 s).prodMk h1)
      have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (γ 0)) (γ 0) :=
        ((hΨ_cd.contDiffAt (hU_open.mem_nhds (hγ0 ▸ hz_mem v' hv'.le))).differentiableAt
          (by simp)).hasFDerivAt
      have hev : γ =ᶠ[𝓝 (0 : ℝ)] (Ψ ∘ γ) := by
        have ho : IsOpen {t : ℝ | ‖v' + t • w‖ < 1} :=
          isOpen_lt (continuous_const.add (continuous_id.smul continuous_const)).norm continuous_const
        filter_upwards [ho.mem_nhds (by simpa using hv')] with t ht
        dsimp only [Function.comp_apply, γ]
        exact (hΨ_id _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hs)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ht.le)).symm
      have hcomp := (hΨd.comp_hasDerivAt 0 hγd).congr_of_eventuallyEq hev
      rw [← hγ0]; exact hcomp.unique hγd
    let path : ℝ → Euc4 := fun τ => euc2ProdToEuc4 (s, τ • v)
    have hpath : Continuous path :=
      euc2ProdToEuc4CLM.continuous.comp
        (continuous_const.prodMk (continuous_id.smul continuous_const))
    let F : ℝ → Euc4 := fun τ => fderiv ℝ Ψ (path τ) (euc2ProdToEuc4 (0, w))
    have hFcont : ContinuousAt F 1 := by
      have hdf : ContinuousOn (fderiv ℝ Ψ) U_Ψ :=
        hΨ_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)
      have hca : ContinuousAt (fderiv ℝ Ψ) (path 1) :=
        hdf.continuousAt (hU_open.mem_nhds (by simp only [path, one_smul]; exact hz_mem v hv))
      have hcomp : ContinuousAt (fun τ => fderiv ℝ Ψ (path τ)) 1 := hca.comp hpath.continuousAt
      exact (ContinuousLinearMap.apply ℝ Euc4 (euc2ProdToEuc4 (0, w))).continuous.continuousAt.comp hcomp
    have htend : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (F 1)) :=
      hFcont.tendsto.mono_left nhdsWithin_le_nhds
    have htend_c : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (euc2ProdToEuc4 (0, w))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with τ hτ
      symm; apply hopen_case (τ • v)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ.1]
      exact (mul_le_of_le_one_right hτ.1.le hv).trans_lt hτ.2
    have hF1 : F 1 = euc2ProdToEuc4 (0, w) := tendsto_nhds_unique htend htend_c
    simpa [F, path] using hF1

lemma fd_smoothTransition_deriv_nonneg (x : ℝ) :
    0 ≤ deriv Real.smoothTransition x :=
  (Real.smoothTransition.monotone).deriv_nonneg

lemma fd_exists_smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M := by
  have hcd1 : ContDiff ℝ 1 Real.smoothTransition :=
    Real.smoothTransition.contDiff (n := (1 : ℕ∞))
  have hcont : Continuous (deriv Real.smoothTransition) := (contDiff_one_iff_deriv.mp hcd1).2
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 2
  · exact (by simpa [Real.norm_eq_abs] using hB x hx : |deriv Real.smoothTransition x| ≤ B).trans
      (le_max_right _ _)
  · rcases lt_or_ge x (-1) with hlt | hge
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds (by linarith : x < 0)) fun y hy =>
          Real.smoothTransition.zero_of_nonpos hy.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; positivity
    · have hgt : 1 < x := by by_contra h; exact hx ⟨hge, by linarith⟩
      have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy =>
          Real.smoothTransition.one_of_one_le hy.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; positivity

end ExtTorusAndRadScale

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fd_hasFDerivAt_radScale
#print axioms Poincare4DModern.Core.fd_fderiv_id_on_seam
#print axioms Poincare4DModern.Core.fd_exists_smoothTransition_deriv_bound
