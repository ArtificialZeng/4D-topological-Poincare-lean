/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04A_ExteriorShellBaseBridge4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04F1_ExitRimQuarterTurn4D

/-!
# Frontier #3 Path Alpha — Module `Sub24Prot_04F2`: Curved `04D` Collar-Seam Regularity & Puncture-Avoiding Angle Slide
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04F2_CollarSeamRegAndAngleSlide4D`)

Provides:
1. **`sub24Prot_04F_collarQInv_chordAngle_regular`**:
   Proves `ψ_seam x := sub24Prot_chordToAngle (sub24Prot_collarQInv b_q u_j δ_j (a_exit + x))` is
   `C^∞` on an open neighborhood of `0`, has bijective `fderiv ℝ ψ_seam 0` with exact determinant
   sign `if b_q then -1 else 1` (100% independent of `a_exit`!), and satisfies `|ψ_seam 0 i| < π/2`,
   `1/4 < ‖ψ_seam 0‖ < 1`, and `1/16 < ‖rot(ψ_seam 0 0) - e₀‖² + ‖rot(ψ_seam 0 1) - e₀‖²`.
2. **`sub24Prot_04F_punctureAvoiding_angleSlide_euc4`**:
   Constructs a `C^∞` puncture-avoiding 2D angle-slide `Cdx25B2RegularAnnulus Euc4` carrying ANY
   bijective 2D linear frame `J` from `a_start` (`‖a_start‖ ≥ 1`) to `a_end` (`0 < ‖a_end‖ ≤ 1`,
   outside the Stage-1 puncture) inside a compact puncture-avoiding `K_ang ⊆ (-π, π)²`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Curved `Sub24Prot_04D` Seam Regularity & Exact Determinant Sign -/

section CollarSeamRegularity

/-- **Curved `04D` Seam Regularity & Exact Orientation Sign (`sub24Prot_04F_collarQInv_chordAngle_regular`)**:
Proves `ψ_seam x := sub24Prot_chordToAngle (sub24Prot_collarQInv b_q u_j δ_j (a_exit + x))` is `C^∞`
on an open neighborhood of `0`, has bijective `fderiv ℝ ψ_seam 0` with exact determinant sign
`if b_q then -1 else 1` (100% independent of `a_exit`!), and satisfies `1/4 < ‖ψ_seam 0‖ < 1` and
`1/16 < ‖rot(ψ_seam 0 0) - e₀‖² + ‖rot(ψ_seam 0 1) - e₀‖²`. -/
theorem sub24Prot_04F_collarQInv_chordAngle_regular
    (b_q : Bool) {u_j a_exit : Euc 2} {δ_j : ℝ}
    (hδ0 : 0 < δ_j) (hlo : (1 - 1 / 128 : ℝ) * δ_j < ‖a_exit - u_j‖)
    (hhi : ‖a_exit - u_j‖ < δ_j) :
    let ψ_seam : Euc 2 → Euc 2 := fun x =>
      sub24Prot_chordToAngle (sub24Prot_collarQInv b_q u_j δ_j (a_exit + x))
    ∃ U₂ : Set (Euc 2), IsOpen U₂ ∧ (0 : Euc 2) ∈ U₂ ∧
      (∀ x ∈ U₂, 0 < ‖a_exit + x - u_j‖ ∧ ‖a_exit + x - u_j‖ < 3 * δ_j ∧
        ‖sub24Prot_collarQInv b_q u_j δ_j (a_exit + x)‖ < 1) ∧
      ContDiffOn ℝ ∞ ψ_seam U₂ ∧
      Function.Bijective (fderiv ℝ ψ_seam 0) ∧
      0 < (if b_q then (-1 : ℝ) else 1) * LinearMap.det (fderiv ℝ ψ_seam 0).toLinearMap ∧
      |ψ_seam 0 0| < Real.pi / 2 ∧ |ψ_seam 0 1| < Real.pi / 2 ∧
      (1 / 4 : ℝ) < ‖ψ_seam 0‖ ∧ ‖ψ_seam 0‖ < 1 ∧
      (1 / 16 : ℝ) < ‖rotAngle2D (ψ_seam 0 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (ψ_seam 0 1) torusBaseE0 - torusBaseE0‖ ^ 2 := by
  intro ψ_seam
  let U₂ : Set (Euc 2) := {x : Euc 2 | (1 / 2 : ℝ) * δ_j < ‖a_exit + x - u_j‖ ∧
    ‖a_exit + x - u_j‖ < 2 * δ_j}
  have hU₂_open : IsOpen U₂ :=
    (isOpen_lt continuous_const ((continuous_const.add continuous_id).sub continuous_const).norm).inter
      (isOpen_lt ((continuous_const.add continuous_id).sub continuous_const).norm continuous_const)
  have h0_mem : (0 : Euc 2) ∈ U₂ := ⟨by rw [add_zero]; nlinarith, by rw [add_zero]; nlinarith⟩
  have hU₂_bd : ∀ x ∈ U₂, 0 < ‖a_exit + x - u_j‖ ∧ ‖a_exit + x - u_j‖ < 3 * δ_j ∧
      ‖sub24Prot_collarQInv b_q u_j δ_j (a_exit + x)‖ < 1 := fun x hx => by
    have h1 : 0 < ‖a_exit + x - u_j‖ := by nlinarith [hx.1]
    have h2 : ‖a_exit + x - u_j‖ < 3 * δ_j := by nlinarith [hx.2]
    have hnq := sub24Prot_collarQInv_norm b_q hδ0 h1 h2
    have hdiv : 1 / 2 < ‖a_exit + x - u_j‖ / δ_j := (lt_div_iff₀ hδ0).mpr hx.1
    exact ⟨h1, h2, by rw [hnq]; linarith⟩
  let radInv : Euc 2 → Euc 2 := fun w => (((3 - ‖w‖) / 8) * ‖w‖⁻¹) • w
  let aff : Euc 2 → Euc 2 := fun x => δ_j⁻¹ • (a_exit + x - u_j)
  have hqInv_eq : ∀ x : Euc 2, sub24Prot_collarQInv b_q u_j δ_j (a_exit + x) =
      tgReflX2D b_q (radInv (aff x)) := fun x => by
    change (((3 - ‖aff x‖) / 8) * ‖aff x‖⁻¹) • tgReflX2D b_q (aff x) =
      tgReflX2D b_q ((((3 - ‖aff x‖) / 8) * ‖aff x‖⁻¹) • aff x)
    exact (ContinuousLinearMap.map_smul (tgReflX2D b_q) (((3 - ‖aff x‖) / 8) * ‖aff x‖⁻¹) (aff x)).symm
  have hradInv_cd : ∀ w : Euc 2, w ≠ 0 → ContDiffAt ℝ ∞ radInv w := fun w hw => by
    have hnorm : ContDiffAt ℝ ∞ (fun y : Euc 2 => ‖y‖) w := contDiffAt_id.norm ℝ hw
    exact ((((contDiffAt_const.sub hnorm).div_const 8).mul (hnorm.inv (norm_ne_zero_iff.mpr hw))).smul
      contDiffAt_id)
  have hchord_cd : ∀ q : Euc 2, ‖q‖ < 1 → ContDiffAt ℝ ∞ sub24Prot_chordToAngle q := fun q hq => by
    have hq0 : |q 0| < 1 := (sub24Prot_04F_abs_le_norm q 0).trans_lt hq
    have hq1 : |q 1| < 1 := (sub24Prot_04F_abs_le_norm q 1).trans_lt hq
    have hpi : ContDiffAt ℝ ∞ (fun y : Euc 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![2 * Real.arcsin (y 0 / 2), 2 * Real.arcsin (y 1 / 2)]) q :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp q
        (contDiffAt_pi.mpr fun i => by
          fin_cases i
          · exact contDiffAt_const.mul ((Real.contDiffAt_arcsin (n := ∞)
              (by linarith [(abs_lt.mp hq0).1]) (by linarith [(abs_lt.mp hq0).2])).comp q
              (((EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.contDiffAt).div_const 2))
          · exact contDiffAt_const.mul ((Real.contDiffAt_arcsin (n := ∞)
              (by linarith [(abs_lt.mp hq1).1]) (by linarith [(abs_lt.mp hq1).2])).comp q
              (((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.contDiffAt).div_const 2)))
    exact hpi.congr_of_eventuallyEq (Eventually.of_forall fun y => by ext i; fin_cases i <;> rfl)
  have haff_cd : ContDiff ℝ ∞ aff := by
    show ContDiff ℝ ∞ (fun x : Euc 2 => δ_j⁻¹ • (a_exit + x - u_j))
    exact ((contDiff_const.add contDiff_id).sub contDiff_const).const_smul δ_j⁻¹
  have hψ_cd : ContDiffOn ℝ ∞ ψ_seam U₂ := fun x hx => by
    obtain ⟨h1, _, h3⟩ := hU₂_bd x hx
    have hw_ne : aff x ≠ 0 := by
      dsimp only [aff]; rw [smul_ne_zero_iff]; exact ⟨inv_ne_zero hδ0.ne', norm_ne_zero_iff.mp h1.ne'⟩
    have hq_cd : ContDiffAt ℝ ∞ (fun y => sub24Prot_collarQInv b_q u_j δ_j (a_exit + y)) x :=
      ((tgReflX2D b_q).contDiff.contDiffAt.comp x ((hradInv_cd (aff x) hw_ne).comp x haff_cd.contDiffAt)).congr_of_eventuallyEq
        (Eventually.of_forall fun y => hqInv_eq y)
    exact ((hchord_cd _ h3).comp x hq_cd).contDiffWithinAt
  set w₀ : Euc 2 := aff 0
  set q₀ : Euc 2 := sub24Prot_collarQInv b_q u_j δ_j a_exit
  have hw₀_norm : ‖w₀‖ = ‖a_exit - u_j‖ / δ_j := by
    dsimp only [w₀, aff]; rw [add_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le), div_eq_inv_mul]
  have hw₀_pos : 0 < ‖w₀‖ := by rw [hw₀_norm]; exact div_pos (by nlinarith) hδ0
  have hw₀_lt3 : ‖w₀‖ < 3 := by rw [hw₀_norm]; exact (div_lt_iff₀ hδ0).mpr (by nlinarith)
  have hw₀_ne : w₀ ≠ 0 := norm_ne_zero_iff.mp hw₀_pos.ne'
  have hq₀_lt1 : ‖q₀‖ < 1 := by simpa [q₀] using (hU₂_bd 0 h0_mem).2.2
  have hq₀_bd := sub24Prot_04C_chordToAngle_bounds hq₀_lt1
  have hdet_chord : 0 < LinearMap.det (fderiv ℝ sub24Prot_chordToAngle q₀).toLinearMap := by
    let invChord : Euc 2 → Euc 2 := fun a => WithLp.toLp 2 ![2 * Real.sin (a 0 / 2), 2 * Real.sin (a 1 / 2)]
    set a₀ := sub24Prot_chordToAngle q₀
    let Dinv : Euc 2 →L[ℝ] Euc 2 :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          Real.cos (a₀ i / 2) • (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ))
    have hDinv_fd : HasFDerivAt invChord Dinv a₀ := by
      have hcomp_fd : HasFDerivAt (fun a : Euc 2 => ![2 * Real.sin (a 0 / 2), 2 * Real.sin (a 1 / 2)])
          (ContinuousLinearMap.pi fun i : Fin 2 => Real.cos (a₀ i / 2) • (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ)) a₀ := by
        rw [hasFDerivAt_pi]; intro i
        have h1 : HasDerivAt (fun t : ℝ => 2 * Real.sin (t / 2)) (Real.cos (a₀ i / 2)) (a₀ i) :=
          ((((hasDerivAt_id (a₀ i)).div_const 2).sin).const_mul 2).congr_deriv (by simp only [id_eq]; ring)
        have h2 := h1.comp_hasFDerivAt a₀ (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).hasFDerivAt
        fin_cases i <;> exact h2
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp a₀ hcomp_fd
    have hcomp_id : invChord ∘ sub24Prot_chordToAngle =ᶠ[𝓝 q₀] id := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hq₀_lt1] with q hq
      have hq0 : |q 0| ≤ 2 := by linarith [(sub24Prot_04F_abs_le_norm q 0).trans_lt hq]
      have hq1 : |q 1| ≤ 2 := by linarith [(sub24Prot_04F_abs_le_norm q 1).trans_lt hq]
      ext i; fin_cases i
      · simp only [Function.comp_apply, invChord, sub24Prot_chordToAngle, id_eq, WithLp.ofLp_toLp,
          Fin.zero_eta, Matrix.cons_val_zero]
        rw [show 2 * Real.arcsin (q 0 / 2) / 2 = Real.arcsin (q 0 / 2) by ring,
          Real.sin_arcsin (by linarith [(abs_le.mp hq0).1]) (by linarith [(abs_le.mp hq0).2])]; ring
      · simp only [Function.comp_apply, invChord, sub24Prot_chordToAngle, id_eq, WithLp.ofLp_toLp,
          Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [show 2 * Real.arcsin (q 1 / 2) / 2 = Real.arcsin (q 1 / 2) by ring,
          Real.sin_arcsin (by linarith [(abs_le.mp hq1).1]) (by linarith [(abs_le.mp hq1).2])]; ring
    have hfd_comp : Dinv.comp (fderiv ℝ sub24Prot_chordToAngle q₀) = ContinuousLinearMap.id ℝ (Euc 2) :=
      (hDinv_fd.comp q₀ ((hchord_cd q₀ hq₀_lt1).differentiableAt (by simp)).hasFDerivAt).unique
        ((hasFDerivAt_id q₀).congr_of_eventuallyEq hcomp_id)
    have hdet_mul : LinearMap.det Dinv.toLinearMap * LinearMap.det (fderiv ℝ sub24Prot_chordToAngle q₀).toLinearMap = 1 := by
      rw [← LinearMap.det_comp]; change LinearMap.det (Dinv.comp _).toLinearMap = 1
      rw [hfd_comp]; exact LinearMap.det_id
    have hdet_Dinv : LinearMap.det Dinv.toLinearMap = Real.cos (a₀ 0 / 2) * Real.cos (a₀ 1 / 2) := by
      rw [sub24Prot_04F_det_euc2]; simp [Dinv]
    have ha0_lt : |a₀ 0| < Real.pi / 2 := hq₀_bd.1
    have ha1_lt : |a₀ 1| < Real.pi / 2 := hq₀_bd.2.1
    have hc0 : 0 < Real.cos (a₀ 0 / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, (abs_lt.mp ha0_lt).1],
        by linarith [Real.pi_pos, (abs_lt.mp ha0_lt).2]⟩
    have hc1 : 0 < Real.cos (a₀ 1 / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, (abs_lt.mp ha1_lt).1],
        by linarith [Real.pi_pos, (abs_lt.mp ha1_lt).2]⟩
    rw [hdet_Dinv] at hdet_mul; nlinarith [mul_pos hc0 hc1]
  have hdet_rad : LinearMap.det (fderiv ℝ radInv w₀).toLinearMap < 0 := by
    have hd_g : HasDerivAt (fun s : ℝ => (3 - s) / 8) (-(1 / 8 : ℝ)) ‖w₀‖ :=
      (((hasDerivAt_id ‖w₀‖).const_sub 3).div_const 8).congr_deriv (by ring)
    have hd_h : HasDerivAt (fun s : ℝ => ((3 - s) / 8) * s⁻¹) (-(3 / (8 * ‖w₀‖ ^ 2))) ‖w₀‖ :=
      (hd_g.mul (hasDerivAt_inv hw₀_pos.ne')).congr_deriv (by field_simp [hw₀_pos.ne']; ring)
    have hd_norm : HasFDerivAt (fun y : Euc 2 => ‖y‖) (‖w₀‖⁻¹ • innerSL ℝ w₀) w₀ := by
      have hsq : HasFDerivAt (fun y : Euc 2 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ w₀) w₀ := by
        convert (hasFDerivAt_id w₀).inner ℝ (hasFDerivAt_id w₀) using 1
        · funext y; exact (real_inner_self_eq_norm_sq y).symm
        · ext w; simp [fderivInnerCLM_apply, real_inner_comm]; ring
      have hsqrt := (Real.hasDerivAt_sqrt (sq_pos_of_pos hw₀_pos).ne').comp_hasFDerivAt w₀ hsq
      have heq : (Real.sqrt ∘ fun y : Euc 2 => ‖y‖ ^ 2) = fun y : Euc 2 => ‖y‖ :=
        funext fun y => Real.sqrt_sq (norm_nonneg y)
      rw [heq, Real.sqrt_sq hw₀_pos.le] at hsqrt
      convert hsqrt using 1; ext w; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      field_simp [hw₀_pos.ne']
    have hd_map : HasFDerivAt radInv _ w₀ :=
      ((hd_h.comp_hasFDerivAt w₀ hd_norm).smul (hasFDerivAt_id w₀)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    rw [hd_map.fderiv, sub24Prot_04F_det_euc2]
    have hsq_w : (w₀ 0) ^ 2 + (w₀ 1) ^ 2 = ‖w₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hi0 : ⟪w₀, WithLp.toLp 2 ![(1 : ℝ), 0]⟫ = w₀ 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two]
    have hi1 : ⟪w₀, WithLp.toLp 2 ![(0 : ℝ), 1]⟫ = w₀ 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, Function.comp_apply, id_eq,
      hi0, hi1, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, zero_add]
    have hval : ((3 - ‖w₀‖) / 8 * ‖w₀‖⁻¹ + -(3 / (8 * ‖w₀‖ ^ 2)) * (‖w₀‖⁻¹ * w₀ 0) * w₀ 0) *
        ((3 - ‖w₀‖) / 8 * ‖w₀‖⁻¹ + -(3 / (8 * ‖w₀‖ ^ 2)) * (‖w₀‖⁻¹ * w₀ 1) * w₀ 1) -
        -(3 / (8 * ‖w₀‖ ^ 2)) * (‖w₀‖⁻¹ * w₀ 1) * w₀ 0 *
        (-(3 / (8 * ‖w₀‖ ^ 2)) * (‖w₀‖⁻¹ * w₀ 0) * w₀ 1) =
        -(3 - ‖w₀‖) / (64 * ‖w₀‖) := by
      have h1 : ‖w₀‖ ≠ 0 := hw₀_pos.ne'
      have h2 : (w₀ 1) ^ 2 = ‖w₀‖ ^ 2 - (w₀ 0) ^ 2 := by linarith [hsq_w]
      field_simp [h1]; ring_nf; rw [h2]; ring
    rw [hval]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have haff_fd : HasFDerivAt aff (δ_j⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)) 0 :=
    (((hasFDerivAt_id (0 : Euc 2)).const_add a_exit).sub_const u_j).const_smul δ_j⁻¹
  have hψ_fd : fderiv ℝ ψ_seam 0 =
      (fderiv ℝ sub24Prot_chordToAngle q₀).comp
        ((tgReflX2D b_q).comp ((fderiv ℝ radInv w₀).comp (δ_j⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)))) := by
    have h1 := ((hchord_cd q₀ hq₀_lt1).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (tgReflX2D b_q) (tgReflX2D b_q) (radInv w₀) := (tgReflX2D b_q).hasFDerivAt
    have h3 := ((hradInv_cd w₀ hw₀_ne).differentiableAt (by simp)).hasFDerivAt
    have hq_eq0 : tgReflX2D b_q (radInv (aff 0)) = q₀ := (hqInv_eq 0).symm.trans (by simp [q₀])
    have h1' : HasFDerivAt sub24Prot_chordToAngle (fderiv ℝ sub24Prot_chordToAngle q₀)
        (tgReflX2D b_q (radInv (aff 0))) := by rwa [hq_eq0]
    have h34 : HasFDerivAt (radInv ∘ aff) ((fderiv ℝ radInv w₀).comp (δ_j⁻¹ • ContinuousLinearMap.id ℝ (Euc 2))) 0 :=
      h3.comp 0 haff_fd
    have h234 : HasFDerivAt ((tgReflX2D b_q) ∘ radInv ∘ aff)
        ((tgReflX2D b_q).comp ((fderiv ℝ radInv w₀).comp (δ_j⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)))) 0 :=
      h2.comp 0 h34
    exact ((h1'.comp 0 h234).congr_of_eventuallyEq
      (Eventually.of_forall fun x => by dsimp only [ψ_seam, Function.comp_apply]; rw [hqInv_eq x])).fderiv
  have hdet_aff : LinearMap.det (δ_j⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)).toLinearMap = δ_j⁻¹ ^ 2 := by
    rw [sub24Prot_04F_det_euc2]; simp [sq]
  have hdet_ψ : LinearMap.det (fderiv ℝ ψ_seam 0).toLinearMap =
      LinearMap.det (fderiv ℝ sub24Prot_chordToAngle q₀).toLinearMap *
      (if b_q then (1 : ℝ) else -1) *
      LinearMap.det (fderiv ℝ radInv w₀).toLinearMap * δ_j⁻¹ ^ 2 := by
    rw [hψ_fd]
    change LinearMap.det ((fderiv ℝ sub24Prot_chordToAngle q₀).toLinearMap.comp
      ((tgReflX2D b_q).toLinearMap.comp ((fderiv ℝ radInv w₀).toLinearMap.comp
        (δ_j⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)).toLinearMap))) = _
    rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp,
      sub24Prot_04F_det_tgReflX2D, hdet_aff]; ring
  have hdet_sign : 0 < (if b_q then (-1 : ℝ) else 1) * LinearMap.det (fderiv ℝ ψ_seam 0).toLinearMap := by
    rw [hdet_ψ]
    have hδ2 : 0 < δ_j⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hδ0)
    cases b_q <;> simp only [↓reduceIte, Bool.false_eq_true] <;> nlinarith [mul_pos hdet_chord hδ2]
  have hψ_bij : Function.Bijective (fderiv ℝ ψ_seam 0) := by
    set L := fderiv ℝ ψ_seam 0
    have hne : LinearMap.det L.toLinearMap ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hdet_sign; exact lt_irrefl 0 hdet_sign
    rw [sub24Prot_04F_det_euc2] at hne
    have hinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hdecomp : v = v 0 • WithLp.toLp 2 ![(1 : ℝ), 0] + v 1 • WithLp.toLp 2 ![0, 1] := by
        ext i; fin_cases i <;> simp
      have hL0 : v 0 • L (WithLp.toLp 2 ![(1 : ℝ), 0]) + v 1 • L (WithLp.toLp 2 ![0, 1]) = 0 := by
        rw [← map_smul, ← map_smul, ← map_add, ← hdecomp]; exact hv
      have he0 : v 0 * L (WithLp.toLp 2 ![(1 : ℝ), 0]) 0 + v 1 * L (WithLp.toLp 2 ![0, 1]) 0 = 0 := by
        simpa using congrArg (fun x : Euc 2 => x 0) hL0
      have he1 : v 0 * L (WithLp.toLp 2 ![(1 : ℝ), 0]) 1 + v 1 * L (WithLp.toLp 2 ![0, 1]) 1 = 0 := by
        simpa using congrArg (fun x : Euc 2 => x 1) hL0
      have hv0 : v 0 = 0 := (mul_eq_zero.mp (show (L (WithLp.toLp 2 ![(1 : ℝ), 0]) 0 *
          L (WithLp.toLp 2 ![0, 1]) 1 - L (WithLp.toLp 2 ![0, 1]) 0 *
          L (WithLp.toLp 2 ![(1 : ℝ), 0]) 1) * v 0 = 0 by
        linear_combination L (WithLp.toLp 2 ![0, 1]) 1 * he0 - L (WithLp.toLp 2 ![0, 1]) 0 * he1)).resolve_left hne
      have hv1 : v 1 = 0 := (mul_eq_zero.mp (show (L (WithLp.toLp 2 ![(1 : ℝ), 0]) 0 *
          L (WithLp.toLp 2 ![0, 1]) 1 - L (WithLp.toLp 2 ![0, 1]) 0 *
          L (WithLp.toLp 2 ![(1 : ℝ), 0]) 1) * v 1 = 0 by
        linear_combination -L (WithLp.toLp 2 ![(1 : ℝ), 0]) 1 * he0 + L (WithLp.toLp 2 ![(1 : ℝ), 0]) 0 * he1)).resolve_left hne
      ext i; fin_cases i <;> simp [hv0, hv1]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hnq₀ : ‖q₀‖ = (3 - ‖a_exit - u_j‖ / δ_j) / 8 :=
    sub24Prot_collarQInv_norm b_q hδ0 (by nlinarith) (by nlinarith)
  have hq₀_gt : (1 / 4 : ℝ) < ‖q₀‖ := by
    rw [hnq₀]; have : ‖a_exit - u_j‖ / δ_j < 1 := (div_lt_one hδ0).mpr hhi; linarith
  have hq₀_lt : ‖q₀‖ < 1 / 4 + 1 / 1024 := by
    rw [hnq₀]; have : 1 - 1 / 128 < ‖a_exit - u_j‖ / δ_j := (lt_div_iff₀ hδ0).mpr hlo; linarith
  have hψ0_eq : ψ_seam 0 = sub24Prot_chordToAngle q₀ := by simp [ψ_seam, q₀]
  have harcsin_lt : ∀ t : ℝ, |t| < 1 / 3 → |2 * Real.arcsin (t / 2)| < 2 / 3 := fun t ht => by
    have hsin13 : (1 / 6 : ℝ) < Real.sin (1 / 3) := by
      have hj := Real.mul_le_sin (x := (1 / 3 : ℝ)) (by norm_num) (by linarith [Real.pi_gt_three])
      have h1 : (1 / 6 : ℝ) < (2 / Real.pi) * (1 / 3) := by
        rw [show (2 / Real.pi) * (1 / 3) = 2 / (3 * Real.pi) by ring,
          div_lt_div_iff₀ (by norm_num) (by positivity)]
        linarith [Real.pi_lt_four]
      linarith
    have hlt : |t / 2| < Real.sin (1 / 3) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have h1 : -(1 / 3 : ℝ) < Real.arcsin (t / 2) := by
      have h1_lt : Real.sin (-(1 / 3 : ℝ)) < t / 2 := by
        rw [Real.sin_neg]; linarith [(abs_lt.mp hlt).1]
      have h1_le : t / 2 ≤ 1 := by linarith [(abs_lt.mp hlt).2, Real.sin_le_one (1 / 3)]
      have h' := Real.arcsin_lt_arcsin (Real.neg_one_le_sin (-(1 / 3 : ℝ))) h1_lt h1_le
      rwa [Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])] at h'
    have h2 : Real.arcsin (t / 2) < 1 / 3 := by
      have h2_ge : -1 ≤ t / 2 := by linarith [(abs_lt.mp hlt).1, Real.sin_le_one (1 / 3)]
      have h' := Real.arcsin_lt_arcsin h2_ge (abs_lt.mp hlt).2 (Real.sin_le_one (1 / 3))
      rwa [Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])] at h'
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_lt.mpr ⟨h1, h2⟩]
  have hψ0_lt1 : ‖ψ_seam 0‖ < 1 := by
    have h0 := harcsin_lt (q₀ 0) ((sub24Prot_04F_abs_le_norm q₀ 0).trans_lt (by linarith))
    have h1 := harcsin_lt (q₀ 1) ((sub24Prot_04F_abs_le_norm q₀ 1).trans_lt (by linarith))
    have hsq : ‖ψ_seam 0‖ ^ 2 < 1 := by
      rw [hψ0_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [sub24Prot_chordToAngle, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs]
      nlinarith [abs_nonneg (2 * Real.arcsin (q₀ 0 / 2)), abs_nonneg (2 * Real.arcsin (q₀ 1 / 2))]
    nlinarith [norm_nonneg (ψ_seam 0)]
  refine ⟨U₂, hU₂_open, h0_mem, hU₂_bd, hψ_cd, hψ_bij, hdet_sign,
    by rw [hψ0_eq]; exact hq₀_bd.1, by rw [hψ0_eq]; exact hq₀_bd.2.1,
    by rw [hψ0_eq]; exact hq₀_gt.trans_le hq₀_bd.2.2.2, hψ0_lt1, ?_⟩
  rw [hψ0_eq, hq₀_bd.2.2.1]; nlinarith

end CollarSeamRegularity

/-! ## Section 2: Smooth Puncture-Avoiding 2D Angle Slide in `(-π, π)²` -/

section PunctureAvoidingSlide

/-- **Puncture-Avoiding 2D Angle Slide (`sub24Prot_04F_punctureAvoiding_angleSlide_euc4`)**:
Constructs a `C^∞` curve `γ : ℝ → Euc 2` from `a_start` (`‖a_start‖ ≥ 1`) to `a_end`
(`0 < ‖a_end‖ ≤ 1`, outside the Stage-1 puncture) staying strictly inside a compact
puncture-avoiding `K_ang ⊆ (-π, π)²`, and slides ANY bijective linear frame `J : Euc 2 →L[ℝ] Euc 2`
along `γ` inside `{R_1 ≤ ‖v‖ ≤ R_2}`! -/
theorem sub24Prot_04F_punctureAvoiding_angleSlide_euc4
    (a_start a_end : Euc 2) (J : Euc 2 →L[ℝ] Euc 2) (hJ : Function.Bijective J)
    (ha_s0 : |a_start 0| < Real.pi) (ha_s1 : |a_start 1| < Real.pi) (ha_sn : 1 ≤ ‖a_start‖)
    (ha_en0 : 0 < ‖a_end‖) (ha_en1 : ‖a_end‖ ≤ 1)
    (ha_ep : (1 / 16 : ℝ) < ‖rotAngle2D (a_end 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D (a_end 1) torusBaseE0 - torusBaseE0‖ ^ 2) :
    ∃ (K_ang : Set (Euc 2)) (ε_max : ℝ),
      IsCompact K_ang ∧ 0 < ε_max ∧
      (∀ a ∈ K_ang, |a 0| < Real.pi ∧ |a 1| < Real.pi ∧
        (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2) ∧
      ∀ {ε R_1 R_2 : ℝ}, 0 < ε → ε ≤ ε_max → 0 < R_1 → R_1 < R_2 →
        ∃ A : Cdx25B2RegularAnnulus Euc4,
          (∀ qp : attachingRegion,
            A.F (handleToEuc4 qp.1) = euc2ProdToEuc4 (a_start + ε • J qp.1.2.1, R_1 • qp.1.1.1)) ∧
          (∀ qp : attachingRegion,
            A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • qp.1.1.1, qp.1.2.1)) =
              euc2ProdToEuc4 (a_end + ε • J qp.1.2.1, R_2 • qp.1.1.1)) ∧
          (∀ z ∈ cdx25B_annulus,
            (euc4ToEuc2Prod (A.F z)).1 ∈ K_ang ∧
            R_1 ≤ ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧
            ‖(euc4ToEuc2Prod (A.F z)).2‖ ≤ R_2 ∧
            (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A.F z)).2‖ < R_2)) := by
  have has_pos : 0 < ‖a_start‖ := by linarith
  let u_s : Euc 2 := ‖a_start‖⁻¹ • a_start
  let u_e : Euc 2 := ‖a_end‖⁻¹ • a_end
  have hu_s : ‖u_s‖ = 1 := by
    dsimp only [u_s]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr has_pos.le), inv_mul_cancel₀ has_pos.ne']
  have hu_e : ‖u_e‖ = 1 := by
    dsimp only [u_e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_en0.le), inv_mul_cancel₀ ha_en0.ne']
  obtain ⟨α_s, hα_s⟩ := sub24Prot_04F_unit_exists_rotAngle2D hu_s
  obtain ⟨α_e, hα_e⟩ := sub24Prot_04F_unit_exists_rotAngle2D hu_e
  let θ_arc : ℝ := α_e - α_s
  have hrot_arc : rotAngle2D θ_arc u_s = u_e := by
    rw [← hα_s, sub24Prot_rotAngle2D_add_e0, show α_s + θ_arc = α_e by dsimp only [θ_arc]; ring, hα_e]
  let φ₁ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t)
  let φ₂ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1)
  let φ₃ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 2)
  let rad : ℝ → ℝ := fun t =>
    (1 - φ₁ t) * ‖a_start‖ + φ₁ t * ((1 - φ₃ t) * 1 + φ₃ t * ‖a_end‖)
  let γ : ℝ → Euc 2 := fun t => rad t • rotAngle2D (θ_arc * φ₂ t) u_s
  have hγ_cd : ContDiff ℝ ∞ γ := by
    have hφ1 : ContDiff ℝ ∞ φ₁ := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
    have hφ2 : ContDiff ℝ ∞ φ₂ := Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    have hφ3 : ContDiff ℝ ∞ φ₃ := Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    have hrad : ContDiff ℝ ∞ rad :=
      ((contDiff_const.sub hφ1).mul contDiff_const).add
        (hφ1.mul (((contDiff_const.sub hφ3).mul contDiff_const).add (hφ3.mul contDiff_const)))
    have hrot : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D (θ_arc * φ₂ t) u_s) := by
      have hα : ContDiff ℝ ∞ (fun t : ℝ => θ_arc * φ₂ t) := contDiff_const.mul hφ2
      have hpi : ContDiff ℝ ∞ (fun t : ℝ => (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![Real.cos (θ_arc * φ₂ t) * u_s 0 - Real.sin (θ_arc * φ₂ t) * u_s 1,
            Real.sin (θ_arc * φ₂ t) * u_s 0 + Real.cos (θ_arc * φ₂ t) * u_s 1]) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
          fin_cases i
          · exact ((Real.contDiff_cos.comp hα).mul contDiff_const).sub ((Real.contDiff_sin.comp hα).mul contDiff_const)
          · exact ((Real.contDiff_sin.comp hα).mul contDiff_const).add ((Real.contDiff_cos.comp hα).mul contDiff_const))
      convert hpi using 1; funext t; ext i; fin_cases i <;> rfl
    exact hrad.smul hrot
  have hγ0 : γ 0 = a_start := by
    dsimp only [γ, rad, φ₁, φ₂, φ₃]
    rw [show (3 : ℝ) * 0 = 0 by ring, Real.smoothTransition.zero_of_nonpos le_rfl,
      Real.smoothTransition.zero_of_nonpos (by norm_num), Real.smoothTransition.zero_of_nonpos (by norm_num)]
    have h0 : rotAngle2D 0 u_s = u_s := by ext i; fin_cases i <;> simp [rotAngle2D]
    rw [mul_zero, h0, sub_zero, one_mul, zero_mul, add_zero]
    dsimp only [u_s]; rw [smul_smul, mul_inv_cancel₀ has_pos.ne', one_smul]
  have hγ1 : γ 1 = a_end := by
    dsimp only [γ, rad, φ₁, φ₂, φ₃]
    rw [Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num), Real.smoothTransition.one_of_one_le (by norm_num)]
    simp only [mul_one, sub_self, zero_mul, zero_add, one_mul, hrot_arc]
    dsimp only [u_e]; rw [smul_smul, mul_inv_cancel₀ ha_en0.ne', one_smul]
  let Ω : Set (Euc 2) :=
    {a : Euc 2 | |a 0| < Real.pi ∧ |a 1| < Real.pi ∧
      (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2}
  have hΩ_open : IsOpen Ω := by
    have hrot_c : ∀ i : Fin 2, Continuous (fun a : Euc 2 => rotAngle2D (a i) torusBaseE0) := fun i => by
      have h1 : Continuous (fun a : Euc 2 => WithLp.toLp 2 ![Real.cos (a i), Real.sin (a i)]) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => by
          fin_cases j
          · exact Real.continuous_cos.comp (EuclideanSpace.proj i).continuous
          · exact Real.continuous_sin.comp (EuclideanSpace.proj i).continuous)
      exact h1.congr fun a => (sub24Prot_rotAngle2D_e0_eq (a i)).symm
    exact (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous.abs continuous_const).inter
        (isOpen_lt continuous_const ((((hrot_c 0).sub continuous_const).norm.pow 2).add
          (((hrot_c 1).sub continuous_const).norm.pow 2))))
  have hγ_in_Ω : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω := fun t _ => by
    have h0_rot : rotAngle2D 0 u_s = u_s := by ext i; fin_cases i <;> simp [rotAngle2D]
    by_cases h1 : t ≤ 1 / 3
    · have h2 : φ₂ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have h3 : φ₃ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have hφ1_0 := Real.smoothTransition.nonneg (3 * t)
      have hφ1_1 := Real.smoothTransition.le_one (3 * t)
      have hrad_b : 1 ≤ rad t ∧ rad t ≤ ‖a_start‖ := by
        dsimp only [rad, φ₁]; rw [h3]; constructor <;> nlinarith
      have hγ_eq : γ t = (rad t * ‖a_start‖⁻¹) • a_start := by
        dsimp only [γ, u_s]; rw [h2, mul_zero, h0_rot, smul_smul]
      have hsc_le : rad t * ‖a_start‖⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one has_pos]; exact hrad_b.2
      have hsc_nn : 0 ≤ rad t * ‖a_start‖⁻¹ := mul_nonneg (by linarith) (inv_nonneg.mpr has_pos.le)
      have hg0 : |γ t 0| < Real.pi := by
        rw [hγ_eq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hsc_nn]; nlinarith [abs_nonneg (a_start 0)]
      have hg1 : |γ t 1| < Real.pi := by
        rw [hγ_eq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hsc_nn]; nlinarith [abs_nonneg (a_start 1)]
      have hgn : (1 / 2 : ℝ) ≤ ‖γ t‖ := by
        rw [hγ_eq, norm_smul, Real.norm_of_nonneg hsc_nn, mul_assoc, inv_mul_cancel₀ has_pos.ne', mul_one]; linarith
      exact ⟨hg0, hg1, sub24Prot_04C_jordan_outside_puncture hg0.le hg1.le hgn⟩
    · by_cases h2 : t ≤ 2 / 3
      · have h1' : φ₁ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have h3' : φ₃ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        have hrad1 : rad t = 1 := by dsimp only [rad]; rw [h1', h3']; ring
        have hgn : ‖γ t‖ = 1 := by dsimp only [γ]; rw [hrad1, one_smul, norm_rotAngle2D, hu_s]
        have hg0 : |γ t 0| < Real.pi :=
          ((sub24Prot_04F_abs_le_norm (γ t) 0).trans_eq hgn).trans_lt (by linarith [Real.pi_gt_three])
        have hg1 : |γ t 1| < Real.pi :=
          ((sub24Prot_04F_abs_le_norm (γ t) 1).trans_eq hgn).trans_lt (by linarith [Real.pi_gt_three])
        exact ⟨hg0, hg1, sub24Prot_04C_jordan_outside_puncture hg0.le hg1.le (by linarith)⟩
      · have h1' : φ₁ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have h2' : φ₂ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have hφ3_0 := Real.smoothTransition.nonneg (3 * t - 2)
        have hφ3_1 := Real.smoothTransition.le_one (3 * t - 2)
        have hrad_b : ‖a_end‖ ≤ rad t ∧ rad t ≤ 1 := by
          dsimp only [rad, φ₃]; rw [h1']; constructor <;> nlinarith
        have hγ_eq : γ t = (rad t * ‖a_end‖⁻¹) • a_end := by
          dsimp only [γ, u_e]; rw [h2', mul_one, hrot_arc, smul_smul]
        have hsc_ge : 1 ≤ rad t * ‖a_end‖⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div ha_en0]; exact hrad_b.1
        have hgn : ‖γ t‖ = rad t := by
          rw [hγ_eq, norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr ha_en0.le)),
            mul_assoc, inv_mul_cancel₀ ha_en0.ne', mul_one]
        have hg0 : |γ t 0| ≤ 1 := ((sub24Prot_04F_abs_le_norm (γ t) 0).trans_eq hgn).trans hrad_b.2
        have hg1 : |γ t 1| ≤ 1 := ((sub24Prot_04F_abs_le_norm (γ t) 1).trans_eq hgn).trans hrad_b.2
        have hmono : ∀ x y : ℝ, |x| ≤ |y| → |y| ≤ 1 →
            ‖rotAngle2D x torusBaseE0 - torusBaseE0‖ ^ 2 ≤ ‖rotAngle2D y torusBaseE0 - torusBaseE0‖ ^ 2 := by
          intro x y hxy hy1
          have hsq : ∀ s : ℝ, ‖rotAngle2D s torusBaseE0 - torusBaseE0‖ ^ 2 = 4 * Real.sin (|s| / 2) ^ 2 := fun s => by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [PiLp.sub_apply, rotAngle2D, torusBaseE0, WithLp.ofLp_toLp, Matrix.cons_val_zero,
              Matrix.cons_val_one, mul_one, mul_zero, sub_zero, add_zero, Real.norm_eq_abs, sq_abs]
            have h1' : Real.cos s = Real.cos (s / 2) ^ 2 - Real.sin (s / 2) ^ 2 := by
              have h := Real.cos_two_mul' (s / 2); rwa [show 2 * (s / 2) = s by ring] at h
            have h2' : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by
              have h := Real.sin_two_mul (s / 2); rwa [show 2 * (s / 2) = s by ring] at h
            have hcs := Real.sin_sq_add_cos_sq (s / 2)
            have habs : Real.sin (|s| / 2) ^ 2 = Real.sin (s / 2) ^ 2 := by
              rcases le_total 0 s with h | h
              · rw [abs_of_nonneg h]
              · rw [abs_of_nonpos h, neg_div, Real.sin_neg, neg_sq]
            rw [habs, h1', h2']; nlinarith
          rw [hsq, hsq]
          have hsin_le : Real.sin (|x| / 2) ≤ Real.sin (|y| / 2) :=
            Real.strictMonoOn_sin.monotoneOn
              ⟨by linarith [abs_nonneg x, Real.pi_pos], by linarith [Real.pi_gt_three]⟩
              ⟨by linarith [abs_nonneg y, Real.pi_pos], by linarith [Real.pi_gt_three]⟩ (by linarith)
          have hnn : 0 ≤ Real.sin (|x| / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_three])
          nlinarith
        have hge0 : |a_end 0| ≤ |γ t 0| := by
          rw [hγ_eq, PiLp.smul_apply, smul_eq_mul, abs_mul,
            abs_of_nonneg (show 0 ≤ rad t * ‖a_end‖⁻¹ by linarith [hsc_ge])]
          nlinarith [hsc_ge, abs_nonneg (a_end 0)]
        have hge1 : |a_end 1| ≤ |γ t 1| := by
          rw [hγ_eq, PiLp.smul_apply, smul_eq_mul, abs_mul,
            abs_of_nonneg (show 0 ≤ rad t * ‖a_end‖⁻¹ by linarith [hsc_ge])]
          nlinarith [hsc_ge, abs_nonneg (a_end 1)]
        exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three],
          by linarith [hmono _ _ hge0 hg0, hmono _ _ hge1 hg1]⟩
  have hγ_cpt : IsCompact (γ '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image hγ_cd.continuous
  obtain ⟨r_s, hrs0, hrs_sub⟩ := hγ_cpt.exists_thickening_subset_open hΩ_open (by rintro _ ⟨t, ht, rfl⟩; exact hγ_in_Ω t ht)
  let r_k : ℝ := r_s / 2
  let K_ang : Set (Euc 2) :=
    (fun p : Euc 2 × Euc 2 => p.1 + p.2) '' ((γ '' Set.Icc (0 : ℝ) 1) ×ˢ Metric.closedBall 0 r_k)
  have hKang_cpt : IsCompact K_ang :=
    (hγ_cpt.prod (isCompact_closedBall (0 : Euc 2) r_k)).image continuous_add
  have hKang_Ω : ∀ a ∈ K_ang, |a 0| < Real.pi ∧ |a 1| < Real.pi ∧
      (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 := by
    rintro _ ⟨⟨p, d⟩, ⟨hp, hd⟩, rfl⟩
    apply hrs_sub; rw [Metric.mem_thickening_iff]
    refine ⟨p, hp, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.mp hd).trans_lt (by dsimp only [r_k]; linarith)
  let ε_max : ℝ := r_k / (‖J‖ + 1)
  have hεmax0 : 0 < ε_max := div_pos (half_pos hrs0) (by positivity)
  refine ⟨K_ang, ε_max, hKang_cpt, hεmax0, hKang_Ω, ?_⟩
  intro ε R_1 R_2 hε0 hεle hR1 hR12
  let δ_u : ℝ := min (1 / 4 : ℝ) (R_1 / (4 * (R_2 - R_1)))
  have hδu0 : 0 < δ_u := lt_min (by norm_num) (by positivity)
  have hδu4 : δ_u ≤ 1 / 4 := min_le_left _ _
  let U : Set Euc4 :=
    {z : Euc4 | 1 - δ_u < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 + δ_u ∧
      ‖(euc4ToEuc2Prod z).2‖ < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let rFn : ℝ → ℝ := fun s => R_1 + (R_2 - R_1) * (2 * (s - 1))
  have hrFn_pos : ∀ z ∈ U, 0 < rFn ‖(euc4ToEuc2Prod z).1‖ := fun z hz => by
    have hle : δ_u ≤ R_1 / (4 * (R_2 - R_1)) := min_le_right _ _
    have h1 : 4 * (R_2 - R_1) * δ_u ≤ R_1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (R_2 - R_1))).mp hle; linarith
    dsimp only [rFn]; nlinarith [hz.1]
  have hrFn_cd : ContDiff ℝ ∞ rFn :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  let F : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let n := (euc4ToEuc2Prod z).2
    euc2ProdToEuc4 (γ (2 * (‖u‖ - 1)) + ε • J n, (rFn ‖u‖ * ‖u‖⁻¹) • u)
  have hF_cd : ContDiffOn ℝ ∞ F U := fun z hz => by
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1, hδu4]
    have hnorm : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4FstCLM x‖) z :=
      euc4FstCLM.contDiff.contDiffAt.norm ℝ (norm_ne_zero_iff.mp hu0.ne')
    have ha_at : ContDiffAt ℝ ∞ (fun x : Euc4 => γ (2 * (‖euc4FstCLM x‖ - 1)) + ε • J (euc4SndCLM x)) z :=
      (hγ_cd.contDiffAt.comp z (contDiffAt_const.mul (hnorm.sub contDiffAt_const))).add
        (ε • J.comp euc4SndCLM).contDiff.contDiffAt
    have hv_at : ContDiffAt ℝ ∞ (fun x : Euc4 => (rFn ‖euc4FstCLM x‖ * ‖euc4FstCLM x‖⁻¹) • euc4FstCLM x) z :=
      ((hrFn_cd.contDiffAt.comp z hnorm).mul (hnorm.inv hu0.ne')).smul euc4FstCLM.contDiff.contDiffAt
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (ha_at.prodMk hv_at)).contDiffWithinAt
  have hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ F z) := fun z hz => by
    set u0 := (euc4ToEuc2Prod z).1; set n0 := (euc4ToEuc2Prod z).2
    have hu0 : 0 < ‖u0‖ := by linarith [hz.1, hδu4]
    have hune : u0 ≠ 0 := norm_ne_zero_iff.mp hu0.ne'
    have hrad := sub24Prot_04F_radMap_deriv_bij hR12 u0 hune (hrFn_pos z hz)
    have hinj : Function.Injective (fderiv ℝ F z) := by
      rw [injective_iff_map_eq_zero]; intro dw hdw
      have hfdF := ((hF_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => z + s • dw) dw (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const dw).const_add z).congr_deriv (one_smul _ _)
      have hfdF0 : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • dw) := by
        simpa only [zero_smul, add_zero] using hfdF
      have hγ_l : HasDerivAt (fun s : ℝ => F (z + s • dw)) 0 (0 : ℝ) := by
        have h1 := hfdF0.comp_hasDerivAt (0 : ℝ) hline; rwa [show (fderiv ℝ F z) dw = 0 from hdw] at h1
      set du := euc4FstCLM dw; set dn := euc4SndCLM dw
      have hdu : du = 0 := by
        have hrad_d : DifferentiableAt ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) u0 := by
          have hnorm : ContDiffAt ℝ ∞ (fun y : Euc 2 => ‖y‖) u0 := contDiffAt_id.norm ℝ hune
          exact (((hrFn_cd.contDiffAt.comp u0 hnorm).mul (hnorm.inv hu0.ne')).smul
            contDiffAt_id).differentiableAt (by simp)
        have hrad_d0 : HasFDerivAt (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y)
            (fderiv ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) u0) (u0 + (0 : ℝ) • du) := by
          simpa only [zero_smul, add_zero] using hrad_d.hasFDerivAt
        have hl : HasDerivAt (fun s : ℝ => u0 + s • du) du (0 : ℝ) :=
          (((hasDerivAt_id (0 : ℝ)).smul_const du).const_add u0).congr_deriv (one_smul _ _)
        have h1 := hrad_d0.comp_hasDerivAt (0 : ℝ) hl
        have h2 : HasDerivAt (fun s : ℝ => (rFn ‖u0 + s • du‖ * ‖u0 + s • du‖⁻¹) • (u0 + s • du)) 0 (0 : ℝ) := by
          have h2' := (euc4SndCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_l).congr_deriv (map_zero euc4SndCLM)
          refine h2'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
          change _ = (euc4ToEuc2Prod (F (z + s • dw))).2
          have hadd : (euc4ToEuc2Prod (z + s • dw)).1 = u0 + s • du := by
            change euc4FstCLM (z + s • dw) = _; rw [map_add, map_smul]; rfl
          dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hadd]
        exact hrad.1 ((h1.unique h2).trans (map_zero _).symm)
      have hdn : dn = 0 := by
        have hnl : HasDerivAt (fun s : ℝ => n0 + s • dn) dn (0 : ℝ) :=
          (((hasDerivAt_id (0 : ℝ)).smul_const dn).const_add n0).congr_deriv (one_smul _ _)
        have h1 : HasDerivAt (fun s : ℝ => γ (2 * (‖u0‖ - 1)) + ε • J (n0 + s • dn)) (ε • J dn) 0 :=
          ((J.hasFDerivAt.comp_hasDerivAt 0 hnl).const_smul ε).const_add _
        have h2 : HasDerivAt (fun s : ℝ => γ (2 * (‖u0‖ - 1)) + ε • J (n0 + s • dn)) 0 0 := by
          have h2' := (euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 hγ_l).congr_deriv (map_zero euc4FstCLM)
          refine h2'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
          change _ = (euc4ToEuc2Prod (F (z + s • dw))).1
          have hus : (euc4ToEuc2Prod (z + s • dw)).1 = u0 := by
            change euc4FstCLM (z + s • dw) = _; rw [map_add, map_smul, show euc4FstCLM dw = 0 from hdu, smul_zero, add_zero]; rfl
          have hns : (euc4ToEuc2Prod (z + s • dw)).2 = n0 + s • dn := by
            change euc4SndCLM (z + s • dw) = _; rw [map_add, map_smul]; rfl
          dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hus, hns]
        exact hJ.1 ((smul_eq_zero.mp (h1.unique h2)).resolve_left hε0.ne' |>.trans (map_zero J).symm)
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod dw]
      have h0 : euc4ToEuc2Prod dw = (0, 0) := Prod.ext hdu hdn
      rw [h0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hF_inj : Set.InjOn F cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    set u₁ := (euc4ToEuc2Prod z₁).1; set n₁ := (euc4ToEuc2Prod z₁).2
    set u₂ := (euc4ToEuc2Prod z₂).1; set n₂ := (euc4ToEuc2Prod z₂).2
    have hprod := congrArg euc4ToEuc2Prod hEq
    dsimp only [F] at hprod; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hprod
    have h1 : γ (2 * (‖u₁‖ - 1)) + ε • J n₁ = γ (2 * (‖u₂‖ - 1)) + ε • J n₂ := congrArg Prod.fst hprod
    have h2 : (rFn ‖u₁‖ * ‖u₁‖⁻¹) • u₁ = (rFn ‖u₂‖ * ‖u₂‖⁻¹) • u₂ := congrArg Prod.snd hprod
    have hu₁0 : 0 < ‖u₁‖ := by linarith [hz₁.1]
    have hu₂0 : 0 < ‖u₂‖ := by linarith [hz₂.1]
    have hr₁0 : 0 < rFn ‖u₁‖ := by dsimp only [rFn]; nlinarith [hz₁.1]
    have hr₂0 : 0 < rFn ‖u₂‖ := by dsimp only [rFn]; nlinarith [hz₂.1]
    have hvn1 : ‖(rFn ‖u₁‖ * ‖u₁‖⁻¹) • u₁‖ = rFn ‖u₁‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr₁0.le (inv_nonneg.mpr hu₁0.le)),
        mul_assoc, inv_mul_cancel₀ hu₁0.ne', mul_one]
    have hvn2 : ‖(rFn ‖u₂‖ * ‖u₂‖⁻¹) • u₂‖ = rFn ‖u₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr₂0.le (inv_nonneg.mpr hu₂0.le)),
        mul_assoc, inv_mul_cancel₀ hu₂0.ne', mul_one]
    have hreq : rFn ‖u₁‖ = rFn ‖u₂‖ := by have := congrArg norm h2; rwa [hvn1, hvn2] at this
    have hun_eq : ‖u₁‖ = ‖u₂‖ := by dsimp only [rFn] at hreq; nlinarith
    have hu_eq : u₁ = u₂ := by
      rw [hreq, hun_eq] at h2
      exact smul_right_injective (Euc 2) (mul_ne_zero hr₂0.ne' (inv_ne_zero hu₂0.ne')) h2
    rw [hu_eq] at h1
    have hn_eq : n₁ = n₂ := hJ.1 (smul_right_injective (Euc 2) hε0.ne' (add_left_cancel h1))
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hn_eq)
  refine ⟨⟨U, F, hU_open, fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩,
    hF_cd.contMDiffOn, hF_bij, hF_inj⟩, ?_, ?_, ?_⟩
  · intro qp
    have hu1 : ‖qp.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp qp.2
    change F (euc2ProdToEuc4 (qp.1.1.1, qp.1.2.1)) = _
    dsimp only [F, rFn]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu1]
    simp only [sub_self, mul_zero, add_zero, inv_one, mul_one, hγ0]
  · intro qp
    have hu1 : ‖qp.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp qp.2
    have h32 : ‖(3 / 2 : ℝ) • qp.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), hu1, mul_one]
    change F (euc2ProdToEuc4 ((3 / 2 : ℝ) • qp.1.1.1, qp.1.2.1)) = _
    dsimp only [F, rFn]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h32,
      show 2 * ((3 / 2 : ℝ) - 1) = 1 by ring, hγ1, mul_one, add_sub_cancel, smul_smul,
      show R_2 * (3 / 2 : ℝ)⁻¹ * (3 / 2) = R_2 by ring]
  · intro z hz
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hr0 : 0 < rFn ‖(euc4ToEuc2Prod z).1‖ := by dsimp only [rFn]; nlinarith [hz.1]
    have hvn : ‖(euc4ToEuc2Prod (F z)).2‖ = rFn ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hr0.le (inv_nonneg.mpr hu0.le)), mul_assoc,
        inv_mul_cancel₀ hu0.ne', mul_one]
    refine ⟨?_, by rw [hvn]; dsimp only [rFn]; nlinarith [hz.1],
      by rw [hvn]; dsimp only [rFn]; nlinarith [hz.2.1],
      fun hzo => by rw [hvn]; dsimp only [rFn]; nlinarith [hzo.2.1]⟩
    dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨(γ (2 * (‖(euc4ToEuc2Prod z).1‖ - 1)), ε • J (euc4ToEuc2Prod z).2),
      ⟨⟨2 * (‖(euc4ToEuc2Prod z).1‖ - 1), ⟨by linarith [hz.1], by linarith [hz.2.1]⟩, rfl⟩, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hε0.le]
    have h1 := (J.le_opNorm (euc4ToEuc2Prod z).2).trans (mul_le_mul_of_nonneg_left hz.2.2 (norm_nonneg J))
    have h2 : ε * (‖J‖ + 1) ≤ r_k := (le_div_iff₀ (by positivity)).mp hεle
    nlinarith [mul_le_mul_of_nonneg_left h1 hε0.le]

end PunctureAvoidingSlide

#print axioms sub24Prot_04F_collarQInv_chordAngle_regular
#print axioms sub24Prot_04F_punctureAvoiding_angleSlide_euc4

end Poincare4DModern.Core
