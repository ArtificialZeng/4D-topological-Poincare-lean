/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04B1_TorusExteriorAngleSlide4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04C_ExitRimToSeamChord4D

/-!
# Frontier #3 Path Alpha — Module `Sub24Prot_04F1`: `#235` Exit-Rim Polar 90° Quarter-Turn & Shared 2D Frame Helpers
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04F1_ExitRimQuarterTurn4D`)

Compact, self-contained polar 90° quarter-turn bridging ANY `#235` (`ChildALead_08` / `SwBBPush_01`
/ `SwP1Wire_01`) horizontal exterior exit rim directly onto a vertical linear `sub24Prot_torAngleChart`
tube `(a_out + turnFrameCLM n, (R_v + r_turn) • u)`, strictly outside `modelPuncturedTorus4D` and
the Stage-1 puncture (`1/16 < ‖θ - e₀‖² + ‖φ - e₀‖²`), with `‖torusThickInvV (A.F z)‖ < R_v + r_turn`
on `cdx25B_openAnnulus`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Shared 2D Determinant, Radial Derivative & Frame Helpers -/

section SharedHelpers

lemma sub24Prot_04F_abs_le_norm (v : Euc 2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

/-- Exact 2×2 determinant formula on `Euc 2`. -/
lemma sub24Prot_04F_det_euc2 (L : Euc 2 →L[ℝ] Euc 2) :
    LinearMap.det L.toLinearMap =
      L (WithLp.toLp 2 ![(1 : ℝ), 0]) 0 * L (WithLp.toLp 2 ![0, 1]) 1 -
      L (WithLp.toLp 2 ![0, 1]) 0 * L (WithLp.toLp 2 ![1, 0]) 1 := by
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  have h0 : B 0 = WithLp.toLp 2 ![(1 : ℝ), 0] := by
    ext i; fin_cases i <;> simp [B, EuclideanSpace.basisFun_apply]
  have h1 : B 1 = WithLp.toLp 2 ![(0 : ℝ), 1] := by
    ext i; fin_cases i <;> simp [B, EuclideanSpace.basisFun_apply]
  have hr (v : Euc 2) (i : Fin 2) : B.repr v i = v i := by simp [B, EuclideanSpace.basisFun_repr]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, h0, h1, hr]

lemma sub24Prot_04F_det_tgReflX2D (b : Bool) :
    LinearMap.det (tgReflX2D b).toLinearMap = if b then 1 else -1 := by
  rw [sub24Prot_04F_det_euc2]; cases b <;> simp [tgReflX2D]

lemma sub24Prot_04F_det_tgReflY2D (b : Bool) :
    LinearMap.det (tgReflY2D b).toLinearMap = if b then 1 else -1 := by
  rw [sub24Prot_04F_det_euc2]; cases b <;> simp [tgReflY2D]

/-- Deterministic orientation-matching `flipW` bit for `Sub24Prot_04D` determined solely by
`(isB, s₂_in, b_q)` (independent of `a_exit` and `δ_out`). -/
def sub24Prot_04F_matchFlipW (isB : Bool) (s₂_in : ℝ) (b_q : Bool) : Bool :=
  (!b_q) == (isB == decide (0 ≤ s₂_in))

/-- Diagonal/anti-diagonal 2D tangent frame produced at `s = 3/2` of the polar quarter-turn. -/
def sub24Prot_04F_turnFrameCLM (isB : Bool) (q δ sgn : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      if isB then
        if i = 0 then (-sgn * δ) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ)
        else q • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)
      else
        if i = 0 then q • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)
        else (-sgn * δ) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ))

lemma sub24Prot_04F_turnFrameCLM_apply (isB : Bool) (q δ sgn : ℝ) (n : Euc 2) :
    sub24Prot_04F_turnFrameCLM isB q δ sgn n =
      if isB then WithLp.toLp 2 ![-sgn * δ * n 1, q * n 0]
      else WithLp.toLp 2 ![q * n 0, -sgn * δ * n 1] := by
  cases isB <;> (ext i; fin_cases i <;> simp [sub24Prot_04F_turnFrameCLM, mul_assoc])

lemma sub24Prot_04F_turnFrameCLM_det (isB : Bool) (q δ sgn : ℝ) :
    LinearMap.det (sub24Prot_04F_turnFrameCLM isB q δ sgn).toLinearMap =
      if isB then sgn * q * δ else -(sgn * q * δ) := by
  rw [sub24Prot_04F_det_euc2]
  cases isB <;> simp [sub24Prot_04F_turnFrameCLM_apply] <;> ring

lemma sub24Prot_04F_turnFrameCLM_bij (isB : Bool) {q δ sgn : ℝ}
    (hq : q ≠ 0) (hδ : δ ≠ 0) (hsgn : sgn ≠ 0) :
    Function.Bijective (sub24Prot_04F_turnFrameCLM isB q δ sgn) := by
  have hinj : Function.Injective (sub24Prot_04F_turnFrameCLM isB q δ sgn) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    rw [sub24Prot_04F_turnFrameCLM_apply] at hv
    have h0 := congrArg (fun x : Euc 2 => x 0) hv
    have h1 := congrArg (fun x : Euc 2 => x 1) hv
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left hq
      · exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (neg_ne_zero.mpr hsgn) hδ)
    · simp only [↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.zero_apply] at h0 h1
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h1).resolve_left hq
      · exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (neg_ne_zero.mpr hsgn) hδ)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma sub24Prot_04F_turnUnitCLM_norm (isB : Bool) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (n : Euc 2) :
    ‖sub24Prot_04F_turnFrameCLM isB 1 1 sgn n‖ = ‖n‖ := by
  have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsq : ‖sub24Prot_04F_turnFrameCLM isB 1 1 sgn n‖ ^ 2 = ‖n‖ ^ 2 := by
    rw [sub24Prot_04F_turnFrameCLM_apply]
    cases isB <;> simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] <;> nlinarith [hs2]
  nlinarith only [hsq, norm_nonneg (sub24Prot_04F_turnFrameCLM isB 1 1 sgn n), norm_nonneg n]

/-- Bijective radial derivative for linear radius interpolation `rFn s = R_1 + (R_2 - R_1) * (2 * (s - 1))`. -/
lemma sub24Prot_04F_radMap_deriv_bij {R_1 R_2 : ℝ} (hR12 : R_1 < R_2) :
    let rFn : ℝ → ℝ := fun s => R_1 + (R_2 - R_1) * (2 * (s - 1))
    ∀ x : Euc 2, x ≠ 0 → 0 < rFn ‖x‖ →
      Function.Bijective (fderiv ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) x) := by
  intro rFn x hxne hr0
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hxne
  have hd_r : HasDerivAt rFn (2 * (R_2 - R_1)) ‖x‖ :=
    ((((hasDerivAt_id ‖x‖).sub_const 1).const_mul 2).const_mul (R_2 - R_1) |>.const_add R_1).congr_deriv (by ring)
  have hd_h : HasDerivAt (fun s : ℝ => rFn s * s⁻¹)
      ((2 * (R_2 - R_1) * ‖x‖ - rFn ‖x‖) / ‖x‖ ^ 2) ‖x‖ :=
    (hd_r.mul (hasDerivAt_inv hx0.ne')).congr_deriv (by field_simp [hx0.ne']; ring)
  have hd_norm : HasFDerivAt (fun y : Euc 2 => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have hsq : HasFDerivAt (fun y : Euc 2 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      convert (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x) using 1
      · funext y; exact (real_inner_self_eq_norm_sq y).symm
      · ext w; simp [fderivInnerCLM_apply, real_inner_comm]; ring
    have hsqrt := (Real.hasDerivAt_sqrt (sq_pos_of_pos hx0).ne').comp_hasFDerivAt x hsq
    have heq : (Real.sqrt ∘ fun y : Euc 2 => ‖y‖ ^ 2) = fun y : Euc 2 => ‖y‖ :=
      funext fun y => Real.sqrt_sq (norm_nonneg y)
    rw [heq, Real.sqrt_sq hx0.le] at hsqrt
    convert hsqrt using 1; ext w; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp [hx0.ne']
  have hd_map := (hd_h.comp_hasFDerivAt x hd_norm).smul (hasFDerivAt_id x)
  have hinj : Function.Injective (fderiv ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) x) := by
    have hd_map' : HasFDerivAt (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) _ x :=
      hd_map.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    rw [hd_map'.fderiv, injective_iff_map_eq_zero]
    intro w hw
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, Function.comp_apply, id_eq] at hw
    have hinn : ⟪x, ((rFn ‖x‖ * ‖x‖⁻¹) • w +
        (((2 * (R_2 - R_1) * ‖x‖ - rFn ‖x‖) / ‖x‖ ^ 2) * (‖x‖⁻¹ * ⟪x, w⟫)) • x)⟫ = 0 := by
      rw [hw, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinn
    have hsimp : rFn ‖x‖ * ‖x‖⁻¹ * ⟪x, w⟫ +
        (2 * (R_2 - R_1) * ‖x‖ - rFn ‖x‖) / ‖x‖ ^ 2 * (‖x‖⁻¹ * ⟪x, w⟫) * ‖x‖ ^ 2 =
        2 * (R_2 - R_1) * ⟪x, w⟫ := by field_simp [hx0.ne']; ring
    rw [hsimp] at hinn
    have hxw : ⟪x, w⟫ = 0 := (mul_eq_zero.mp hinn).resolve_left (by linarith)
    rw [hxw, mul_zero, mul_zero, zero_smul, add_zero] at hw
    exact (smul_eq_zero.mp hw).resolve_left (mul_ne_zero hr0.ne' (inv_ne_zero hx0.ne'))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma sub24Prot_04F_unit_exists_rotAngle2D {u : Euc 2} (hu : ‖u‖ = 1) :
    ∃ α : ℝ, rotAngle2D α torusBaseE0 = u := by
  have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hu0_le : |u 0| ≤ 1 := (sub24Prot_04F_abs_le_norm u 0).trans_eq hu
  let α : ℝ := if 0 ≤ u 1 then Real.arccos (u 0) else -Real.arccos (u 0)
  refine ⟨α, ?_⟩
  rw [sub24Prot_rotAngle2D_e0_eq]
  have hcos : Real.cos α = u 0 := by
    dsimp only [α]; split_ifs
    · exact Real.cos_arccos (abs_le.mp hu0_le).1 (abs_le.mp hu0_le).2
    · rw [Real.cos_neg]; exact Real.cos_arccos (abs_le.mp hu0_le).1 (abs_le.mp hu0_le).2
  have hsin : Real.sin α = u 1 := by
    have hsr : Real.sin (Real.arccos (u 0)) = |u 1| := by
      rw [Real.sin_arccos, show 1 - (u 0) ^ 2 = (u 1) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    dsimp only [α]; split_ifs with h
    · rw [hsr, abs_of_nonneg h]
    · push Not at h; rw [Real.sin_neg, hsr, abs_of_neg h, neg_neg]
  ext i; fin_cases i <;> simp [hcos, hsin]

private lemma sub24Prot_04F_rot_inj_small {u : Euc 2} (hu : ‖u‖ = 1) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hEq : rotAngle2D a u = rotAngle2D b u) : a = b := by
  have hcomp : ∀ s t : ℝ, rotAngle2D s (rotAngle2D t u) = rotAngle2D (s + t) u := fun s t => by
    ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring
  have hsub : rotAngle2D (a - b) u = u := by
    have h := congrArg (rotAngle2D (-b)) hEq
    rw [hcomp, hcomp, neg_add_cancel] at h
    have h0 : rotAngle2D 0 u = u := by ext i; fin_cases i <;> simp [rotAngle2D]
    rw [h0, neg_add_eq_sub] at h; exact h
  have hcos : Real.cos (a - b) = 1 := by
    have h1 := congrArg (fun v : Euc 2 => ⟪u, v⟫) hsub
    have h2 : ⟪u, rotAngle2D (a - b) u⟫ = Real.cos (a - b) * ‖u‖ ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Fin.sum_univ_two, rotAngle2D, Real.norm_eq_abs, sq_abs]; ring
    rw [h2, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at h1; exact h1
  have hab : |a - b| < 2 * Real.pi := by
    have ha' := abs_le.mp ha; have hb' := abs_le.mp hb
    exact abs_lt.mpr ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  rw [Real.cos_eq_one_iff] at hcos
  rcases hcos with ⟨k, hk⟩
  have hkl : |(k : ℝ)| < 1 := by
    rw [← hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hab
    nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by have h1 := abs_lt.mp (by exact_mod_cast hkl : |k| < 1); omega
  subst hk0; linarith [show a - b = 0 by simpa using hk.symm]

private lemma sub24Prot_04F_anti_norm_sq_gt (φ : ℝ) (hφ : |φ| < Real.pi / 2) :
    (1 / 16 : ℝ) < ‖rotAngle2D φ torusAntiE0 - torusBaseE0‖ ^ 2 := by
  have hsq : ‖rotAngle2D φ torusAntiE0 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos φ := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero,
      Real.norm_eq_abs, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq φ; nlinarith
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ)
  linarith

private lemma sub24Prot_04F_rot_deriv_zero {u₀ : Euc 2} (hu₀ : ‖u₀‖ = 1) {α : ℝ → ℝ} {dα : ℝ}
    (hα : HasDerivAt α dα 0) (hrot : HasDerivAt (fun s => rotAngle2D (α s) u₀) (0 : Euc 2) 0) :
    dα = 0 := by
  have h0_c : HasDerivAt (fun s => Real.cos (α s) * u₀ 0 - Real.sin (α s) * u₀ 1)
      ((-Real.sin (α 0) * dα) * u₀ 0 - (Real.cos (α 0) * dα) * u₀ 1) 0 :=
    (hα.cos.mul_const (u₀ 0)).sub (hα.sin.mul_const (u₀ 1))
  have h1_c : HasDerivAt (fun s => Real.sin (α s) * u₀ 0 + Real.cos (α s) * u₀ 1)
      ((Real.cos (α 0) * dα) * u₀ 0 + (-Real.sin (α 0) * dα) * u₀ 1) 0 :=
    (hα.sin.mul_const (u₀ 0)).add (hα.cos.mul_const (u₀ 1))
  have hz0 := ((EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hrot).congr_deriv (map_zero _)
  have hz1 := ((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hrot).congr_deriv (map_zero _)
  have heq0 : (-Real.sin (α 0) * dα) * u₀ 0 - (Real.cos (α 0) * dα) * u₀ 1 = 0 :=
    h0_c.unique (hz0.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
  have heq1 : (Real.cos (α 0) * dα) * u₀ 0 + (-Real.sin (α 0) * dα) * u₀ 1 = 0 :=
    h1_c.unique (hz1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
  have hsq_u : (u₀ 0) ^ 2 + (u₀ 1) ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq u₀; rw [hu₀, one_pow, Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hcs := Real.cos_sq_add_sin_sq (α 0)
  have hsum : dα ^ 2 * ((u₀ 0) ^ 2 + (u₀ 1) ^ 2) * (Real.cos (α 0) ^ 2 + Real.sin (α 0) ^ 2) =
      ((-Real.sin (α 0) * dα) * u₀ 0 - (Real.cos (α 0) * dα) * u₀ 1) ^ 2 +
      ((Real.cos (α 0) * dα) * u₀ 0 + (-Real.sin (α 0) * dα) * u₀ 1) ^ 2 := by ring
  rw [hsq_u, hcs, heq0, heq1] at hsum; nlinarith

private lemma sub24Prot_04F_torusThickMap_contDiff :
    ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => torusThickMap p.1.1 p.1.2 p.2) := by
  have hp0 : ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => p.1.1 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.comp (contDiff_fst.comp contDiff_fst)
  have hp1 : ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => p.1.1 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.comp (contDiff_fst.comp contDiff_fst)
  have hq0 : ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => p.1.2 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.comp (contDiff_snd.comp contDiff_fst)
  have hq1 : ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => p.1.2 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.comp (contDiff_snd.comp contDiff_fst)
  have hv0 : ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => p.2 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hv1 : ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => p.2 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have h0 : ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 =>
      (EuclideanSpace.equiv (Fin 4) ℝ).symm
        ![(1 + (1 / 4 : ℝ) * p.2 0) * p.1.1 0, (1 + (1 / 4 : ℝ) * p.2 0) * p.1.1 1,
          (1 + (1 / 4 : ℝ) * p.2 1) * p.1.2 0, (1 + (1 / 4 : ℝ) * p.2 1) * p.1.2 1]) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (contDiff_const.add (contDiff_const.mul hv0)).mul hp0
      · exact (contDiff_const.add (contDiff_const.mul hv0)).mul hp1
      · exact (contDiff_const.add (contDiff_const.mul hv1)).mul hq0
      · exact (contDiff_const.add (contDiff_const.mul hv1)).mul hq1)
  convert h0 using 1; funext p; ext i; fin_cases i <;> rfl

end SharedHelpers

/-! ## Section 2: Polar 90° Quarter-Turn (`#235` Exit Rim → Linear Vertical `sub24Prot_torAngleChart`) -/

section PolarQuarterTurn

/-- **Polar 90° Quarter-Turn (`sub24Prot_04F_exitRim_quarterTurn_to_verticalAngle`)**:
Turns ANY `#235` (`ChildALead_08` / `SwBBPush_01` / `SwP1Wire_01`) horizontal exterior exit rim
(both A-partner `isB = false` and B-partner `isB = true`) through a 90° polar bend onto an exact
linear vertical `sub24Prot_torAngleChart` tube `(a_out + turnFrameCLM n, (R_v + r_turn) • u)`. -/
theorem sub24Prot_04F_exitRim_quarterTurn_to_verticalAngle
    (isB : Bool) {R_v r_turn q δ s₂_in α_p : ℝ}
    (hRv_lo : 1 < R_v) (hr_pos : 0 < r_turn)
    (hRv_hi : R_v + r_turn < 9 / 8)
    (hq0 : 0 < q) (hq_le : q ≤ 1 / 16)
    (hδ0 : 0 < δ) (hδ_r : δ ≤ r_turn / 2) (hδ_Rv : δ < R_v - 1)
    (hs_in : |s₂_in| ≤ 3 / 4) (hα_p : |α_p| < Real.pi - 1 / 8) :
    let sgn : ℝ := if 0 ≤ s₂_in then 1 else -1
    let φ_out : ℝ := if 0 ≤ s₂_in then s₂_in + r_turn - Real.pi else s₂_in - r_turn + Real.pi
    let a_out : Euc 2 := if isB then WithLp.toLp 2 ![φ_out, α_p] else WithLp.toLp 2 ![α_p, φ_out]
    let L_out : Euc 2 →L[ℝ] Euc 2 := sub24Prot_04F_turnFrameCLM isB q δ sgn
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ qp : attachingRegion,
        A.F (handleToEuc4 qp.1) =
          if isB then
            torusThickMap (rotAngle2D s₂_in torusAntiE0)
              (rotAngle2D (q * qp.1.2.1 0) (rotAngle2D α_p torusBaseE0))
              ((R_v + δ * qp.1.2.1 1) • qp.1.1.1)
          else
            torusThickMap (rotAngle2D (q * qp.1.2.1 0) (rotAngle2D α_p torusBaseE0))
              (rotAngle2D s₂_in torusAntiE0)
              ((R_v + δ * qp.1.2.1 1) • qp.1.1.1)) ∧
      (∀ qp : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • qp.1.1.1, qp.1.2.1)) =
          sub24Prot_torAngleChart
            (euc2ProdToEuc4 (a_out + L_out qp.1.2.1, (R_v + r_turn) • qp.1.1.1))) ∧
      (|a_out 0| < Real.pi ∧ |a_out 1| < Real.pi ∧ 2 ≤ ‖a_out‖) ∧
      Disjoint (A.F '' cdx25B_annulus) modelPuncturedTorus4D ∧
      (∀ z ∈ cdx25B_annulus,
        A.F z ∈ torusThickOpenDom ∧
        R_v - δ ≤ ‖torusThickInvV (A.F z)‖ ∧
        ‖torusThickInvV (A.F z)‖ ≤ R_v + r_turn ∧
        (z ∈ cdx25B_openAnnulus → ‖torusThickInvV (A.F z)‖ < R_v + r_turn) ∧
        (1 / 16 : ℝ) < ‖torusThickInvTheta (A.F z) - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi (A.F z) - torusBaseE0‖ ^ 2) ∧
      (s₂_in ≠ 0 → ∃ K_qt : Set (Euc 2), IsCompact K_qt ∧
        (∀ a ∈ K_qt, |a 0| < Real.pi ∧ |a 1| < Real.pi ∧
          (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
            ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2) ∧
        ∀ z ∈ cdx25B_annulus, ∃ a ∈ K_qt,
          A.F z = sub24Prot_torAngleChart (euc2ProdToEuc4 (a, torusThickInvV (A.F z)))) := by
  intro sgn φ_out a_out L_out
  have hsgn_cases : sgn = 1 ∨ sgn = -1 := by dsimp only [sgn]; split_ifs <;> simp
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn_cases with h | h <;> rw [h] <;> norm_num
  have hsgn_abs : |sgn| = 1 := by rcases hsgn_cases with h | h <;> rw [h] <;> norm_num
  have hθp_norm : ‖rotAngle2D α_p torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hanti_norm : ‖torusAntiE0‖ = 1 := by
    have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0]
    nlinarith only [hsq, norm_nonneg torusAntiE0]
  let U : Set Euc4 :=
    {z : Euc4 | 15 / 16 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 25 / 16 ∧
      ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hU_sub : cdx25B_annulus ⊆ U := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  let τFn : ℝ → ℝ := fun r => Real.pi * (r - 1)
  let ρFn : ℝ → ℝ := fun y => r_turn - δ * y
  let φFn : ℝ → ℝ → ℝ := fun r y => s₂_in + sgn * ρFn y * Real.sin (τFn r)
  let RFn : ℝ → ℝ → ℝ := fun r y => (R_v + r_turn) - ρFn y * Real.cos (τFn r)
  let θMap : Euc4 → Euc 2 := fun z => rotAngle2D (q * (euc4ToEuc2Prod z).2 0) (rotAngle2D α_p torusBaseE0)
  let φMap : Euc4 → Euc 2 := fun z => rotAngle2D (φFn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1)) torusAntiE0
  let vMap : Euc4 → Euc 2 := fun z =>
    (RFn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1) * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1
  let F : Euc4 → Euc4 := fun z =>
    if isB then torusThickMap (φMap z) (θMap z) (vMap z)
    else torusThickMap (θMap z) (φMap z) (vMap z)
  have hU_bounds : ∀ z ∈ U,
      0 < ρFn ((euc4ToEuc2Prod z).2 1) ∧ ρFn ((euc4ToEuc2Prod z).2 1) < (13 / 8 : ℝ) * r_turn ∧
      |φFn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1)| < 1 ∧
      0 < RFn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1) ∧
      RFn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1) < 2 := fun z hz => by
    have hn1' := abs_lt.mp ((sub24Prot_04F_abs_le_norm (euc4ToEuc2Prod z).2 1).trans_lt hz.2.2)
    have hρ_lo : (3 / 8 : ℝ) * r_turn < ρFn ((euc4ToEuc2Prod z).2 1) := by dsimp only [ρFn]; nlinarith
    have hρ_hi : ρFn ((euc4ToEuc2Prod z).2 1) < (13 / 8 : ℝ) * r_turn := by dsimp only [ρFn]; nlinarith
    have hρ0 : 0 < ρFn ((euc4ToEuc2Prod z).2 1) := by linarith
    have hφ_lt : |φFn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1)| < 1 := by
      dsimp only [φFn]
      have h1 : |sgn * ρFn ((euc4ToEuc2Prod z).2 1) * Real.sin (τFn ‖(euc4ToEuc2Prod z).1‖)| ≤
          ρFn ((euc4ToEuc2Prod z).2 1) := by
        rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hρ0]
        nlinarith [Real.abs_sin_le_one (τFn ‖(euc4ToEuc2Prod z).1‖)]
      have h2 := abs_add_le s₂_in (sgn * ρFn ((euc4ToEuc2Prod z).2 1) * Real.sin (τFn ‖(euc4ToEuc2Prod z).1‖))
      linarith
    have hR_lo : 0 < RFn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1) := by
      dsimp only [RFn]; nlinarith [Real.cos_le_one (τFn ‖(euc4ToEuc2Prod z).1‖)]
    have hR_hi : RFn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1) < 2 := by
      dsimp only [RFn]; nlinarith [Real.neg_one_le_cos (τFn ‖(euc4ToEuc2Prod z).1‖)]
    exact ⟨hρ0, hρ_hi, hφ_lt, hR_lo, hR_hi⟩
  -- Unified left-inverse helper on `U` (eliminates repeated `torusThickInv_leftInverse_open` proofs!):
  have hF_inv : ∀ z ∈ U,
      torusThickInvTheta (F z) = (if isB then φMap z else θMap z) ∧
      torusThickInvPhi (F z) = (if isB then θMap z else φMap z) ∧
      torusThickInvV (F z) = vMap z ∧
      F z ∈ torusThickOpenDom ∧
      ‖vMap z‖ = RFn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1) := fun z hz => by
    obtain ⟨_, _, _, hR0, hR2⟩ := hU_bounds z hz
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hvn : ‖vMap z‖ = RFn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1) := by
      dsimp only [vMap]; rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hR0.le (inv_nonneg.mpr hu0.le)),
        mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]
    have hv0 : |vMap z 0| < 2 := (sub24Prot_04F_abs_le_norm (vMap z) 0).trans_lt (by rw [hvn]; exact hR2)
    have hv1 : |vMap z 1| < 2 := (sub24Prot_04F_abs_le_norm (vMap z) 1).trans_lt (by rw [hvn]; exact hR2)
    have hθ1 : ‖θMap z‖ = 1 := by dsimp only [θMap]; rw [norm_rotAngle2D, hθp_norm]
    have hφ1 : ‖φMap z‖ = 1 := by dsimp only [φMap]; rw [norm_rotAngle2D, hanti_norm]
    dsimp only [F]
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hl := torusThickInv_leftInverse_open hθ1 hφ1 hv0 hv1
      exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2, hvn⟩
    · simp only [↓reduceIte]
      have hl := torusThickInv_leftInverse_open hφ1 hθ1 hv0 hv1
      exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2, hvn⟩
  have hF_cd : ContDiffOn ℝ ∞ F U := fun z hz => by
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hnorm : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4FstCLM x‖) z :=
      euc4FstCLM.contDiff.contDiffAt.norm ℝ (norm_ne_zero_iff.mp hu0.ne')
    have hn0_at : ContDiffAt ℝ ∞ (fun x : Euc4 => (euc4SndCLM x) 0) z :=
      (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.contDiffAt.comp z euc4SndCLM.contDiff.contDiffAt
    have hn1_at : ContDiffAt ℝ ∞ (fun x : Euc4 => (euc4SndCLM x) 1) z :=
      (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.contDiffAt.comp z euc4SndCLM.contDiff.contDiffAt
    have hτ_at : ContDiffAt ℝ ∞ (fun x : Euc4 => τFn ‖euc4FstCLM x‖) z :=
      contDiffAt_const.mul (hnorm.sub contDiffAt_const)
    have hρ_at : ContDiffAt ℝ ∞ (fun x : Euc4 => ρFn ((euc4SndCLM x) 1)) z :=
      contDiffAt_const.sub (contDiffAt_const.mul hn1_at)
    have hφs_at : ContDiffAt ℝ ∞ (fun x : Euc4 => φFn ‖euc4FstCLM x‖ ((euc4SndCLM x) 1)) z :=
      contDiffAt_const.add ((contDiffAt_const.mul hρ_at).mul (Real.contDiff_sin.contDiffAt.comp z hτ_at))
    have hRs_at : ContDiffAt ℝ ∞ (fun x : Euc4 => RFn ‖euc4FstCLM x‖ ((euc4SndCLM x) 1)) z :=
      contDiffAt_const.sub (hρ_at.mul (Real.contDiff_cos.contDiffAt.comp z hτ_at))
    have hrot_cd : ∀ (u₀ : Euc 2) (α : Euc4 → ℝ), ContDiffAt ℝ ∞ α z →
        ContDiffAt ℝ ∞ (fun x : Euc4 => rotAngle2D (α x) u₀) z := fun u₀ α hα => by
      have hpi : ContDiffAt ℝ ∞ (fun x : Euc4 => (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![Real.cos (α x) * u₀ 0 - Real.sin (α x) * u₀ 1,
            Real.sin (α x) * u₀ 0 + Real.cos (α x) * u₀ 1]) z :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
          (contDiffAt_pi.mpr fun i => by
            fin_cases i
            · exact ((Real.contDiff_cos.contDiffAt.comp z hα).mul contDiffAt_const).sub
                ((Real.contDiff_sin.contDiffAt.comp z hα).mul contDiffAt_const)
            · exact ((Real.contDiff_sin.contDiffAt.comp z hα).mul contDiffAt_const).add
                ((Real.contDiff_cos.contDiffAt.comp z hα).mul contDiffAt_const))
      exact hpi.congr_of_eventuallyEq (Eventually.of_forall fun x => by ext i; fin_cases i <;> rfl)
    have hθ_at : ContDiffAt ℝ ∞ θMap z := hrot_cd (rotAngle2D α_p torusBaseE0) _ (contDiffAt_const.mul hn0_at)
    have hφ_at : ContDiffAt ℝ ∞ φMap z := hrot_cd torusAntiE0 _ hφs_at
    have hv_at : ContDiffAt ℝ ∞ vMap z :=
      (hRs_at.mul (hnorm.inv hu0.ne')).smul euc4FstCLM.contDiff.contDiffAt
    have hcd_z : ContDiffAt ℝ ∞ F z := by
      dsimp only [F]; cases isB
      · exact sub24Prot_04F_torusThickMap_contDiff.contDiffAt.comp z ((hθ_at.prodMk hφ_at).prodMk hv_at)
      · exact sub24Prot_04F_torusThickMap_contDiff.contDiffAt.comp z ((hφ_at.prodMk hθ_at).prodMk hv_at)
    exact hcd_z.contDiffWithinAt
  have hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ F z) := fun z hz => by
    let torusThickInv : Euc4 → Euc 2 × Euc 2 × Euc 2 :=
      fun x => (torusThickInvTheta x, torusThickInvPhi x, torusThickInvV x)
    have hInv_cd : ContDiffOn ℝ ∞ torusThickInv torusThickOpenDom := contDiffOn_torusThickInv
    set u0 := (euc4ToEuc2Prod z).1; set n0 := (euc4ToEuc2Prod z).2
    have hu0 : 0 < ‖u0‖ := by linarith [hz.1]
    obtain ⟨hρ0, _, _, hR0, _⟩ := hU_bounds z hz
    have hinj : Function.Injective (fderiv ℝ F z) := by
      rw [injective_iff_map_eq_zero]; intro dw hdw
      have hfdF := ((hF_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => z + s • dw) dw (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const dw).const_add z).congr_deriv (one_smul _ _)
      have hfdF0 : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • dw) := by
        simpa only [zero_smul, add_zero] using hfdF
      have hγ : HasDerivAt (fun s : ℝ => F (z + s • dw)) (0 : Euc4) (0 : ℝ) := by
        have h1 := hfdF0.comp_hasDerivAt (0 : ℝ) hline
        rwa [show (fderiv ℝ F z) dw = 0 from hdw] at h1
      have hInv_d : HasFDerivAt torusThickInv (fderiv ℝ torusThickInv (F z)) (F (z + (0 : ℝ) • dw)) := by
        simpa only [zero_smul, add_zero] using
          ((hInv_cd.contDiffAt (isOpen_torusThickOpenDom.mem_nhds (hF_inv z hz).2.2.2.1)).differentiableAt
            (by simp)).hasFDerivAt
      have hγ_inv : HasDerivAt (fun s : ℝ => torusThickInv (F (z + s • dw))) (0 : Euc 2 × Euc 2 × Euc 2) (0 : ℝ) :=
        (hInv_d.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv (map_zero _)
      set du := euc4FstCLM dw; set dn := euc4SndCLM dw
      have hevU : ∀ᶠ s in 𝓝 (0 : ℝ), z + s • dw ∈ U :=
        hline.continuousAt.preimage_mem_nhds (by simpa only [zero_smul, add_zero] using hU_open.mem_nhds hz)
      have h1s : ∀ s : ℝ, (euc4ToEuc2Prod (z + s • dw)).1 = u0 + s • du := fun s => by
        change euc4FstCLM (z + s • dw) = _; rw [map_add, map_smul]; rfl
      have h2s : ∀ s : ℝ, (euc4ToEuc2Prod (z + s • dw)).2 = n0 + s • dn := fun s => by
        change euc4SndCLM (z + s • dw) = _; rw [map_add, map_smul]; rfl
      have h_fst : HasDerivAt (fun s : ℝ => torusThickInvTheta (F (z + s • dw))) (0 : Euc 2) 0 :=
        ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2 × Euc 2)).hasFDerivAt.comp_hasDerivAt 0 hγ_inv).congr_deriv (map_zero _)
      have h_snd : HasDerivAt (fun s : ℝ => torusThickInvPhi (F (z + s • dw))) (0 : Euc 2) 0 :=
        (((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp
          (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2 × Euc 2))).hasFDerivAt.comp_hasDerivAt 0 hγ_inv).congr_deriv (map_zero _)
      have h_v : HasDerivAt (fun s : ℝ => torusThickInvV (F (z + s • dw))) (0 : Euc 2) 0 :=
        (((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
          (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2 × Euc 2))).hasFDerivAt.comp_hasDerivAt 0 hγ_inv).congr_deriv (map_zero _)
      have hθ_d0 : HasDerivAt (fun s : ℝ => rotAngle2D (q * (n0 + s • dn) 0) (rotAngle2D α_p torusBaseE0)) (0 : Euc 2) 0 := by
        cases isB
        · exact h_fst.congr_of_eventuallyEq (hevU.mono fun s hs => by
            have h := (hF_inv _ hs).1; simp only [Bool.false_eq_true, ↓reduceIte] at h
            dsimp only [θMap] at h; rw [h2s s] at h; exact h.symm)
        · exact h_snd.congr_of_eventuallyEq (hevU.mono fun s hs => by
            have h := (hF_inv _ hs).2.1; simp only [↓reduceIte] at h
            dsimp only [θMap] at h; rw [h2s s] at h; exact h.symm)
      have hφ_d0 : HasDerivAt (fun s : ℝ => rotAngle2D (φFn ‖u0 + s • du‖ ((n0 + s • dn) 1)) torusAntiE0) (0 : Euc 2) 0 := by
        cases isB
        · exact h_snd.congr_of_eventuallyEq (hevU.mono fun s hs => by
            have h := (hF_inv _ hs).2.1; simp only [Bool.false_eq_true, ↓reduceIte] at h
            dsimp only [φMap] at h; rw [h1s s, h2s s] at h; exact h.symm)
        · exact h_fst.congr_of_eventuallyEq (hevU.mono fun s hs => by
            have h := (hF_inv _ hs).1; simp only [↓reduceIte] at h
            dsimp only [φMap] at h; rw [h1s s, h2s s] at h; exact h.symm)
      have hv_d0 : HasDerivAt (fun s : ℝ => (RFn ‖u0 + s • du‖ ((n0 + s • dn) 1) * ‖u0 + s • du‖⁻¹) • (u0 + s • du)) (0 : Euc 2) 0 :=
        h_v.congr_of_eventuallyEq (hevU.mono fun s hs => by
          have h := (hF_inv _ hs).2.2.1; dsimp only [vMap] at h; rw [h1s s, h2s s] at h; exact h.symm)
      have hdn0 : dn 0 = 0 := by
        have hlin : HasDerivAt (fun s : ℝ => q * (n0 0 + s * dn 0)) (q * dn 0) 0 :=
          ((((hasDerivAt_id 0).mul_const (dn 0)).const_add (n0 0)).const_mul q).congr_deriv (by ring)
        exact (mul_eq_zero.mp (sub24Prot_04F_rot_deriv_zero hθp_norm hlin hθ_d0)).resolve_left hq0.ne'
      set dnorm : ℝ := ⟪u0, du⟫ / ‖u0‖
      have hnorm_d : HasDerivAt (fun s : ℝ => ‖u0 + s • du‖) dnorm 0 := by
        have hul : HasDerivAt (fun s : ℝ => u0 + s • du) du 0 :=
          (((hasDerivAt_id 0).smul_const du).const_add u0).congr_deriv (one_smul _ _)
        have hsq : HasDerivAt (fun s : ℝ => ‖u0 + s • du‖ ^ 2) (2 * ⟪u0, du⟫) 0 := by
          have h1 : HasDerivAt (fun s : ℝ => ⟪u0 + s • du, u0 + s • du⟫) (2 * ⟪u0, du⟫) 0 :=
            (hul.inner ℝ hul).congr_deriv (by simp only [zero_smul, add_zero, real_inner_comm]; ring)
          exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => (real_inner_self_eq_norm_sq _).symm)
        have h2 := (Real.hasDerivAt_sqrt (by simpa only [zero_smul, add_zero] using (sq_pos_of_pos hu0).ne')).comp 0 hsq
        have h3 : (1 / (2 * Real.sqrt (‖u0 + (0 : ℝ) • du‖ ^ 2))) * (2 * ⟪u0, du⟫) = dnorm := by
          simp only [zero_smul, add_zero, Real.sqrt_sq hu0.le, dnorm]; field_simp [hu0.ne']
        exact (h2.congr_deriv h3).congr_of_eventuallyEq (Eventually.of_forall fun _ => (Real.sqrt_sq (norm_nonneg _)).symm)
      have hτ_d : HasDerivAt (fun s : ℝ => τFn ‖u0 + s • du‖) (Real.pi * dnorm) 0 :=
        (hnorm_d.sub_const 1).const_mul Real.pi
      have hρ_d : HasDerivAt (fun s : ℝ => ρFn ((n0 + s • dn) 1)) (-δ * dn 1) 0 := by
        have hn1 : HasDerivAt (fun s : ℝ => n0 1 + s * dn 1) (dn 1) 0 :=
          (((hasDerivAt_id 0).mul_const (dn 1)).const_add (n0 1)).congr_deriv (by ring)
        exact ((hn1.const_mul δ).const_sub r_turn).congr_deriv (by ring)
      have hφs_d : HasDerivAt (fun s : ℝ => φFn ‖u0 + s • du‖ ((n0 + s • dn) 1))
          (sgn * ((-δ * dn 1) * Real.sin (τFn ‖u0‖) + ρFn (n0 1) * Real.cos (τFn ‖u0‖) * (Real.pi * dnorm))) 0 :=
        (((hρ_d.const_mul sgn).mul hτ_d.sin).const_add s₂_in).congr_deriv (by simp only [zero_smul, add_zero]; ring)
      have hRs_d : HasDerivAt (fun s : ℝ => RFn ‖u0 + s • du‖ ((n0 + s • dn) 1))
          (-((-δ * dn 1) * Real.cos (τFn ‖u0‖) - ρFn (n0 1) * Real.sin (τFn ‖u0‖) * (Real.pi * dnorm))) 0 :=
        ((hρ_d.mul hτ_d.cos).const_sub (R_v + r_turn)).congr_deriv (by simp only [zero_smul, add_zero]; ring)
      have hdφ_zero : sgn * ((-δ * dn 1) * Real.sin (τFn ‖u0‖) +
          ρFn (n0 1) * Real.cos (τFn ‖u0‖) * (Real.pi * dnorm)) = 0 :=
        sub24Prot_04F_rot_deriv_zero hanti_norm hφs_d hφ_d0
      have hdR_zero : -((-δ * dn 1) * Real.cos (τFn ‖u0‖) -
          ρFn (n0 1) * Real.sin (τFn ‖u0‖) * (Real.pi * dnorm)) = 0 := by
        have hvsq : HasDerivAt (fun s : ℝ => ‖(RFn ‖u0 + s • du‖ ((n0 + s • dn) 1) *
            ‖u0 + s • du‖⁻¹) • (u0 + s • du)‖ ^ 2) 0 0 :=
          ((hv_d0.inner ℝ hv_d0).congr_deriv (by simp)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ => (real_inner_self_eq_norm_sq _).symm)
        have hRsq : HasDerivAt (fun s : ℝ => (RFn ‖u0 + s • du‖ ((n0 + s • dn) 1)) ^ 2)
            (2 * RFn ‖u0‖ (n0 1) * (-((-δ * dn 1) * Real.cos (τFn ‖u0‖) -
              ρFn (n0 1) * Real.sin (τFn ‖u0‖) * (Real.pi * dnorm)))) 0 :=
          ((hRs_d.mul hRs_d).congr_of_eventuallyEq (Eventually.of_forall fun _ => sq _)).congr_deriv
            (by simp only [zero_smul, add_zero]; ring)
        have heq_sq : (fun s : ℝ => ‖(RFn ‖u0 + s • du‖ ((n0 + s • dn) 1) *
            ‖u0 + s • du‖⁻¹) • (u0 + s • du)‖ ^ 2) =ᶠ[𝓝 0]
            (fun s : ℝ => (RFn ‖u0 + s • du‖ ((n0 + s • dn) 1)) ^ 2) :=
          hevU.mono fun s hs => by
            have hvn := (hF_inv _ hs).2.2.2.2; dsimp only [vMap] at hvn; rw [h1s s, h2s s] at hvn
            dsimp only; rw [hvn]
        exact (mul_eq_zero.mp (hRsq.unique (hvsq.congr_of_eventuallyEq heq_sq.symm))).resolve_left (by positivity)
      have hdφ' := (mul_eq_zero.mp hdφ_zero).resolve_left hsgn_ne
      have hcs := Real.sin_sq_add_cos_sq (τFn ‖u0‖)
      have ha_zero : -δ * dn 1 = 0 := by
        have h1 : (-δ * dn 1) * (Real.sin (τFn ‖u0‖) ^ 2 + Real.cos (τFn ‖u0‖) ^ 2) =
            ((-δ * dn 1) * Real.sin (τFn ‖u0‖) + ρFn (n0 1) * Real.cos (τFn ‖u0‖) * (Real.pi * dnorm)) *
              Real.sin (τFn ‖u0‖) -
            (-((-δ * dn 1) * Real.cos (τFn ‖u0‖) - ρFn (n0 1) * Real.sin (τFn ‖u0‖) * (Real.pi * dnorm))) *
              Real.cos (τFn ‖u0‖) := by ring
        rw [hcs, hdφ', hdR_zero] at h1; linarith
      have hb_zero : ρFn (n0 1) * (Real.pi * dnorm) = 0 := by
        have h1 : ρFn (n0 1) * (Real.pi * dnorm) * (Real.sin (τFn ‖u0‖) ^ 2 + Real.cos (τFn ‖u0‖) ^ 2) =
            ((-δ * dn 1) * Real.sin (τFn ‖u0‖) + ρFn (n0 1) * Real.cos (τFn ‖u0‖) * (Real.pi * dnorm)) *
              Real.cos (τFn ‖u0‖) +
            (-((-δ * dn 1) * Real.cos (τFn ‖u0‖) - ρFn (n0 1) * Real.sin (τFn ‖u0‖) * (Real.pi * dnorm))) *
              Real.sin (τFn ‖u0‖) := by ring
        rw [hcs, hdφ', hdR_zero] at h1; linarith
      have hdn1 : dn 1 = 0 := (mul_eq_zero.mp ha_zero).resolve_left (neg_ne_zero.mpr hδ0.ne')
      have hdnorm0 : dnorm = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hb_zero).resolve_left hρ0.ne')).resolve_left Real.pi_pos.ne'
      have hdu : du = 0 := by
        have hsc_d : HasDerivAt (fun s : ℝ => RFn ‖u0 + s • du‖ ((n0 + s • dn) 1) * ‖u0 + s • du‖⁻¹) 0 0 :=
          (hRs_d.mul (hnorm_d.inv (by simpa only [zero_smul, add_zero] using hu0.ne'))).congr_deriv
            (by rw [hdR_zero, hdnorm0]; simp)
        have hul : HasDerivAt (fun s : ℝ => u0 + s • du) du 0 :=
          (((hasDerivAt_id 0).smul_const du).const_add u0).congr_deriv (one_smul _ _)
        have heq_v := (hsc_d.smul hul).unique hv_d0
        simp only [zero_smul, add_zero] at heq_v
        exact (smul_eq_zero.mp heq_v).resolve_left (mul_ne_zero hR0.ne' (inv_ne_zero hu0.ne'))
      have hdn : dn = 0 := by ext i; fin_cases i <;> simp [hdn0, hdn1]
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod dw]
      have h0 : euc4ToEuc2Prod dw = (0, 0) := Prod.ext hdu hdn
      rw [h0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hF_inj : Set.InjOn F cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    set u₁ := (euc4ToEuc2Prod z₁).1; set n₁ := (euc4ToEuc2Prod z₁).2
    set u₂ := (euc4ToEuc2Prod z₂).1; set n₂ := (euc4ToEuc2Prod z₂).2
    have hu₂ : 0 < ‖u₂‖ := by linarith [hz₂.1]
    obtain ⟨hρ₁, _, hφ₁, _, _⟩ := hU_bounds z₁ (hU_sub hz₁)
    obtain ⟨hρ₂, _, hφ₂, hR₂0, _⟩ := hU_bounds z₂ (hU_sub hz₂)
    have hi1 := hF_inv z₁ (hU_sub hz₁); have hi2 := hF_inv z₂ (hU_sub hz₂)
    have hθ_eq : θMap z₁ = θMap z₂ := by
      cases isB
      · have h := congrArg torusThickInvTheta hEq
        rw [hi1.1, hi2.1] at h; simpa only [Bool.false_eq_true, ↓reduceIte] using h
      · have h := congrArg torusThickInvPhi hEq
        rw [hi1.2.1, hi2.2.1] at h; simpa only [↓reduceIte] using h
    have hφm_eq : φMap z₁ = φMap z₂ := by
      cases isB
      · have h := congrArg torusThickInvPhi hEq
        rw [hi1.2.1, hi2.2.1] at h; simpa only [Bool.false_eq_true, ↓reduceIte] using h
      · have h := congrArg torusThickInvTheta hEq
        rw [hi1.1, hi2.1] at h; simpa only [↓reduceIte] using h
    have hv_eq : vMap z₁ = vMap z₂ := by
      have h := congrArg torusThickInvV hEq; rwa [hi1.2.2.1, hi2.2.2.1] at h
    have hqn1 : |q * n₁ 0| ≤ 1 := by
      rw [abs_mul, abs_of_pos hq0]; nlinarith [(sub24Prot_04F_abs_le_norm n₁ 0).trans hz₁.2.2]
    have hqn2 : |q * n₂ 0| ≤ 1 := by
      rw [abs_mul, abs_of_pos hq0]; nlinarith [(sub24Prot_04F_abs_le_norm n₂ 0).trans hz₂.2.2]
    have hn0_eq : n₁ 0 = n₂ 0 :=
      mul_left_cancel₀ hq0.ne' (sub24Prot_04F_rot_inj_small hθp_norm hqn1 hqn2 hθ_eq)
    have hφ_eq : φFn ‖u₁‖ (n₁ 1) = φFn ‖u₂‖ (n₂ 1) :=
      sub24Prot_04F_rot_inj_small hanti_norm hφ₁.le hφ₂.le hφm_eq
    have hR_eq : RFn ‖u₁‖ (n₁ 1) = RFn ‖u₂‖ (n₂ 1) := by
      have := congrArg norm hv_eq; rwa [hi1.2.2.2.2, hi2.2.2.2.2] at this
    have hX_eq : ρFn (n₁ 1) * Real.sin (τFn ‖u₁‖) = ρFn (n₂ 1) * Real.sin (τFn ‖u₂‖) := by
      exact mul_left_cancel₀ hsgn_ne (by dsimp only [φFn] at hφ_eq; linarith)
    have hY_eq : ρFn (n₁ 1) * Real.cos (τFn ‖u₁‖) = ρFn (n₂ 1) * Real.cos (τFn ‖u₂‖) := by
      dsimp only [RFn] at hR_eq; linarith
    have hρ_eq : ρFn (n₁ 1) = ρFn (n₂ 1) := by
      have hsq : ρFn (n₁ 1) ^ 2 = ρFn (n₂ 1) ^ 2 := by
        calc ρFn (n₁ 1) ^ 2
            = (ρFn (n₁ 1) * Real.sin (τFn ‖u₁‖)) ^ 2 + (ρFn (n₁ 1) * Real.cos (τFn ‖u₁‖)) ^ 2 := by
                have := Real.sin_sq_add_cos_sq (τFn ‖u₁‖); nlinarith
          _ = (ρFn (n₂ 1) * Real.sin (τFn ‖u₂‖)) ^ 2 + (ρFn (n₂ 1) * Real.cos (τFn ‖u₂‖)) ^ 2 := by
                rw [hX_eq, hY_eq]
          _ = ρFn (n₂ 1) ^ 2 := by have := Real.sin_sq_add_cos_sq (τFn ‖u₂‖); nlinarith
      nlinarith
    have hn1_eq : n₁ 1 = n₂ 1 := by dsimp only [ρFn] at hρ_eq; nlinarith
    have hsin_eq : Real.sin (τFn ‖u₁‖) = Real.sin (τFn ‖u₂‖) := by
      rw [hρ_eq] at hX_eq; exact mul_left_cancel₀ hρ₂.ne' hX_eq
    have hτ_eq : τFn ‖u₁‖ = τFn ‖u₂‖ :=
      Real.strictMonoOn_sin.injOn
        ⟨by dsimp only [τFn]; nlinarith [hz₁.1, Real.pi_pos], by dsimp only [τFn]; nlinarith [hz₁.2.1, Real.pi_pos]⟩
        ⟨by dsimp only [τFn]; nlinarith [hz₂.1, Real.pi_pos], by dsimp only [τFn]; nlinarith [hz₂.2.1, Real.pi_pos]⟩
        hsin_eq
    have hun_eq : ‖u₁‖ = ‖u₂‖ := by
      dsimp only [τFn] at hτ_eq; linarith [mul_left_cancel₀ Real.pi_pos.ne' hτ_eq]
    have hu_eq : u₁ = u₂ := by
      change (RFn ‖u₁‖ (n₁ 1) * ‖u₁‖⁻¹) • u₁ = (RFn ‖u₂‖ (n₂ 1) * ‖u₂‖⁻¹) • u₂ at hv_eq
      rw [hR_eq, hun_eq] at hv_eq
      exact smul_right_injective (Euc 2) (mul_ne_zero hR₂0.ne' (inv_ne_zero hu₂.ne')) hv_eq
    have hn_eq : n₁ = n₂ := by ext i; fin_cases i <;> simp [hn0_eq, hn1_eq]
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hn_eq)
  let A : Cdx25B2RegularAnnulus Euc4 := {
    U := U, F := F, hU := hU_open, hSub := hU_sub, hcd := hF_cd.contMDiffOn, hbij := hF_bij, hinj := hF_inj }
  have hAnn_props : ∀ z ∈ cdx25B_annulus,
      A.F z ∈ torusThickOpenDom ∧
      R_v - δ ≤ ‖torusThickInvV (A.F z)‖ ∧
      ‖torusThickInvV (A.F z)‖ ≤ R_v + r_turn ∧
      (z ∈ cdx25B_openAnnulus → ‖torusThickInvV (A.F z)‖ < R_v + r_turn) ∧
      (1 / 16 : ℝ) < ‖torusThickInvTheta (A.F z) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (A.F z) - torusBaseE0‖ ^ 2 := fun z hz => by
    obtain ⟨hρ0, _, hφlt, _, _⟩ := hU_bounds z (hU_sub hz)
    have hi := hF_inv z (hU_sub hz)
    have hinvN : ‖torusThickInvV (A.F z)‖ = RFn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1) := by
      change ‖torusThickInvV (F z)‖ = _; rw [hi.2.2.1]; exact hi.2.2.2.2
    have hn1_le := (sub24Prot_04F_abs_le_norm (euc4ToEuc2Prod z).2 1).trans hz.2.2
    have hτ_hi : τFn ‖(euc4ToEuc2Prod z).1‖ ≤ Real.pi / 2 := by dsimp only [τFn]; nlinarith [hz.2.1, Real.pi_pos]
    have hcos_nn : 0 ≤ Real.cos (τFn ‖(euc4ToEuc2Prod z).1‖) :=
      Real.cos_nonneg_of_mem_Icc ⟨by dsimp only [τFn]; nlinarith [hz.1, Real.pi_pos], hτ_hi⟩
    have hcos_le1 : Real.cos (τFn ‖(euc4ToEuc2Prod z).1‖) ≤ 1 := Real.cos_le_one _
    have hρ_le : ρFn ((euc4ToEuc2Prod z).2 1) ≤ r_turn + δ := by dsimp only [ρFn]; nlinarith [(abs_le.mp hn1_le).1]
    have hanti_gt : (1 / 16 : ℝ) < ‖φMap z - torusBaseE0‖ ^ 2 :=
      sub24Prot_04F_anti_norm_sq_gt _ (by linarith [Real.pi_gt_three])
    have hpunc : (1 / 16 : ℝ) < ‖torusThickInvTheta (A.F z) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (A.F z) - torusBaseE0‖ ^ 2 := by
      change (1 / 16 : ℝ) < ‖torusThickInvTheta (F z) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (F z) - torusBaseE0‖ ^ 2
      rw [hi.1, hi.2.1]; cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith [sq_nonneg ‖θMap z - torusBaseE0‖]
      · simp only [↓reduceIte]; nlinarith [sq_nonneg ‖θMap z - torusBaseE0‖]
    refine ⟨hi.2.2.2.1, by rw [hinvN]; dsimp only [RFn]; nlinarith,
      by rw [hinvN]; dsimp only [RFn]; nlinarith, fun hzo => ?_, hpunc⟩
    have hcos_pos : 0 < Real.cos (τFn ‖(euc4ToEuc2Prod z).1‖) :=
      Real.cos_pos_of_mem_Ioo ⟨by dsimp only [τFn]; nlinarith [hzo.1, Real.pi_pos],
        by dsimp only [τFn]; nlinarith [hzo.2.1, Real.pi_pos]⟩
    rw [hinvN]; dsimp only [RFn]; nlinarith
  have hφ_out_bd : |φ_out| < Real.pi ∧ 2 ≤ |φ_out| := by
    have hsi := abs_le.mp hs_in
    dsimp only [φ_out]; split_ifs with h
    · exact ⟨abs_lt.mpr ⟨by linarith, by linarith [Real.pi_gt_three]⟩,
        by rw [abs_of_nonpos (by linarith [Real.pi_gt_three])]; linarith [Real.pi_gt_three]⟩
    · push Not at h
      exact ⟨abs_lt.mpr ⟨by linarith [Real.pi_gt_three], by linarith⟩,
        by rw [abs_of_nonneg (by linarith [Real.pi_gt_three])]; linarith [Real.pi_gt_three]⟩
  refine ⟨A, ?_, ?_, ?_, ?_, hAnn_props, ?_⟩
  · intro qp
    have hu1 : ‖qp.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp qp.2
    change F (euc2ProdToEuc4 (qp.1.1.1, qp.1.2.1)) = _
    dsimp only [F, θMap, φMap, vMap, φFn, RFn, τFn, ρFn]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu1]
    simp only [sub_self, mul_zero, Real.sin_zero, Real.cos_zero, mul_one, add_zero, inv_one]
    rw [show R_v + r_turn - (r_turn - δ * qp.1.2.1 1) = R_v + δ * qp.1.2.1 1 by ring]
  · intro qp
    have hu1 : ‖qp.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp qp.2
    have h32 : ‖(3 / 2 : ℝ) • qp.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), hu1, mul_one]
    have hn1 := (sub24Prot_04F_abs_le_norm qp.1.2.1 1).trans (mem_closedBall_zero_iff.mp qp.1.2.2)
    have hθ_eq : rotAngle2D (q * qp.1.2.1 0) (rotAngle2D α_p torusBaseE0) =
        rotAngle2D (α_p + q * qp.1.2.1 0) torusBaseE0 := sub24Prot_rotAngle2D_add_e0 α_p _
    have hφ_eq : rotAngle2D (s₂_in + sgn * (r_turn - δ * qp.1.2.1 1)) torusAntiE0 =
        rotAngle2D (φ_out + (-sgn * δ) * qp.1.2.1 1) torusBaseE0 := by
      rw [sub24Prot_rotAngle2D_antiE0_eq]
      dsimp only [sgn, φ_out]; split_ifs with h1 h2 h3
      · congr 1; ring
      · exfalso; nlinarith [(abs_le.mp hn1).2]
      · exfalso; nlinarith [(abs_le.mp hn1).2]
      · congr 1; ring
    change F (euc2ProdToEuc4 ((3 / 2 : ℝ) • qp.1.1.1, qp.1.2.1)) = _
    dsimp only [F, θMap, φMap, vMap, sub24Prot_torAngleChart, φFn, RFn, τFn, ρFn]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h32,
      show Real.pi * (3 / 2 - 1 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
      Real.cos_pi_div_two, mul_one, mul_zero, sub_zero, smul_smul,
      show (R_v + r_turn) * (3 / 2 : ℝ)⁻¹ * (3 / 2) = R_v + r_turn by ring, hθ_eq, hφ_eq]
    dsimp only [a_out, L_out]; rw [sub24Prot_04F_turnFrameCLM_apply]
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · simp only [↓reduceIte, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · have hα_lt : |α_p| < Real.pi := by linarith
    have hnorm_a : 2 ≤ ‖a_out‖ := by
      cases isB <;> dsimp only [a_out]
      · exact hφ_out_bd.2.trans (by simpa using sub24Prot_04F_abs_le_norm (WithLp.toLp 2 ![α_p, φ_out]) 1)
      · exact hφ_out_bd.2.trans (by simpa using sub24Prot_04F_abs_le_norm (WithLp.toLp 2 ![φ_out, α_p]) 0)
    cases isB <;> dsimp only [a_out]
    · exact ⟨by simpa using hα_lt, by simpa using hφ_out_bd.1, hnorm_a⟩
    · exact ⟨by simpa using hφ_out_bd.1, by simpa using hα_lt, hnorm_a⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨⟨⟨θ, φ⟩, v⟩, _, hEq⟩
    have hge := (hAnn_props z hz).2.1
    have hv1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
    rw [← hEq, hv1.2.2] at hge
    linarith [mem_closedBall_zero_iff.mp v.2]
  · intro hs_ne
    let I_θ : Set ℝ := Set.Icc (α_p - q) (α_p + q)
    let I_φ : Set ℝ := if 0 ≤ s₂_in
      then Set.Icc (s₂_in - Real.pi) (s₂_in + r_turn + δ - Real.pi)
      else Set.Icc (s₂_in - r_turn - δ + Real.pi) (s₂_in + Real.pi)
    let K_qt : Set (Euc 2) := (fun p : ℝ × ℝ => if isB then WithLp.toLp 2 ![p.2, p.1]
      else WithLp.toLp 2 ![p.1, p.2]) '' (I_θ ×ˢ I_φ)
    have hKqt_cpt : IsCompact K_qt := by
      have hIφ : IsCompact I_φ := by dsimp only [I_φ]; split_ifs <;> exact isCompact_Icc
      have hcont : Continuous (fun p : ℝ × ℝ => if isB then WithLp.toLp 2 ![p.2, p.1]
          else WithLp.toLp 2 ![p.1, p.2]) := by
        cases isB
        · exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
            (continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
        · exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
            (continuous_pi fun i => by fin_cases i <;> [exact continuous_snd; exact continuous_fst])
      exact (isCompact_Icc.prod hIφ).image hcont
    refine ⟨K_qt, hKqt_cpt, ?_, ?_⟩
    · rintro _ ⟨⟨t1, t2⟩, ⟨ht1, ht2⟩, rfl⟩
      have ht1_lt : |t1| < Real.pi := abs_lt.mpr
        ⟨by linarith [(abs_lt.mp hα_p).1, ht1.1], by linarith [(abs_lt.mp hα_p).2, ht1.2]⟩
      have ht2_lt : |t2| < Real.pi ∧ (1 / 16 : ℝ) < ‖rotAngle2D t2 torusBaseE0 - torusBaseE0‖ ^ 2 := by
        dsimp only [I_φ] at ht2; split_ifs at ht2 with h
        · have hs_pos : 0 < s₂_in := lt_of_le_of_ne h hs_ne.symm
          have hlt : |t2| < Real.pi := abs_lt.mpr
            ⟨by linarith [ht2.1], by linarith [ht2.2, (abs_le.mp hs_in).2, Real.pi_gt_three]⟩
          have heq : rotAngle2D t2 torusBaseE0 = rotAngle2D (t2 + Real.pi) torusAntiE0 := by
            rw [sub24Prot_rotAngle2D_antiE0_eq]; split_ifs with h0
            · congr 1; ring
            · exfalso; linarith [ht2.1]
          have hgt := sub24Prot_04F_anti_norm_sq_gt (t2 + Real.pi)
            (abs_lt.mpr ⟨by linarith [ht2.1, Real.pi_pos], by linarith [ht2.2, (abs_le.mp hs_in).2, Real.pi_gt_three]⟩)
          exact ⟨hlt, by rwa [← heq] at hgt⟩
        · push Not at h
          have hlt : |t2| < Real.pi := abs_lt.mpr
            ⟨by linarith [ht2.1, (abs_le.mp hs_in).1, Real.pi_gt_three], by linarith [ht2.2]⟩
          have heq : rotAngle2D t2 torusBaseE0 = rotAngle2D (t2 - Real.pi) torusAntiE0 := by
            rw [sub24Prot_rotAngle2D_antiE0_eq]; split_ifs with h0
            · exfalso; linarith [ht2.2]
            · congr 1; ring
          have hgt := sub24Prot_04F_anti_norm_sq_gt (t2 - Real.pi)
            (abs_lt.mpr ⟨by linarith [ht2.1, (abs_le.mp hs_in).1, Real.pi_gt_three], by linarith [ht2.2, Real.pi_pos]⟩)
          exact ⟨hlt, by rwa [← heq] at hgt⟩
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨ht1_lt, ht2_lt.1, by nlinarith [ht2_lt.2, sq_nonneg ‖rotAngle2D t1 torusBaseE0 - torusBaseE0‖]⟩
      · simp only [↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨ht2_lt.1, ht1_lt, by nlinarith [ht2_lt.2, sq_nonneg ‖rotAngle2D t1 torusBaseE0 - torusBaseE0‖]⟩
    · intro z hz
      set u := (euc4ToEuc2Prod z).1; set n := (euc4ToEuc2Prod z).2
      have hn0 := (sub24Prot_04F_abs_le_norm n 0).trans hz.2.2
      have hn1 := (sub24Prot_04F_abs_le_norm n 1).trans hz.2.2
      have hsin_nn : 0 ≤ Real.sin (τFn ‖u‖) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp only [τFn]; nlinarith [hz.1, Real.pi_pos])
          (by dsimp only [τFn]; nlinarith [hz.2.1, Real.pi_pos])
      have hsin_le1 : Real.sin (τFn ‖u‖) ≤ 1 := Real.sin_le_one _
      obtain ⟨hρ0, _, _, _, _⟩ := hU_bounds z (hU_sub hz)
      have hρ_le : ρFn (n 1) ≤ r_turn + δ := by dsimp only [ρFn]; nlinarith [(abs_le.mp hn1).1]
      let t1 : ℝ := α_p + q * n 0
      let t2 : ℝ := if 0 ≤ s₂_in then φFn ‖u‖ (n 1) - Real.pi else φFn ‖u‖ (n 1) + Real.pi
      have ht1_mem : t1 ∈ I_θ := ⟨by dsimp only [t1]; nlinarith [(abs_le.mp hn0).1],
        by dsimp only [t1]; nlinarith [(abs_le.mp hn0).2]⟩
      have ht2_mem : t2 ∈ I_φ := by
        dsimp only [t2, I_φ, φFn, sgn]; split_ifs <;> exact ⟨by nlinarith, by nlinarith⟩
      have hrot2 : rotAngle2D (φFn ‖u‖ (n 1)) torusAntiE0 = rotAngle2D t2 torusBaseE0 := by
        rw [sub24Prot_rotAngle2D_antiE0_eq]
        dsimp only [t2, φFn, sgn]; split_ifs with h1 h2 h3
        · rfl
        · exfalso; nlinarith
        · exfalso; push Not at h1; nlinarith
        · rfl
      refine ⟨if isB then WithLp.toLp 2 ![t2, t1] else WithLp.toLp 2 ![t1, t2],
        ⟨(t1, t2), ⟨ht1_mem, ht2_mem⟩, rfl⟩, ?_⟩
      change F z = _
      rw [(hF_inv z (hU_sub hz)).2.2.1]
      dsimp only [F, θMap, φMap, sub24Prot_torAngleChart]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, sub24Prot_rotAngle2D_add_e0, hrot2]
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, t1]; rfl
      · simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, t1]; rfl

end PolarQuarterTurn

#print axioms sub24Prot_04F_exitRim_quarterTurn_to_verticalAngle

end Poincare4DModern.Core
