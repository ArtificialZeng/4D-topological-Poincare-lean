/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C2A0_NoBacktrackPathGeom4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Exact Straight-Slide & Quarter-Turn Helpers (`SwP1Wire_03C2A1`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C2A1_ExactSlideAndTurn4D`)

Compact (`≤ 20 KB`) Euclidean helpers for `SwP1Wire_03C2A`:
1. `swP1Wire03C2A1_exactStraightSlide_euc4`: exact-coordinate straight slide in `Euc4`.
2. `swP1Wire03C2A1_quarterTurn_euc4`: exit-rim quarter-turn annulus `A_turn` with strict
   no-backtrack positivity on `1 < ‖(euc4ToEuc2Prod z).1‖`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Exact-coordinate version of `swP1Wire02_straightSlide_euc4`. -/
theorem swP1Wire03C2A1_exactStraightSlide_euc4
    (a₁ a₂ : Euc 2) (L : Euc 2 →L[ℝ] Euc 2) (hL : Function.Bijective L)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) = euc2ProdToEuc4 (a₁ + L q.1.2.1, R₁ • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 (a₂ + L q.1.2.1, R₂ • q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        (∃ t ∈ Icc (0 : ℝ) 1,
          (euc4ToEuc2Prod (A.F z)).1 = ((1 - t) • a₁ + t • a₂) + L (euc4ToEuc2Prod z).2) ∧
        R₁ ≤ ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A.F z)).2‖ ≤ R₂ ∧
        (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A.F z)).2‖ < R₂)) := by
  let eL : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv
  let δ_u : ℝ := min (1 / 4 : ℝ) (R₁ / (4 * (R₂ - R₁)))
  have hδu0 : 0 < δ_u := lt_min (by norm_num) (by positivity)
  have hδu4 : δ_u ≤ 1 / 4 := min_le_left _ _
  let U : Set Euc4 :=
    {z : Euc4 | 1 - δ_u < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 + δ_u ∧ ‖(euc4ToEuc2Prod z).2‖ < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hSub : cdx25B_annulus ⊆ U := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  let rFn : ℝ → ℝ := fun s => R₁ + (R₂ - R₁) * (2 * (s - 1))
  let cFn : ℝ → Euc 2 := fun s =>
    (1 - Real.smoothTransition (2 * (s - 1))) • a₁ + Real.smoothTransition (2 * (s - 1)) • a₂
  let F : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    euc2ProdToEuc4 (cFn ‖u‖ + L (euc4ToEuc2Prod z).2, (rFn ‖u‖ * ‖u‖⁻¹) • u)
  let sInv : ℝ → ℝ := fun ρ => 1 + (ρ - R₁) / (2 * (R₂ - R₁))
  let G : Euc4 → Euc4 := fun w =>
    let v := (euc4ToEuc2Prod w).2
    let s := sInv ‖v‖
    euc2ProdToEuc4 ((s * ‖v‖⁻¹) • v, eL.symm ((euc4ToEuc2Prod w).1 - cFn s))
  have hr_pos : ∀ z ∈ U, 0 < rFn ‖(euc4ToEuc2Prod z).1‖ := fun z hz => by
    have h2 : δ_u * (4 * (R₂ - R₁)) ≤ R₁ :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (R₂ - R₁))).mp (min_le_right (1 / 4 : ℝ) (R₁ / (4 * (R₂ - R₁))))
    dsimp only [rFn]; nlinarith only [hz.1, h2, hR₁, hR₁₂]
  have hLeft : ∀ z ∈ U, G (F z) = z := fun z hz => by
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1, hδu4]
    have hrp := hr_pos z hz
    have hvn : ‖(rFn ‖(euc4ToEuc2Prod z).1‖ * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1‖ =
        rFn ‖(euc4ToEuc2Prod z).1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hrp.le (inv_nonneg.mpr hu0.le)),
        mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]
    have hs_eq : sInv (rFn ‖(euc4ToEuc2Prod z).1‖) = ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [sInv, rFn]
      have hne : (2 * (R₂ - R₁)) ≠ 0 := by linarith
      field_simp [hne]; ring
    dsimp only [G, F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hvn, hs_eq, smul_smul, add_sub_cancel_left]
    have hc : ‖(euc4ToEuc2Prod z).1‖ * (rFn ‖(euc4ToEuc2Prod z).1‖)⁻¹ *
        (rFn ‖(euc4ToEuc2Prod z).1‖ * ‖(euc4ToEuc2Prod z).1‖⁻¹) = 1 := by field_simp [hrp.ne', hu0.ne']
    rw [hc, one_smul, show eL.symm (L (euc4ToEuc2Prod z).2) = (euc4ToEuc2Prod z).2 from eL.symm_apply_apply _]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hcFn_cd : ContDiff ℝ ∞ cFn :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))).smul contDiff_const).add
      ((Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).smul contDiff_const)
  have hrFn_cd : ContDiff ℝ ∞ rFn := contDiff_const.add (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hF_cd : ContDiffOn ℝ ∞ F U := fun z hz => by
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1, hδu4]
    have hnorm : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4FstCLM x‖) z :=
      (contDiffAt_norm (𝕜 := ℝ) (norm_ne_zero_iff.mp hu0.ne')).comp z euc4FstCLM.contDiff.contDiffAt
    have h1 : ContDiffAt ℝ ∞ (fun x : Euc4 => cFn ‖euc4FstCLM x‖ + L (euc4SndCLM x)) z :=
      (hcFn_cd.contDiffAt.comp z hnorm).add (L.comp euc4SndCLM).contDiff.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun x : Euc4 => (rFn ‖euc4FstCLM x‖ * ‖euc4FstCLM x‖⁻¹) • euc4FstCLM x) z :=
      ((hrFn_cd.contDiffAt.comp z hnorm).mul (hnorm.inv hu0.ne')).smul euc4FstCLM.contDiff.contDiffAt
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (h1.prodMk h2)).contDiffWithinAt
  have hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ F z) := fun z hz => by
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1, hδu4]
    have hrp := hr_pos z hz
    have hvn : ‖euc4SndCLM (F z)‖ = rFn ‖(euc4ToEuc2Prod z).1‖ := by
      change ‖(euc4ToEuc2Prod (F z)).2‖ = _; dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hrp.le (inv_nonneg.mpr hu0.le)), mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]
    have hG_at : DifferentiableAt ℝ G (F z) := by
      have hnv : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4SndCLM w‖) (F z) :=
        (contDiffAt_norm (𝕜 := ℝ) (norm_ne_zero_iff.mp (by rw [hvn]; exact hrp.ne'))).comp (F z) euc4SndCLM.contDiff.contDiffAt
      have hs_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => sInv ‖euc4SndCLM w‖) (F z) :=
        ((contDiff_const.add ((contDiff_id.sub contDiff_const).div_const _)).contDiffAt).comp (F z) hnv
      have hg1 : ContDiffAt ℝ ∞ (fun w : Euc4 => (sInv ‖euc4SndCLM w‖ * ‖euc4SndCLM w‖⁻¹) • euc4SndCLM w) (F z) :=
        (hs_cd.mul (hnv.inv (by rw [hvn]; exact hrp.ne'))).smul euc4SndCLM.contDiff.contDiffAt
      have hg2 : ContDiffAt ℝ ∞ (fun w : Euc4 => eL.symm (euc4FstCLM w - cFn (sInv ‖euc4SndCLM w‖))) (F z) :=
        eL.symm.toContinuousLinearMap.contDiff.contDiffAt.comp (F z)
          (euc4FstCLM.contDiff.contDiffAt.sub (hcFn_cd.contDiffAt.comp (F z) hs_cd))
      exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (F z) (hg1.prodMk hg2)).differentiableAt (by simp)
    have hGF : G ∘ F =ᶠ[𝓝 z] id := Filter.eventually_of_mem (hU_open.mem_nhds hz) hLeft
    have hcomp : (fderiv ℝ G (F z)).comp (fderiv ℝ F z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z hG_at ((hF_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)),
        hGF.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ F z) := fun v₁ v₂ hv => by
      have h1 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₁) hcomp
      have h2 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2; rw [← h1, hv, h2]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  refine ⟨⟨U, F, hU_open, hSub, contMDiffOn_iff_contDiffOn.mpr hF_cd,
    fun z hz => by simpa [chartAt, Function.comp_def] using hF_bij z hz,
    fun z₁ hz₁ z₂ hz₂ hEq => by rw [← hLeft z₁ (hSub hz₁), ← hLeft z₂ (hSub hz₂), hEq]⟩, ?_, ?_, ?_⟩
  · intro q; dsimp only [F, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2]
    simp [cFn, rFn, Real.smoothTransition.zero_of_nonpos le_rfl]
  · intro q; dsimp only [F]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
      mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have htr : Real.smoothTransition (2 * ((3 / 2 : ℝ) - 1)) = 1 := by
      rw [show 2 * ((3 / 2 : ℝ) - 1) = 1 by norm_num]; exact Real.smoothTransition.one_of_one_le le_rfl
    have hr : rFn (3 / 2) = R₂ := by dsimp only [rFn]; ring
    simp only [cFn, htr, hr, sub_self, zero_smul, one_smul, zero_add, smul_smul]
    congr 2; rw [show R₂ * (3 / 2 : ℝ)⁻¹ * (3 / 2 : ℝ) = R₂ by ring]
  · intro z hz
    have hu1 : 1 ≤ ‖(euc4ToEuc2Prod z).1‖ := hz.1; have hu32 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 := hz.2.1
    have hrp := hr_pos z (hSub hz)
    have hvn : ‖(euc4ToEuc2Prod (F z)).2‖ = rFn ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hrp.le (inv_nonneg.mpr (by linarith))),
        mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
    refine ⟨⟨Real.smoothTransition (2 * (‖(euc4ToEuc2Prod z).1‖ - 1)),
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, by dsimp only [F, cFn]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]⟩,
      by rw [hvn]; dsimp only [rFn]; nlinarith, by rw [hvn]; dsimp only [rFn]; nlinarith,
      fun hzo => by rw [hvn]; dsimp only [rFn]; nlinarith [hzo.2.1]⟩

/-- Quarter-turn entrance annulus `A_turn` with strict no-backtrack positivity on `1 < ‖(euc4ToEuc2Prod z).1‖`. -/
theorem swP1Wire03C2A1_quarterTurn_euc4
    (isB sgn : Bool) (θ_exit φ_exit : ℝ) {r_far R_v δ_r q₁ δ_qb : ℝ}
    (hrfar0 : 0 < r_far) (hRv_lo : 1 < R_v - 2 * δ_r)
    (hδr0 : 0 < δ_r) (hδr16 : δ_r ≤ 1 / 16) (hδr_rf : δ_r ≤ r_far / 16)
    (hq₁0 : 0 < q₁) (hq₁_rf : q₁ ≤ r_far / 8)
    (hδqb0 : 0 < δ_qb) (hδqb_le : δ_qb ≤ δ_r / 8) :
    let a_start : Euc 2 := WithLp.toLp 2 ![θ_exit, φ_exit]
    let s_dir : ℝ := if sgn then 1 else -1
    let exitAng : ℝ := if isB then θ_exit else φ_exit
    let a_q : ℝ := δ_r / 2
    let s₂₀ : ℝ := exitAng + s_dir * a_q
    let a_mid : Euc 2 := if isB then WithLp.toLp 2 ![s₂₀, φ_exit] else WithLp.toLp 2 ![θ_exit, s₂₀]
    ∃ A_turn : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        sub24Prot_torAngleChart (A_turn.F (handleToEuc4 q.1)) =
          if isB then
            torusThickMap (rotAngle2D θ_exit torusBaseE0)
              (rotAngle2D (q₁ * q.1.2.1 0) (rotAngle2D φ_exit torusBaseE0))
              ((R_v + δ_qb * q.1.2.1 1) • q.1.1.1)
          else
            torusThickMap (rotAngle2D (q₁ * q.1.2.1 0) (rotAngle2D θ_exit torusBaseE0))
              (rotAngle2D φ_exit torusBaseE0)
              ((R_v + δ_qb * q.1.2.1 1) • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        A_turn.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 (a_mid +
            (if isB then WithLp.toLp 2 ![-s_dir * δ_qb * q.1.2.1 1, q₁ * q.1.2.1 0]
             else WithLp.toLp 2 ![q₁ * q.1.2.1 0, -s_dir * δ_qb * q.1.2.1 1]),
            (R_v + a_q) • q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        let a := (euc4ToEuc2Prod (A_turn.F z)).1; let v := (euc4ToEuc2Prod (A_turn.F z)).2
        ‖a - a_start‖ < r_far / 2 ∧ R_v - δ_qb ≤ ‖v‖ ∧ ‖v‖ ≤ R_v + a_q ∧
        0 ≤ s_dir * ((if isB then a 0 else a 1) - exitAng) ∧
        (z ∈ cdx25B_openAnnulus → ‖v‖ < R_v + a_q) ∧
        (1 < ‖(euc4ToEuc2Prod z).1‖ → 0 < s_dir * ((if isB then a 0 else a 1) - exitAng))) := by
  intro a_start s_dir exitAng a_q s₂₀ a_mid
  have hsdir_sq : s_dir ^ 2 = 1 := by dsimp only [s_dir]; cases sgn <;> norm_num
  have hsdir_abs : |s_dir| = 1 := by dsimp only [s_dir]; cases sgn <;> norm_num
  have haq0 : 0 < a_q := half_pos hδr0
  have haq_rfar : a_q ≤ r_far / 32 := by dsimp only [a_q]; linarith
  let s_qb : ℝ := if !sgn then 1 else -1
  have hsqb_eq : s_qb = -s_dir := by dsimp only [s_qb, s_dir]; cases sgn <;> norm_num
  obtain ⟨A_qb, hqb_F, hqb_in, hqb_out, hqb_bd⟩ := swBBPush_quarterBend_regularAnnulus
    (R_v := R_v) (a := a_q) (q₁ := q₁) (δ_r := δ_qb) s₂₀ (!sgn)
    (by linarith) haq0 (by dsimp only [a_q]; linarith) hq₁0 hδqb0 (by dsimp only [a_q]; linarith)
  obtain ⟨A_turn_flat, hTf_in, hTf_out, hTf_img, hTf_imgO⟩ := sub24Prot_04A_reverse_annulus A_qb
  let L_sw : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        if isB then if i = 0 then (EuclideanSpace.proj (1 : Fin 4) : Euc4 →L[ℝ] ℝ) else (EuclideanSpace.proj (0 : Fin 4) : Euc4 →L[ℝ] ℝ)
        else if i = 0 then (EuclideanSpace.proj (0 : Fin 4) : Euc4 →L[ℝ] ℝ) else (EuclideanSpace.proj (1 : Fin 4) : Euc4 →L[ℝ] ℝ))).prod euc4SndCLM)
  let c_sh : Euc4 := euc2ProdToEuc4 (if isB then WithLp.toLp 2 ![0, φ_exit] else WithLp.toLp 2 ![θ_exit, 0], 0)
  let T_ang : Euc4 → Euc4 := fun w => c_sh + L_sw w
  have hLsw_invol : ∀ w : Euc4, L_sw (L_sw w) = w := fun w => by
    cases isB <;> (ext i; fin_cases i <;> simp [L_sw, euc2ProdToEuc4CLM, euc2ProdToEuc4, mkEuc4, euc4SndCLM, euc4ToEuc2Prod])
  have hT_parts : ∀ w : Euc4,
      (euc4ToEuc2Prod (T_ang w)).1 = (if isB then WithLp.toLp 2 ![w 1, φ_exit + w 0] else WithLp.toLp 2 ![θ_exit + w 0, w 1]) ∧
      (euc4ToEuc2Prod (T_ang w)).2 = euc4SndCLM w := fun w => by
    constructor <;> cases isB <;> (ext i; fin_cases i <;> simp [T_ang, c_sh, L_sw, euc2ProdToEuc4CLM, euc2ProdToEuc4, mkEuc4, euc4ToEuc2Prod, euc4SndCLM])
  let A_turn : Cdx25B2RegularAnnulus Euc4 := cdx25B2_postcomp_regular (F := T_ang) A_turn_flat isOpen_univ
    ((contDiff_const (c := c_sh)).add L_sw.contDiff).contDiffOn.contMDiffOn
    (fun w _ => by
      have hfd : fderiv ℝ T_ang w = L_sw := (L_sw.hasFDerivAt.const_add c_sh).fderiv
      simpa [chartAt, Function.comp_def, hfd] using Function.bijective_iff_has_inverse.mpr ⟨L_sw, hLsw_invol, hLsw_invol⟩)
    (fun w₁ _ w₂ _ hEq => by simpa [hLsw_invol] using congrArg L_sw (add_left_cancel hEq)) (subset_univ _)
  refine ⟨A_turn, ?_, ?_, ?_⟩
  · intro q; change sub24Prot_torAngleChart (T_ang (A_turn_flat.F (handleToEuc4 q.1))) = _
    rw [hTf_in q, hqb_out q]
    have htp := hT_parts (euc2ProdToEuc4 (WithLp.toLp 2 ![q₁ * q.1.2.1 0, s₂₀ + s_qb * a_q], (R_v + δ_qb * q.1.2.1 1) • q.1.1.1))
    unfold sub24Prot_torAngleChart; rw [htp.1, htp.2]
    have hsnd : ∀ x y : Euc 2, euc4SndCLM (euc2ProdToEuc4 (x, y)) = y := fun _ _ => by simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hsnd]; have hs2_ex : s₂₀ + s_qb * a_q = exitAng := by rw [hsqb_eq]; dsimp only [s₂₀]; ring
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte, euc2ProdToEuc4, mkEuc4, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hs2_ex]; dsimp only [exitAng]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← rotAngle2D_add, add_comm]
    · simp only [↓reduceIte, euc2ProdToEuc4, mkEuc4, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hs2_ex]; dsimp only [exitAng]; simp only [↓reduceIte]; rw [← rotAngle2D_add, add_comm]
  · intro q; change T_ang (A_turn_flat.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [hTf_out q, hqb_in q, ← euc2ProdToEuc4_euc4ToEuc2Prod (T_ang _)]; congr 1; refine Prod.ext ?_ ?_
    · rw [(hT_parts _).1]; cases isB
      · ext i; fin_cases i; · simp [a_mid, euc2ProdToEuc4, mkEuc4]
        · cases sgn <;> simp [a_mid, s_dir, euc2ProdToEuc4, mkEuc4]
      · ext i; fin_cases i; · cases sgn <;> simp [a_mid, s_dir, euc2ProdToEuc4, mkEuc4]
        · simp [a_mid, euc2ProdToEuc4, mkEuc4]
    · rw [(hT_parts _).2]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  · intro z hz
    rcases (show A_turn_flat.F z ∈ A_qb.F '' cdx25B_annulus by rw [← hTf_img]; exact ⟨z, hz, rfl⟩) with ⟨z', hz', hEq'⟩
    obtain ⟨h0, h1, _, h3⟩ := hqb_bd z' hz'; have htp := hT_parts (A_turn_flat.F z)
    have hqb_val : A_qb.F z' = swBBPushQuarterBendMap R_v a_q q₁ δ_qb s₂₀ (!sgn) z' := by rw [hqb_F]
    have hnorm_u1 : 1 ≤ ‖euc4FstCLM z'‖ := hz'.1; have hnorm_u2 : ‖euc4FstCLM z'‖ ≤ 3 / 2 := hz'.2.1
    have hnorm_n1 : |euc4SndCLM z' 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z') 1).trans hz'.2.2
    have hrbend_pos : 0 < a_q - δ_qb * euc4SndCLM z' 1 := by have := (abs_le.mp hnorm_n1).2; dsimp only [a_q]; nlinarith
    have hsdir_prod : s_dir * ((if isB then (euc4ToEuc2Prod (A_turn.F z)).1 0 else (euc4ToEuc2Prod (A_turn.F z)).1 1) - exitAng) =
        (a_q - δ_qb * euc4SndCLM z' 1) * Real.cos (Real.pi * (‖euc4FstCLM z'‖ - 1)) := by
      have hexit : (if isB then (euc4ToEuc2Prod (A_turn.F z)).1 0 else (euc4ToEuc2Prod (A_turn.F z)).1 1) = A_qb.F z' 1 := by
        change (if isB then (euc4ToEuc2Prod (T_ang (A_turn_flat.F z))).1 0 else (euc4ToEuc2Prod (T_ang (A_turn_flat.F z))).1 1) = _
        rw [htp.1, ← hEq']; cases isB <;> simp
      have hs2 : A_qb.F z' 1 - exitAng = s_dir * ((a_q - δ_qb * euc4SndCLM z' 1) * Real.cos (Real.pi * (‖euc4FstCLM z'‖ - 1))) := by
        rw [hqb_val]; unfold swBBPushQuarterBendMap; dsimp only
        change s₂₀ + s_qb * (a_q - (a_q - δ_qb * euc4SndCLM z' 1) * Real.cos (Real.pi * (‖euc4FstCLM z'‖ - 1))) - exitAng = _
        rw [hsqb_eq]; dsimp only [s₂₀]; ring
      rw [hexit, hs2, ← mul_assoc, ← sq, hsdir_sq, one_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hF : A_turn.F z = T_ang (A_turn_flat.F z) := rfl; rw [hF, htp.1, ← hEq']
      have hs1_d : |A_qb.F z' 1 - exitAng| ≤ (9 / 4 : ℝ) * a_q := by
        rw [show A_qb.F z' 1 - exitAng = (A_qb.F z' 1 - s₂₀) + s_dir * a_q by dsimp only [s₂₀]; ring]
        calc |(A_qb.F z' 1 - s₂₀) + s_dir * a_q| ≤ |A_qb.F z' 1 - s₂₀| + |s_dir * a_q| := abs_add_le _ _
          _ ≤ (5 / 4 : ℝ) * a_q + a_q := by rw [abs_mul, hsdir_abs, one_mul, abs_of_pos haq0]; linarith
          _ = (9 / 4 : ℝ) * a_q := by ring
      have hsq : ‖(if isB then WithLp.toLp 2 ![A_qb.F z' 1, φ_exit + A_qb.F z' 0]
          else WithLp.toLp 2 ![θ_exit + A_qb.F z' 0, A_qb.F z' 1]) - a_start‖ ^ 2 =
          (A_qb.F z' 0) ^ 2 + (A_qb.F z' 1 - exitAng) ^ 2 := by
        cases isB
        · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [a_start, exitAng, Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
        · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [a_start, exitAng, ↓reduceIte, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
      have h0sq : (A_qb.F z' 0) ^ 2 ≤ (r_far / 8) ^ 2 := by rw [← sq_abs (A_qb.F z' 0)]; nlinarith only [h0, hq₁_rf, hrfar0, abs_nonneg (A_qb.F z' 0)]
      have h1sq : (A_qb.F z' 1 - exitAng) ^ 2 ≤ (r_far / 4) ^ 2 := by rw [← sq_abs (A_qb.F z' 1 - exitAng)]; nlinarith only [hs1_d, haq_rfar, hrfar0, abs_nonneg (A_qb.F z' 1 - exitAng)]
      nlinarith only [hsq, h0sq, h1sq, hrfar0, norm_nonneg ((if isB then WithLp.toLp 2 ![A_qb.F z' 1, φ_exit + A_qb.F z' 0] else WithLp.toLp 2 ![θ_exit + A_qb.F z' 0, A_qb.F z' 1]) - a_start)]
    · change R_v - δ_qb ≤ ‖(euc4ToEuc2Prod (T_ang (A_turn_flat.F z))).2‖; rw [htp.2, ← hEq', hqb_val]
      unfold swBBPushQuarterBendMap; dsimp only
      have huhat : ‖‖euc4FstCLM z'‖⁻¹ • euc4FstCLM z'‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
      have hn1_lo : -(1 : ℝ) ≤ euc4SndCLM z' 1 := (abs_le.mp hnorm_n1).1
      have hsin1 := Real.sin_le_one (Real.pi * (‖euc4FstCLM z'‖ - 1))
      have hrr : 0 < (R_v + a_q) - (a_q - δ_qb * euc4SndCLM z' 1) * Real.sin (Real.pi * (‖euc4FstCLM z'‖ - 1)) := by
        dsimp only [a_q] at hrbend_pos ⊢; nlinarith only [hsin1, hrbend_pos, hRv_lo, hδqb_le, hδqb0, hn1_lo]
      change R_v - δ_qb ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrr.le, huhat, mul_one]
      dsimp only [a_q] at hrbend_pos ⊢; nlinarith only [hsin1, hrbend_pos, hδqb0, hn1_lo]
    · change ‖(euc4ToEuc2Prod (T_ang (A_turn_flat.F z))).2‖ ≤ R_v + a_q; rw [htp.2, ← hEq']; exact h3
    · rw [hsdir_prod]; exact mul_nonneg hrbend_pos.le (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith only [Real.pi_pos, hnorm_u1], by nlinarith only [Real.pi_pos, hnorm_u2]⟩)
    · intro hzo
      rcases (show A_turn_flat.F z ∈ A_qb.F '' {w ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod w).1‖} by rw [← hTf_imgO]; exact ⟨z, hzo, rfl⟩) with ⟨w, ⟨hw, hw1⟩, hEqw⟩
      have hwz : w = z' := A_qb.hinj hw hz' (hEqw.trans hEq'.symm); subst hwz
      have hsin_pos : 0 < Real.sin (Real.pi * (‖euc4FstCLM w‖ - 1)) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by have : 1 < ‖euc4FstCLM w‖ := hw1; linarith)) (by nlinarith only [Real.pi_pos, hnorm_u2])
      change ‖(euc4ToEuc2Prod (T_ang (A_turn_flat.F z))).2‖ < R_v + a_q; rw [htp.2, ← hEq', hqb_val]
      unfold swBBPushQuarterBendMap; dsimp only
      have huhat : ‖‖euc4FstCLM w‖⁻¹ • euc4FstCLM w‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
      have hn1_lo : -(1 : ℝ) ≤ euc4SndCLM w 1 := (abs_le.mp hnorm_n1).1
      have hsin1 := Real.sin_le_one (Real.pi * (‖euc4FstCLM w‖ - 1))
      have hrr : 0 < (R_v + a_q) - (a_q - δ_qb * euc4SndCLM w 1) * Real.sin (Real.pi * (‖euc4FstCLM w‖ - 1)) := by
        dsimp only [a_q] at hrbend_pos ⊢; nlinarith only [hsin1, hrbend_pos, hRv_lo, hδqb_le, hδqb0, hn1_lo]
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ < _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrr.le, huhat, mul_one]; nlinarith only [hsin_pos, hrbend_pos]
    · intro h1z
      have hz'_lt32 : ‖euc4FstCLM z'‖ < 3 / 2 := by
        by_contra hge; push Not at hge; have h32 : ‖euc4FstCLM z'‖ = 3 / 2 := le_antisymm hz'.2.1 hge
        let u_s : BoundaryS1 := ⟨(2 / 3 : ℝ) • euc4FstCLM z', mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Real.norm_of_nonneg (by norm_num), h32]; norm_num)⟩
        let q_w : attachingRegion := ⟨(⟨u_s.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp u_s.2).le⟩, ⟨euc4SndCLM z', mem_closedBall_zero_iff.mpr hz'.2.2⟩), u_s.2⟩
        have hw_eq : z' = euc2ProdToEuc4 ((3 / 2 : ℝ) • q_w.1.1.1, q_w.1.2.1) := by
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod z']; congr 1; refine Prod.ext ?_ rfl
          change euc4FstCLM z' = (3 / 2 : ℝ) • ((2 / 3 : ℝ) • euc4FstCLM z'); rw [smul_smul]; norm_num
        have hqw_mem : handleToEuc4 q_w.1 ∈ cdx25B_annulus := by
          simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q_w
        have hzeq := A_turn_flat.hinj hqw_mem hz (by rw [hTf_in q_w, ← hw_eq, hEq'])
        have hn1 : ‖(euc4ToEuc2Prod z).1‖ = 1 := by rw [← hzeq]; simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_sphere_zero_iff_norm.mp q_w.2
        linarith
      rw [hsdir_prod]; exact mul_pos hrbend_pos (Real.cos_pos_of_mem_Ioo ⟨by nlinarith only [Real.pi_pos, hnorm_u1], by nlinarith only [Real.pi_pos, hz'_lt32]⟩)

#print axioms swP1Wire03C2A1_exactStraightSlide_euc4
#print axioms swP1Wire03C2A1_quarterTurn_euc4

end Poincare4DModern.Core
