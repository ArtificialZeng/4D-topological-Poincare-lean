/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_07B1_IteratedMobiusHelpers4D

/-!
# Frontier #3 Path Alpha — Module `ChildALead_07B`: Exact 4D Double-Hit Finger-Push Model Diffeomorphism (`isB = false/true`) & Global Manifold Lift
(`BKKPR15_16Stage4_SwarmP1AF3_ChildALead_07B_DoubleHitFingerMove4D`)

Modular fast-compiling assembly of the exact zero-ODE iterated-Möbius 4D double-hit finger-push
model diffeomorphism (`BKKPR` Figs. 15.6 & 16.12) on top of `ChildALead_07A1`/`07A2`:
- `ChildALead07FingerMoveModelData`,
- `childALead07_exists_fingerMoveModel4D` (`isB = false`),
- `childALead07_exists_fingerMoveModel4D_isB` (`isB = true`, via `v₀ ↦ -v₀` reflection),
- `childALead07_exists_manifold_fingerMoveDiffeo` (global `SmoothDiffeo4D M` lift through any smooth
  regular injective chart `E : U → M`, ready for both distinct-branch AND source-local
  `CdxAstraV3B_02P` / `CdxSolUltra_01` self-hit patching!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical



/-! ## Section 2: Bundled 4D Double-Hit Finger-Push Model (`isB = false/true`) & Manifold Lift -/

section DoubleHitFingerMove4D

/-- Bundled exact 4D model double-hit finger-push data (`BKKPR` Figs. 15.6 & 16.12) for `isB = false`. -/
structure ChildALead07FingerMoveModelData (ε₁ ε_ext r_x0 s_lo s_hi : ℝ) where
  R_mid : ℝ
  R_col : ℝ
  R_supp : ℝ
  r_star : ℝ
  hR_bounds : 1 + ε₁ < R_col ∧ R_col < R_mid ∧ R_mid < R_supp ∧ R_supp < 1 + ε_ext
  hr_star : s_lo < r_star ∧ r_star < s_hi
  Φ : SmoothEucDiffeo 4
  supp_x0 : ∀ z : Euc 4, r_x0 ≤ |z 0| → Φ.toEquiv z = z
  supp_x1 : ∀ z : Euc 4, s_hi ≤ |z 1| → Φ.toEquiv z = z
  supp_v : ∀ z : Euc 4, R_supp ≤ ‖euc4SndCLM z‖ → Φ.toEquiv z = z
  preserves_base : ∀ z : Euc 4, euc4FstCLM (Φ.toEquiv z) = euc4FstCLM z
  preserves_v1_zero : ∀ z : Euc 4, (Φ.toEquiv z) 3 = 0 ↔ z 3 = 0
  sheet_disj_wall : ∀ u₁ u₂ : ℝ,
    let z := Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![R_mid, u₂]))
    ¬ (z 1 = 0 ∧ z 3 = 0 ∧ -(1 + ε₁) ≤ z 2)
  sheet_core_hits_iff : ∀ u₁ u₂ : ℝ,
    euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![R_mid, u₂]))) = 0 ↔
      (u₁ = r_star ∧ u₂ = 0) ∨ (u₁ = -r_star ∧ u₂ = 0)
  sheet_core_transv_pos : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    HasFDerivAt
      (fun u : Euc 2 => euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u 0], WithLp.toLp 2 ![R_mid, u 1]))))
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ) |>.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![c₁ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
          c₂ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)]))
      (WithLp.toLp 2 ![r_star, 0])
  sheet_core_transv_neg : ∃ c₁ c₂ : ℝ, c₁ < 0 ∧ 0 < c₂ ∧
    HasFDerivAt
      (fun u : Euc 2 => euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u 0], WithLp.toLp 2 ![R_mid, u 1]))))
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ) |>.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![c₁ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
          c₂ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)]))
      (WithLp.toLp 2 ![-r_star, 0])
  x1Plus : Euc 2 → ℝ
  yPlus : Euc 2 → ℝ
  hx1Plus_cd : ContDiffOn ℝ ∞ x1Plus (Metric.closedBall (0 : Euc 2) R_col)
  hyPlus_cd : ContDiffOn ℝ ∞ yPlus (Metric.closedBall (0 : Euc 2) R_col)
  hx1Plus_band : ∀ v : Euc 2, ‖v‖ ≤ R_col → s_lo < x1Plus v ∧ x1Plus v < s_hi
  hSheet_paramPlus : ∀ v : Euc 2, ‖v‖ ≤ R_col →
    Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, x1Plus v], WithLp.toLp 2 ![R_mid, yPlus v])) =
      euc2ProdToEuc4 (WithLp.toLp 2 ![0, x1Plus v], v)
  hSheet_paramMinus : ∀ v : Euc 2, ‖v‖ ≤ R_col →
    Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, -x1Plus v], WithLp.toLp 2 ![R_mid, yPlus v])) =
      euc2ProdToEuc4 (WithLp.toLp 2 ![0, -x1Plus v], v)
  sheet_preimage_le_iff : ∀ R : ℝ, 0 < R → R ≤ R_col → ∀ u₁ u₂ : ℝ,
    ‖euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![R_mid, u₂])))‖ ≤ R ↔
      (∃ v : Euc 2, ‖v‖ ≤ R ∧ u₁ = x1Plus v ∧ u₂ = yPlus v) ∨
      (∃ v : Euc 2, ‖v‖ ≤ R ∧ u₁ = -x1Plus v ∧ u₂ = yPlus v)

/-- **ZERO-HYPOTHESIS 4D Model Double-Hit Finger-Push Construction (`childALead07_exists_fingerMoveModel4D`)**. -/
theorem childALead07_exists_fingerMoveModel4D {ε₁ ε_ext r_x0 s_lo s_hi : ℝ}
    (hε₁ : 0 < ε₁) (hε : ε₁ < ε_ext) (hrx : 0 < r_x0) (hlo : 0 < s_lo) (hlh : s_lo < s_hi) :
    Nonempty (ChildALead07FingerMoveModelData ε₁ ε_ext r_x0 s_lo s_hi) := by
  let R_supp : ℝ := 1 + (ε₁ + 3 * ε_ext) / 4
  have hRsupp_pos : 0 < R_supp := by dsimp only [R_supp]; linarith
  have hR1_lt_supp : 1 + ε₁ < R_supp := by dsimp only [R_supp]; linarith
  have hRsupp_lt_ext : R_supp < 1 + ε_ext := by dsimp only [R_supp]; linarith
  let r₁ : ℝ := (1 + ε₁) / R_supp
  have hr₁_pos : 0 < r₁ := div_pos (by linarith) hRsupp_pos
  have hr₁_lt1 : r₁ < 1 := (div_lt_one hRsupp_pos).mpr hR1_lt_supp
  let r_mid : ℝ := (r₁ + 1) / 2
  have hr₁_lt_mid : r₁ < r_mid := by dsimp only [r_mid]; linarith
  have hrmid_lt1 : r_mid < 1 := by dsimp only [r_mid]; linarith
  let r_star_m : ℝ := (r₁ + r_mid) / 2
  have hr₁_lt_rs : r₁ < r_star_m := by dsimp only [r_star_m]; linarith
  have hrs_lt_mid : r_star_m < r_mid := by dsimp only [r_star_m]; linarith
  let r_col : ℝ := (r₁ + r_star_m) / 2
  have hr₁_lt_col : r₁ < r_col := by dsimp only [r_col]; linarith
  have hcol_lt_rs : r_col < r_star_m := by dsimp only [r_col]; linarith
  have hcol_pos : 0 < r_col := hr₁_pos.trans hr₁_lt_col
  have hrs_pos : 0 < r_star_m := hcol_pos.trans hcol_lt_rs
  have hrmid_pos : 0 < r_mid := hrs_pos.trans hrs_lt_mid
  let a : ℝ := (r_star_m + r_mid) / (1 + r_star_m * r_mid)
  have ha_pos : 0 < a := div_pos (by linarith) (by positivity)
  have ha_lt1 : a < 1 := by dsimp only [a]; rw [div_lt_one (by positivity)]; nlinarith only [hrs_pos, hrmid_pos, hrs_lt_mid, hrmid_lt1]
  have hrmid_lt_a : r_mid < a := by
    dsimp only [a]; rw [lt_div_iff₀ (by positivity)]
    have h1 : 0 < r_star_m * (1 - r_mid ^ 2) := mul_pos hrs_pos (by nlinarith only [hrmid_pos, hrmid_lt1])
    linarith only [h1]
  let r_back : ℝ := (r_col + a) / (1 + a * r_col)
  have hrback_lt1 : r_back < 1 := by
    dsimp only [r_back]; rw [div_lt_one (by positivity)]
    have hcol1 : r_col < 1 := hcol_lt_rs.trans (hrs_lt_mid.trans hrmid_lt1)
    nlinarith only [hcol_pos, ha_pos, hcol1, ha_lt1]
  let r_in : ℝ := (1 + max r_mid r_back) / 2
  have hmax_lt1 : max r_mid r_back < 1 := max_lt hrmid_lt1 hrback_lt1
  have hrmid_lt_in : r_mid < r_in :=
    (le_max_left r_mid r_back).trans_lt (by dsimp only [r_in]; linarith only [hmax_lt1])
  have hrback_lt_in : r_back < r_in :=
    (le_max_right r_mid r_back).trans_lt (by dsimp only [r_in]; linarith only [hmax_lt1])
  have hrin_lt1 : r_in < 1 := by dsimp only [r_in]; linarith only [hmax_lt1]
  have hrin_pos : 0 < r_in := hrmid_pos.trans hrmid_lt_in
  let r_fwd : ℝ := (r_in + a) / (1 + a * r_in)
  have hrfwd_lt1 : r_fwd < 1 := by dsimp only [r_fwd]; rw [div_lt_one (by positivity)]; nlinarith only [hrin_pos, ha_pos, hrin_lt1, ha_lt1]
  let r_cut : ℝ := (1 + r_fwd) / 2
  have hrfwd_lt_cut : r_fwd < r_cut := by dsimp only [r_cut]; linarith only [hrfwd_lt1]
  have hrcut_lt1 : r_cut < 1 := by dsimp only [r_cut]; linarith only [hrfwd_lt1]
  have hrcut_pos : 0 < r_cut := (div_pos (by linarith only [hrin_pos, ha_pos]) (by positivity)).trans hrfwd_lt_cut
  obtain ⟨ε_step, hεs0, hεs1, hHalf⟩ := mobiusStepDisp_exists_half_lip hrcut_pos hrcut_lt1
  obtain ⟨N, ε_star, hN1, hεst0, hεst_le, hASeq_a⟩ :=
    mobiusASeq_reaches ha_pos ha_lt1 hεs0 (hεs1.trans_lt (by norm_num))
  have hεst_q : ε_star ≤ 1 / 4 := hεst_le.trans hεs1
  have hHalf_st : ∀ s, 0 ≤ s → s ≤ ε_star → ∀ w : Euc 2, ‖fderiv ℝ (mobiusStepDisp r_cut s) w‖ ≤ 1 / 2 :=
    fun s hs0 hsl => hHalf s hs0 (hsl.trans hεst_le)
  let χ : Euc 2 → ℝ := fun q => fingerFlatBump (r_x0 / 3) r_x0 (q 0) * fingerFlatBump s_lo s_hi (q 1)
  have hχ_bounds : ∀ q : Euc 2, 0 ≤ χ q ∧ χ q ≤ 1 := fun q => by
    have h1 := fingerFlatBump_bounds (r_x0 / 3) r_x0 (q 0)
    have h2 := fingerFlatBump_bounds s_lo s_hi (q 1)
    exact ⟨mul_nonneg h1.1 h2.1, by nlinarith only [h1.1, h1.2, h2.1, h2.2]⟩
  obtain ⟨Ψ1, hΨ1_eq⟩ := childALead07_exists_stepDiffeo4D hrcut_pos hrcut_lt1 hεst0 hεst_q hHalf_st
  let ΨN : SmoothEucDiffeo 4 := childALead07_diffeoIterate Ψ1 N
  let Sc2 : SmoothEucDiffeo 2 :=
    { toEquiv :=
        { toFun := fun v => R_supp • v
          invFun := fun v => R_supp⁻¹ • v
          left_inv := fun v => by simp [smul_smul, inv_mul_cancel₀ hRsupp_pos.ne']
          right_inv := fun v => by simp [smul_smul, mul_inv_cancel₀ hRsupp_pos.ne'] }
      contDiff_toFun := contDiff_const.smul contDiff_id
      contDiff_invFun := contDiff_const.smul contDiff_id }
  let Sc : SmoothEucDiffeo 4 := Sc2.v3NormalLift
  let Φ : SmoothEucDiffeo 4 := (Sc.symm.trans ΨN).trans Sc
  have hΨ1_iter : ∀ k : ℕ, ∀ z : Euc 4,
      Ψ1.toEquiv^[k] z = euc2ProdToEuc4 (euc4FstCLM z, (fmStepFib r_cut (χ (euc4FstCLM z) * ε_star))^[k] (euc4SndCLM z)) := by
    intro k
    induction k with
    | zero => intro z; exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply', ih z, hΨ1_eq, Function.iterate_succ_apply']
      have h1 : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, (fmStepFib r_cut (χ (euc4FstCLM z) * ε_star))^[k] (euc4SndCLM z))) =
          euc4FstCLM z := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z, (fmStepFib r_cut (χ (euc4FstCLM z) * ε_star))^[k] (euc4SndCLM z))) =
          (fmStepFib r_cut (χ (euc4FstCLM z) * ε_star))^[k] (euc4SndCLM z) := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, h2]; rfl
  have hΦ_apply : ∀ z : Euc 4,
      Φ.toEquiv z = euc2ProdToEuc4 (euc4FstCLM z,
        R_supp • ((fmStepFib r_cut (χ (euc4FstCLM z) * ε_star))^[N] (R_supp⁻¹ • euc4SndCLM z))) := fun z => by
    change Sc.toEquiv (ΨN.toEquiv (Sc.symm.toEquiv z)) = _
    dsimp only [ΨN]; rw [childALead07_diffeoIterate_apply, hΨ1_iter]
    have h1 : euc4FstCLM (Sc.symm.toEquiv z) = euc4FstCLM z := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : euc4SndCLM (Sc.symm.toEquiv z) = R_supp⁻¹ • euc4SndCLM z := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    rw [h1, h2]
    change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 _), R_supp • euc4SndCLM (euc2ProdToEuc4 _)) = _
    have h3 : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z,
        (fmStepFib r_cut (χ (euc4FstCLM z) * ε_star))^[N] (R_supp⁻¹ • euc4SndCLM z))) = euc4FstCLM z := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h4 : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z,
        (fmStepFib r_cut (χ (euc4FstCLM z) * ε_star))^[N] (R_supp⁻¹ • euc4SndCLM z))) =
        (fmStepFib r_cut (χ (euc4FstCLM z) * ε_star))^[N] (R_supp⁻¹ • euc4SndCLM z) := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h3, h4]
  have hStep_exact : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ w : Euc 2, ‖w‖ ≤ r_in →
      (fmStepFib r_cut (t * ε_star))^[N] w = mobius2D (mobiusASeq N (t * ε_star)) w :=
    fun t ht0 ht1 w hw => fm_step_exact hN1 hrcut_pos hrcut_lt1 hrin_lt1 ha_lt1 hεst0 hεst_q hASeq_a hrfwd_lt_cut ht0 ht1 le_rfl hw
  have hStepN_inj : ∀ q : Euc 2, Function.Injective ((fmStepFib r_cut (χ q * ε_star))^[N]) := by
    intro q w₁ w₂ hEq
    have hEq4 : ΨN.toEquiv (euc2ProdToEuc4 (q, w₁)) = ΨN.toEquiv (euc2ProdToEuc4 (q, w₂)) := by
      dsimp only [ΨN]; rw [childALead07_diffeoIterate_apply, childALead07_diffeoIterate_apply, hΨ1_iter, hΨ1_iter]
      have h1 : euc4FstCLM (euc2ProdToEuc4 (q, w₁)) = q := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4SndCLM (euc2ProdToEuc4 (q, w₁)) = w₁ := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h3 : euc4FstCLM (euc2ProdToEuc4 (q, w₂)) = q := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h4 : euc4SndCLM (euc2ProdToEuc4 (q, w₂)) = w₂ := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, h2, h3, h4, hEq]
    simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4SndCLM (ΨN.toEquiv.injective hEq4)
  obtain ⟨invB, hinvB_cd, hinvB_prop, hinvB_left⟩ := fingerFlatBump_exists_smooth_inv hlo hlh
  let fA : ℝ → ℝ := fun t => mobiusASeq N (t * ε_star)
  have hfA_cd : ContDiffOn ℝ ∞ fA (Ioo (-1) 2) :=
    (mobiusASeq_contDiffOn N).comp (contDiff_id.mul contDiff_const).contDiffOn fun t ht =>
      ⟨by nlinarith only [ht.1, hεst0, hεst_q], by nlinarith only [ht.2, hεst0, hεst_q]⟩
  have hfA_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv fA t := fun t ht => by
    have hts0 : 0 ≤ t * ε_star := mul_nonneg ht.1.le hεst0.le
    have hts1 : t * ε_star < 1 := by nlinarith only [ht.2, hεst0, hεst_q]
    have hd_a : DifferentiableAt ℝ (mobiusASeq N) (t * ε_star) :=
      ((mobiusASeq_contDiffOn N).contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith only [hts0], hts1⟩)).differentiableAt (by simp)
    have hcomp : HasDerivAt fA (deriv (mobiusASeq N) (t * ε_star) * ε_star) t :=
      hd_a.hasDerivAt.comp t (by simpa using (hasDerivAt_id t).mul_const ε_star)
    rw [hcomp.deriv]; exact mul_pos (mobiusASeq_deriv_pos hN1 hts0 hts1) hεst0
  obtain ⟨invA, hinvA_cd, hinvA_prop, hinvA_left⟩ :=
    childALead07_exists_smooth_inv_Ioo_inc (c := 0) (d := a) zero_lt_one
      (hfA_cd.mono fun t ht => ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)
      (hfA_cd.continuousOn.mono fun t ht => ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)
      hfA_deriv (by simp [fA, mobiusASeq_zero]) (by simp [fA, hASeq_a])
  let R_mid : ℝ := R_supp * r_mid
  let R_col : ℝ := R_supp * r_col
  let r_star : ℝ := invB (invA r_mid)
  have ht_star : invA r_mid ∈ Ioo (0 : ℝ) 1 := (hinvA_prop r_mid ⟨hrmid_pos, hrmid_lt_a⟩).1
  have hr_star_mem : r_star ∈ Ioo s_lo s_hi := (hinvB_prop _ ht_star).1
  let x1Plus : Euc 2 → ℝ := fun v => invB (invA (mobiusChordSInv r_mid (R_supp⁻¹ • v)))
  let yPlus : Euc 2 → ℝ := fun v => R_supp * mobiusChordYInv r_mid (R_supp⁻¹ • v)
  have hnorm_sc : ∀ v : Euc 2, ‖R_supp⁻¹ • v‖ = R_supp⁻¹ * ‖v‖ := fun v => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRsupp_pos.le)]
  have hv_to_rcol : ∀ v : Euc 2, ‖v‖ ≤ R_col → ‖R_supp⁻¹ • v‖ ≤ r_col := fun v hv => by
    rw [hnorm_sc, inv_mul_le_iff₀ hRsupp_pos]; exact hv
  have hx1Plus_band : ∀ v : Euc 2, ‖v‖ ≤ R_col → s_lo < x1Plus v ∧ x1Plus v < s_hi := fun v hv => by
    obtain ⟨hs0, hsa, _⟩ := mobiusChordSInv_bounds hcol_pos hcol_lt_rs hrs_lt_mid hrmid_lt1 (hv_to_rcol v hv)
    exact (hinvB_prop _ (hinvA_prop _ ⟨hs0, hsa⟩).1).1
  have hsc_cd : ContDiff ℝ ∞ (fun v : Euc 2 => R_supp⁻¹ • v) :=
    (R_supp⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)).contDiff
  have hx1Plus_cd : ContDiffOn ℝ ∞ x1Plus (Metric.closedBall (0 : Euc 2) R_col) := by
    have hs_cd : ContDiffOn ℝ ∞ (fun v : Euc 2 => mobiusChordSInv r_mid (R_supp⁻¹ • v))
        (Metric.closedBall (0 : Euc 2) R_col) :=
      (mobiusChordSInv_contDiffOn hrmid_pos hrmid_lt1).comp hsc_cd.contDiffOn fun v hv =>
        mem_ball_zero_iff.mpr ((hv_to_rcol v (mem_closedBall_zero_iff.mp hv)).trans_lt
          (hcol_lt_rs.trans (hrs_lt_mid.trans hrmid_lt1)))
    have hA_cd : ContDiffOn ℝ ∞ (fun v : Euc 2 => invA (mobiusChordSInv r_mid (R_supp⁻¹ • v)))
        (Metric.closedBall (0 : Euc 2) R_col) :=
      hinvA_cd.comp hs_cd fun v hv => by
        obtain ⟨hs0, hsa, _⟩ := mobiusChordSInv_bounds hcol_pos hcol_lt_rs hrs_lt_mid hrmid_lt1
          (hv_to_rcol v (mem_closedBall_zero_iff.mp hv))
        exact ⟨hs0, hsa⟩
    exact hinvB_cd.comp hA_cd fun v hv => by
      obtain ⟨hs0, hsa, _⟩ := mobiusChordSInv_bounds hcol_pos hcol_lt_rs hrs_lt_mid hrmid_lt1
        (hv_to_rcol v (mem_closedBall_zero_iff.mp hv))
      exact (hinvA_prop _ ⟨hs0, hsa⟩).1
  have hyPlus_cd : ContDiffOn ℝ ∞ yPlus (Metric.closedBall (0 : Euc 2) R_col) :=
    contDiffOn_const.mul ((mobiusChordYInv_contDiffOn hcol_pos hcol_lt_rs hrs_lt_mid hrmid_lt1).comp
      hsc_cd.contDiffOn fun v hv =>
        mem_closedBall_zero_iff.mpr (hv_to_rcol v (mem_closedBall_zero_iff.mp hv)))
  have hχ_sheet : ∀ u₁ : ℝ, χ (WithLp.toLp 2 ![0, u₁]) = fingerFlatBump s_lo s_hi u₁ := fun u₁ => by
    dsimp only [χ]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [fingerFlatBump_eq_one (by linarith only [hrx]) (by linarith only [hrx]) (by simp; linarith only [hrx]), one_mul]
  have hChord_in_rin : ∀ w : Euc 2, ‖w‖ ≤ r_col →
      ‖(WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w] : Euc 2)‖ ≤ r_in :=
    fun w hw => fm_chord_in_rin hcol_pos hcol_lt_rs hrs_lt_mid hrmid_lt1 hrback_lt_in hw
  have hSheet_param_aux : ∀ (sgn : Bool) (v : Euc 2), ‖v‖ ≤ R_col →
      let x1 := if sgn then x1Plus v else -x1Plus v
      Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, x1], WithLp.toLp 2 ![R_mid, yPlus v])) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![0, x1], v) := by
    intro sgn v hv x1
    have hsc : ‖R_supp⁻¹ • v‖ ≤ r_col := hv_to_rcol v hv
    obtain ⟨hs0, hsa, hmob⟩ := mobiusChordSInv_bounds hcol_pos hcol_lt_rs hrs_lt_mid hrmid_lt1 hsc
    rw [hΦ_apply]
    have h1 : euc4FstCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![0, x1], WithLp.toLp 2 ![R_mid, yPlus v])) =
        WithLp.toLp 2 ![0, x1] := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![0, x1], WithLp.toLp 2 ![R_mid, yPlus v])) =
        WithLp.toLp 2 ![R_mid, yPlus v] := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1, h2, hχ_sheet]
    have hbump_eq : fingerFlatBump s_lo s_hi x1 = invA (mobiusChordSInv r_mid (R_supp⁻¹ • v)) := by
      cases sgn
      · dsimp only [x1]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [fingerFlatBump_even]; exact (hinvB_prop _ (hinvA_prop _ ⟨hs0, hsa⟩).1).2
      · dsimp only [x1]; simp only [↓reduceIte]; exact (hinvB_prop _ (hinvA_prop _ ⟨hs0, hsa⟩).1).2
    rw [hbump_eq]
    have ht_mem := (hinvA_prop _ ⟨hs0, hsa⟩).1
    have hvec : R_supp⁻¹ • (WithLp.toLp 2 ![R_mid, yPlus v] : Euc 2) =
        WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid (R_supp⁻¹ • v)] := by
      ext i; fin_cases i
      · simp [R_mid, inv_mul_cancel_left₀ hRsupp_pos.ne']
      · simp [yPlus, inv_mul_cancel_left₀ hRsupp_pos.ne']
    rw [hvec, hStep_exact _ ht_mem.1.le ht_mem.2.le _ (hChord_in_rin _ hsc)]
    have hA_eq : mobiusASeq N (invA (mobiusChordSInv r_mid (R_supp⁻¹ • v)) * ε_star) =
        mobiusChordSInv r_mid (R_supp⁻¹ • v) := (hinvA_prop _ ⟨hs0, hsa⟩).2
    rw [hA_eq, hmob, smul_smul, mul_inv_cancel₀ hRsupp_pos.ne', one_smul]
  have hSheet_plus : ∀ v : Euc 2, ‖v‖ ≤ R_col →
      Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, x1Plus v], WithLp.toLp 2 ![R_mid, yPlus v])) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![0, x1Plus v], v) := fun v hv => by
    simpa using hSheet_param_aux true v hv
  have hSheet_minus : ∀ v : Euc 2, ‖v‖ ≤ R_col →
      Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, -x1Plus v], WithLp.toLp 2 ![R_mid, yPlus v])) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![0, -x1Plus v], v) := fun v hv => by
    simpa using hSheet_param_aux false v hv
  have hPre_iff : ∀ R : ℝ, 0 < R → R ≤ R_col → ∀ u₁ u₂ : ℝ,
      ‖euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![R_mid, u₂])))‖ ≤ R ↔
        (∃ v : Euc 2, ‖v‖ ≤ R ∧ u₁ = x1Plus v ∧ u₂ = yPlus v) ∨
        (∃ v : Euc 2, ‖v‖ ≤ R ∧ u₁ = -x1Plus v ∧ u₂ = yPlus v) := by
    intro R hR0 hR_col u₁ u₂
    constructor
    · intro hle
      let q : Euc 2 := WithLp.toLp 2 ![0, u₁]
      let w₀ : Euc 2 := WithLp.toLp 2 ![r_mid, R_supp⁻¹ * u₂]
      let v : Euc 2 := euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (q, WithLp.toLp 2 ![R_mid, u₂])))
      have hv_col : ‖v‖ ≤ R_col := hle.trans hR_col
      have hw_v : R_supp⁻¹ • v = (fmStepFib r_cut (fingerFlatBump s_lo s_hi u₁ * ε_star))^[N] w₀ := by
        dsimp only [v]; rw [hΦ_apply]
        have h1 : euc4FstCLM (euc2ProdToEuc4 (q, WithLp.toLp 2 ![R_mid, u₂])) = q := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h2 : euc4SndCLM (euc2ProdToEuc4 (q, WithLp.toLp 2 ![R_mid, u₂])) = WithLp.toLp 2 ![R_mid, u₂] := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h3 : euc4SndCLM (euc2ProdToEuc4 (q, R_supp • ((fmStepFib r_cut (χ q * ε_star))^[N] (R_supp⁻¹ • WithLp.toLp 2 ![R_mid, u₂])))) =
            R_supp • ((fmStepFib r_cut (χ q * ε_star))^[N] (R_supp⁻¹ • WithLp.toLp 2 ![R_mid, u₂])) := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [h1, h2, h3, hχ_sheet, smul_smul, inv_mul_cancel₀ hRsupp_pos.ne', one_smul]
        congr 2; ext i; fin_cases i
        · simp [w₀, R_mid, inv_mul_cancel_left₀ hRsupp_pos.ne']
        · simp [w₀]
      let t := fingerFlatBump s_lo s_hi u₁
      have ht_b := fingerFlatBump_bounds s_lo s_hi u₁
      let s_b := mobiusASeq N (t * ε_star)
      have hts0 : 0 ≤ t * ε_star := mul_nonneg ht_b.1 hεst0.le
      have hts_le : t * ε_star ≤ ε_star := mul_le_of_le_one_left hεst0.le ht_b.2
      have hts1 : t * ε_star < 1 := by linarith only [hts_le, hεst_q]
      have hsb_b := mobiusASeq_bounds N hts0 hts1
      have hsb_le_a : s_b ≤ a := by
        have hmono_s : StrictMonoOn (mobiusASeq N) (Icc 0 ε_star) :=
          strictMonoOn_of_deriv_pos (convex_Icc 0 ε_star)
            ((mobiusASeq_contDiffOn N).continuousOn.mono fun x hx => ⟨by linarith only [hx.1], by linarith only [hx.2, hεst_q]⟩)
            (fun x hx => by rw [interior_Icc] at hx; exact mobiusASeq_deriv_pos hN1 hx.1.le (by linarith only [hx.2, hεst_q]))
        simpa [s_b, hASeq_a] using hmono_s.monotoneOn ⟨hts0, hts_le⟩ ⟨hεst0.le, le_rfl⟩ hts_le
      let w_pre : Euc 2 := mobius2D (-s_b) (R_supp⁻¹ • v)
      have hsc_v : ‖R_supp⁻¹ • v‖ ≤ r_col := hv_to_rcol v hv_col
      have hwpre_in : ‖w_pre‖ ≤ r_in := by
        have hcol1 : r_col < 1 := hcol_lt_rs.trans (hrs_lt_mid.trans hrmid_lt1)
        have h1 := mobius2D_norm_le (s := -s_b) (w := R_supp⁻¹ • v)
          (by rw [abs_neg, abs_of_nonneg hsb_b.1]; exact hsb_b.2) (hsc_v.trans hcol1.le)
        rw [abs_neg, abs_of_nonneg hsb_b.1] at h1
        have h2 : (‖R_supp⁻¹ • v‖ + s_b) / (1 + s_b * ‖R_supp⁻¹ • v‖) ≤ r_back := by
          dsimp only [r_back]
          have hd1 : 0 < 1 + s_b * ‖R_supp⁻¹ • v‖ := by
            linarith only [mul_nonneg hsb_b.1 (norm_nonneg (R_supp⁻¹ • v))]
          have hd2 : 0 < 1 + a * r_col := by positivity
          rw [div_le_div_iff₀ hd1 hd2]
          have hdiff : (r_col + a) * (1 + s_b * ‖R_supp⁻¹ • v‖) -
              (‖R_supp⁻¹ • v‖ + s_b) * (1 + a * r_col) =
              (r_col - ‖R_supp⁻¹ • v‖) * (1 - a * s_b) +
              (a - s_b) * (1 - r_col * ‖R_supp⁻¹ • v‖) := by ring
          have hnn1 : 0 ≤ (r_col - ‖R_supp⁻¹ • v‖) * (1 - a * s_b) :=
            mul_nonneg (sub_nonneg.mpr hsc_v) (by nlinarith only [ha_pos, ha_lt1, hsb_b.1, hsb_b.2])
          have hnn2 : 0 ≤ (a - s_b) * (1 - r_col * ‖R_supp⁻¹ • v‖) :=
            mul_nonneg (sub_nonneg.mpr hsb_le_a) (by nlinarith only [hcol_pos, hcol1, hsc_v, norm_nonneg (R_supp⁻¹ • v)])
          linarith only [hdiff, hnn1, hnn2]
        exact (h1.trans h2).trans hrback_lt_in.le
      have hStep_wpre : (fmStepFib r_cut (t * ε_star))^[N] w_pre = R_supp⁻¹ • v := by
        rw [hStep_exact t ht_b.1 ht_b.2 w_pre hwpre_in]
        change mobius2D s_b (mobius2D (-s_b) (R_supp⁻¹ • v)) = _
        rw [mobius2D_comp (by rw [abs_of_nonneg hsb_b.1]; exact hsb_b.2)
          (by rw [abs_neg, abs_of_nonneg hsb_b.1]; exact hsb_b.2)
          (hsc_v.trans_lt (hcol_lt_rs.trans (hrs_lt_mid.trans hrmid_lt1)))]
        have h0 : (s_b + -s_b) / (1 + s_b * -s_b) = 0 := by ring
        rw [h0, mobius2D_zero]
      have hw0_eq : w₀ = w_pre := by
        apply hStepN_inj q; rw [hχ_sheet]; exact hw_v.symm.trans hStep_wpre.symm
      have hsb_eq : s_b = mobiusChordSInv r_mid (R_supp⁻¹ • v) :=
        fm_sb_eq_chordSInv hcol_pos hcol_lt_rs hrs_lt_mid hrmid_lt1 hrin_lt1 hsb_b.1 hsb_b.2
          hsc_v rfl hw0_eq (hChord_in_rin _ hsc_v)
      obtain ⟨hs0, hsa, _⟩ := mobiusChordSInv_bounds hcol_pos hcol_lt_rs hrs_lt_mid hrmid_lt1 hsc_v
      have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne ht_b.1 fun h => by
          have : s_b = 0 := by dsimp only [s_b]; rw [← h, zero_mul, mobiusASeq_zero]
          linarith only [this, hsb_eq, hs0],
          lt_of_le_of_ne ht_b.2 fun h => by
          have : s_b = a := by dsimp only [s_b]; rw [h, one_mul, hASeq_a]
          linarith only [this, hsb_eq, hsa]⟩
      have ht_eq : t = invA (mobiusChordSInv r_mid (R_supp⁻¹ • v)) := by
        rw [← hsb_eq]; exact (hinvA_left t ht_ioo).symm
      have hu2_eq : u₂ = yPlus v := by
        have hc1 := congrArg (fun z : Euc 2 => z 1) hw0_eq
        change R_supp⁻¹ * u₂ = ((R_supp⁻¹ • v) 1 * (1 - (-s_b) ^ 2)) /
            ((1 - -s_b * (R_supp⁻¹ • v) 0) ^ 2 + (-s_b * (R_supp⁻¹ • v) 1) ^ 2) at hc1
        dsimp only [yPlus, mobiusChordYInv]; rw [← hsb_eq]
        have h1 : R_supp⁻¹ * u₂ = ((R_supp⁻¹ • v) 1 * (1 - s_b ^ 2)) /
            ((1 + s_b * (R_supp⁻¹ • v) 0) ^ 2 + (s_b * (R_supp⁻¹ • v) 1) ^ 2) := by
          convert hc1 using 2 <;> ring
        calc u₂ = R_supp * (R_supp⁻¹ * u₂) := by rw [← mul_assoc, mul_inv_cancel₀ hRsupp_pos.ne', one_mul]
          _ = _ := by rw [h1]
      have hu1_abs : |u₁| ∈ Ioo s_lo s_hi := by
        refine ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
        · have : t = 1 := fingerFlatBump_eq_one hlo hlh h; linarith only [this, ht_ioo.2]
        · have : t = 0 := fingerFlatBump_eq_zero hlo hlh h; linarith only [this, ht_ioo.1]
      have habs_eq : |u₁| = x1Plus v := by
        dsimp only [x1Plus]; rw [← ht_eq]
        have hb_abs : fingerFlatBump s_lo s_hi |u₁| = t := by
          rcases le_or_gt 0 u₁ with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, fingerFlatBump_even]
        rw [← hb_abs]; exact (hinvB_left |u₁| hu1_abs).symm
      rcases le_or_gt 0 u₁ with h | h
      · left; exact ⟨v, hle, by rw [← abs_of_nonneg h, habs_eq], hu2_eq⟩
      · right; exact ⟨v, hle, by rw [← neg_neg u₁, ← abs_of_neg h, habs_eq], hu2_eq⟩
    · rintro (⟨v, hv, rfl, rfl⟩ | ⟨v, hv, rfl, rfl⟩)
      · rw [hSheet_plus v (hv.trans hR_col)]; simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hv
      · rw [hSheet_minus v (hv.trans hR_col)]; simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hv
  have hDisjWall : ∀ u₁ u₂ : ℝ,
      let z := Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![R_mid, u₂]))
      ¬ (z 1 = 0 ∧ z 3 = 0 ∧ -(1 + ε₁) ≤ z 2) := by
    intro u₁ u₂ z ⟨hz1, hz3, hz2⟩
    have hu1 : u₁ = 0 := by
      have hp := congrArg (fun q : Euc 2 => q 1) (by
        dsimp only [z]; rw [hΦ_apply]
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4] : euc4FstCLM z = WithLp.toLp 2 ![0, u₁])
      simpa [euc4FstCLM, euc4ToEuc2Prod] using (hz1.symm.trans hp).symm
    subst hu1
    have hu2 : u₂ = 0 := by
      have hz3' : (R_supp • (fmStepFib r_cut (1 * ε_star))^[N] (R_supp⁻¹ • WithLp.toLp 2 ![R_mid, u₂])) 1 = 0 := by
        dsimp only [z] at hz3; rw [hΦ_apply] at hz3
        have h1 : euc4FstCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![R_mid, u₂])) = WithLp.toLp 2 ![0, 0] := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h2 : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![R_mid, u₂])) = WithLp.toLp 2 ![R_mid, u₂] := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [h1, h2, hχ_sheet, fingerFlatBump_eq_one hlo hlh (by simp; linarith only [hlo])] at hz3
        simpa [euc2ProdToEuc4] using hz3
      have h0 : ((fmStepFib r_cut (1 * ε_star))^[N] (R_supp⁻¹ • WithLp.toLp 2 ![R_mid, u₂])) 1 = 0 := by
        simp only [PiLp.smul_apply, smul_eq_mul] at hz3'
        exact (mul_eq_zero.mp hz3').resolve_left hRsupp_pos.ne'
      rw [fm_stepN_v1_zero (by linarith only [hεst0]) (by linarith only [hεst_q]) N] at h0
      change R_supp⁻¹ * u₂ = 0 at h0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hRsupp_pos.ne')
    subst hu2
    have hz2_eq : z 2 = -(R_supp * r_star_m) := by
      dsimp only [z]; rw [hΦ_apply]
      have h1 : euc4FstCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![R_mid, 0])) = WithLp.toLp 2 ![0, 0] := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![R_mid, 0])) = WithLp.toLp 2 ![R_mid, 0] := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, h2, hχ_sheet, fingerFlatBump_eq_one hlo hlh (by simp; linarith only [hlo])]
      have hvec : R_supp⁻¹ • (WithLp.toLp 2 ![R_mid, (0 : ℝ)] : Euc 2) = WithLp.toLp 2 ![r_mid, 0] := by
        ext i; fin_cases i
        · simp [R_mid, inv_mul_cancel_left₀ hRsupp_pos.ne']
        · simp
      have hnorm_m : ‖(WithLp.toLp 2 ![r_mid, (0 : ℝ)] : Euc 2)‖ ≤ r_in := by
        have hsq := childALead07_euc2_norm_sq (WithLp.toLp 2 ![r_mid, (0 : ℝ)])
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero] at hsq
        nlinarith only [hsq, hrmid_pos, hrmid_lt_in, norm_nonneg (WithLp.toLp 2 ![r_mid, (0 : ℝ)] : Euc 2)]
      rw [hvec, hStep_exact 1 zero_le_one le_rfl _ hnorm_m, one_mul, hASeq_a]
      change R_supp * (((r_mid - a) * (1 - a * r_mid) - a * (0 : ℝ) ^ 2) /
          ((1 - a * r_mid) ^ 2 + (a * 0) ^ 2)) = -(R_supp * r_star_m)
      have h1ar : 1 - a * r_mid ≠ 0 := by nlinarith only [ha_pos, ha_lt1, hrmid_pos, hrmid_lt1]
      have h1_sr : 1 + r_star_m * r_mid ≠ 0 := by positivity
      have hfrac : ((r_mid - a) * (1 - a * r_mid) - a * (0 : ℝ) ^ 2) / ((1 - a * r_mid) ^ 2 + (a * 0) ^ 2) = -r_star_m := by
        rw [show (1 - a * r_mid) ^ 2 + (a * (0 : ℝ)) ^ 2 = (1 - a * r_mid) ^ 2 by ring,
            show (r_mid - a) * (1 - a * r_mid) - a * (0 : ℝ) ^ 2 = (r_mid - a) * (1 - a * r_mid) by ring,
            div_eq_iff (pow_ne_zero 2 h1ar)]
        have hlin : r_mid - a = -r_star_m * (1 - a * r_mid) := by
          apply mul_right_cancel₀ h1_sr
          have ha_mul : a * (1 + r_star_m * r_mid) = r_star_m + r_mid := div_mul_cancel₀ _ h1_sr
          linear_combination -(1 + r_star_m * r_mid) * ha_mul
        linear_combination (1 - a * r_mid) * hlin
      rw [hfrac]; ring
    have hlt : R_supp * r₁ < R_supp * r_star_m := mul_lt_mul_of_pos_left hr₁_lt_rs hRsupp_pos
    have hr1_eq : R_supp * r₁ = 1 + ε₁ := mul_div_cancel₀ _ hRsupp_pos.ne'
    linarith only [hz2, hz2_eq, hlt, hr1_eq]
  have hCoreHits : ∀ u₁ u₂ : ℝ,
      euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![R_mid, u₂]))) = 0 ↔
        (u₁ = r_star ∧ u₂ = 0) ∨ (u₁ = -r_star ∧ u₂ = 0) := by
    intro u₁ u₂
    constructor
    · intro h0
      have hle : ‖euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![R_mid, u₂])))‖ ≤ R_col := by
        rw [h0, norm_zero]; positivity
      rcases (hPre_iff R_col (mul_pos hRsupp_pos hcol_pos) le_rfl u₁ u₂).mp hle with
        ⟨v, hv, rfl, rfl⟩ | ⟨v, hv, rfl, rfl⟩
      · rw [hSheet_plus v hv] at h0
        have hv0 : v = 0 := by simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h0
        subst hv0; left; exact ⟨by simp [x1Plus, r_star, mobiusChordSInv_zero], by simp [yPlus, mobiusChordYInv_zero]⟩
      · rw [hSheet_minus v hv] at h0
        have hv0 : v = 0 := by simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h0
        subst hv0; right; exact ⟨by simp [x1Plus, r_star, mobiusChordSInv_zero], by simp [yPlus, mobiusChordYInv_zero]⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · have h := hSheet_plus 0 (by rw [norm_zero]; positivity)
        have h1 : x1Plus 0 = r_star := by simp [x1Plus, r_star, mobiusChordSInv_zero]
        have h2 : yPlus 0 = 0 := by simp [yPlus, mobiusChordYInv_zero]
        rw [h1, h2] at h; rw [h]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      · have h := hSheet_minus 0 (by rw [norm_zero]; positivity)
        have h1 : x1Plus 0 = r_star := by simp [x1Plus, r_star, mobiusChordSInv_zero]
        have h2 : yPlus 0 = 0 := by simp [yPlus, mobiusChordYInv_zero]
        rw [h1, h2] at h; rw [h]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hTransv : ∀ (sgn : Bool),
      let u0 : ℝ := if sgn then r_star else -r_star
      let c₁ : ℝ := R_supp * (-(1 - r_mid ^ 2)⁻¹) * deriv fA (invA r_mid) * deriv (fingerFlatBump s_lo s_hi) u0
      let c₂ : ℝ := (1 - r_mid ^ 2)⁻¹
      HasFDerivAt
        (fun u : Euc 2 => euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u 0], WithLp.toLp 2 ![R_mid, u 1]))))
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ) |>.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi ![c₁ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
            c₂ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)]))
        (WithLp.toLp 2 ![u0, 0]) := by
    intro sgn u0 c₁ c₂
    let G_sh : Euc 2 → Euc 2 := fun u =>
      R_supp • mobius2D (fA (fingerFlatBump s_lo s_hi (u 0))) (WithLp.toLp 2 ![r_mid, R_supp⁻¹ * u 1])
    have hev : (fun u : Euc 2 => euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u 0], WithLp.toLp 2 ![R_mid, u 1])))) =ᶠ[𝓝 (WithLp.toLp 2 ![u0, 0])] G_sh := by
      let δ_n : ℝ := R_supp * (r_in - r_mid) / 2
      have hδn : 0 < δ_n := by dsimp only [δ_n]; exact div_pos (mul_pos hRsupp_pos (sub_pos.mpr hrmid_lt_in)) two_pos
      have hopen : IsOpen {u : Euc 2 | |u 1| < δ_n} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const
      filter_upwards [hopen.mem_nhds (by simp [hδn] : |(WithLp.toLp 2 ![u0, (0 : ℝ)] : Euc 2) 1| < δ_n)] with u hu
      rw [hΦ_apply]
      have h1 : euc4FstCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), u 0], WithLp.toLp 2 ![R_mid, u 1])) = WithLp.toLp 2 ![0, u 0] := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), u 0], WithLp.toLp 2 ![R_mid, u 1])) = WithLp.toLp 2 ![R_mid, u 1] := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h3 : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), u 0],
          R_supp • ((fmStepFib r_cut (χ (WithLp.toLp 2 ![0, u 0]) * ε_star))^[N] (R_supp⁻¹ • WithLp.toLp 2 ![R_mid, u 1])))) =
          R_supp • ((fmStepFib r_cut (χ (WithLp.toLp 2 ![0, u 0]) * ε_star))^[N] (R_supp⁻¹ • WithLp.toLp 2 ![R_mid, u 1])) := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, h2, h3, hχ_sheet]
      have hvec : R_supp⁻¹ • (WithLp.toLp 2 ![R_mid, u 1] : Euc 2) = WithLp.toLp 2 ![r_mid, R_supp⁻¹ * u 1] := by
        ext i; fin_cases i
        · simp [R_mid, inv_mul_cancel_left₀ hRsupp_pos.ne']
        · simp
      have hnorm_in : ‖(WithLp.toLp 2 ![r_mid, R_supp⁻¹ * u 1] : Euc 2)‖ ≤ r_in := by
        have hsq := childALead07_euc2_norm_sq (WithLp.toLp 2 ![r_mid, R_supp⁻¹ * u 1])
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
        have hru : |R_supp⁻¹ * u 1| < (r_in - r_mid) / 2 := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hRsupp_pos)]
          have : |u 1| < R_supp * ((r_in - r_mid) / 2) := by dsimp only [δ_n] at hu; linarith only [hu]
          rwa [inv_mul_lt_iff₀ hRsupp_pos]
        have hru_sq : (R_supp⁻¹ * u 1) ^ 2 < ((r_in - r_mid) / 2) ^ 2 := by
          nlinarith only [hru, sq_abs (R_supp⁻¹ * u 1), abs_nonneg (R_supp⁻¹ * u 1)]
        nlinarith only [hsq, hru_sq, hrmid_pos, hrmid_lt_in, norm_nonneg (WithLp.toLp 2 ![r_mid, R_supp⁻¹ * u 1] : Euc 2)]
      have hb := fingerFlatBump_bounds s_lo s_hi (u 0)
      rw [hvec, hStep_exact _ hb.1 hb.2 _ hnorm_in]
    have hb_u0 : fingerFlatBump s_lo s_hi u0 = invA r_mid := by
      cases sgn
      · dsimp only [u0]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [fingerFlatBump_even]; exact (hinvB_prop _ ht_star).2
      · dsimp only [u0]; simp only [↓reduceIte]; exact (hinvB_prop _ ht_star).2
    have hfa_u0 : fA (invA r_mid) = r_mid := (hinvA_prop r_mid ⟨hrmid_pos, hrmid_lt_a⟩).2
    exact (fm_transv_deriv hRsupp_pos hrmid_lt1 hrmid_pos ht_star hfA_cd hb_u0 hfa_u0).congr_of_eventuallyEq hev
  have hderiv_pos_sign : deriv (fingerFlatBump s_lo s_hi) r_star < 0 :=
    fingerFlatBump_deriv_neg hlo hlh hr_star_mem
  have hderiv_neg_sign : 0 < deriv (fingerFlatBump s_lo s_hi) (-r_star) := by
    have hev : fingerFlatBump s_lo s_hi ∘ Neg.neg = fingerFlatBump s_lo s_hi := funext (fingerFlatBump_even s_lo s_hi)
    have h1 := ((fingerFlatBump_contDiff s_lo s_hi).differentiable (by simp) (-r_star)).hasDerivAt.comp r_star (hasDerivAt_neg r_star)
    rw [hev] at h1
    have h2 : deriv (fingerFlatBump s_lo s_hi) r_star = -(deriv (fingerFlatBump s_lo s_hi) (-r_star)) := by simpa using h1.deriv
    linarith only [hderiv_pos_sign, h2]
  have hfa_dpos : 0 < deriv fA (invA r_mid) := hfA_deriv _ ht_star
  refine ⟨{
    R_mid := R_mid, R_col := R_col, R_supp := R_supp, r_star := r_star
    hR_bounds := ⟨by
      have : R_supp * r₁ < R_supp * r_col := mul_lt_mul_of_pos_left hr₁_lt_col hRsupp_pos
      rwa [mul_div_cancel₀ _ hRsupp_pos.ne'] at this,
      mul_lt_mul_of_pos_left (hcol_lt_rs.trans hrs_lt_mid) hRsupp_pos,
      by dsimp only [R_mid]; nlinarith only [hRsupp_pos, hrmid_lt1], hRsupp_lt_ext⟩
    hr_star := hr_star_mem, Φ := Φ
    supp_x0 := fun z hz => by
      rw [hΦ_apply]
      have hχ0 : χ (euc4FstCLM z) = 0 := by
        dsimp only [χ]
        rw [fingerFlatBump_eq_zero (by linarith only [hrx]) (by linarith only [hrx]) (by simpa [euc4FstCLM, euc4ToEuc2Prod] using hz), zero_mul]
      rw [hχ0, zero_mul]
      have hid : ∀ k : ℕ, (fmStepFib r_cut 0)^[k] (R_supp⁻¹ • euc4SndCLM z) = R_supp⁻¹ • euc4SndCLM z := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [fmStepFib, mobiusStepDisp_zero]
      rw [hid N, smul_smul, mul_inv_cancel₀ hRsupp_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    supp_x1 := fun z hz => by
      rw [hΦ_apply]
      have hχ0 : χ (euc4FstCLM z) = 0 := by
        dsimp only [χ]
        rw [fingerFlatBump_eq_zero hlo hlh (by simpa [euc4FstCLM, euc4ToEuc2Prod] using hz), mul_zero]
      rw [hχ0, zero_mul]
      have hid : ∀ k : ℕ, (fmStepFib r_cut 0)^[k] (R_supp⁻¹ • euc4SndCLM z) = R_supp⁻¹ • euc4SndCLM z := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [fmStepFib, mobiusStepDisp_zero]
      rw [hid N, smul_smul, mul_inv_cancel₀ hRsupp_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    supp_v := fun z hz => by
      rw [hΦ_apply]
      have hw1 : 1 ≤ ‖R_supp⁻¹ • euc4SndCLM z‖ := by
        rw [hnorm_sc]; exact (le_inv_mul_iff₀ hRsupp_pos).mpr (by linarith only [hz])
      have hid : ∀ k : ℕ, (fmStepFib r_cut (χ (euc4FstCLM z) * ε_star))^[k] (R_supp⁻¹ • euc4SndCLM z) =
          R_supp⁻¹ • euc4SndCLM z := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih]
          simp [fmStepFib, mobiusStepDisp_eq_zero_of_ge_one hrcut_pos hrcut_lt1 _ hw1]
      rw [hid N, smul_smul, mul_inv_cancel₀ hRsupp_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    preserves_base := fun z => by
      rw [hΦ_apply]; change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    preserves_v1_zero := fun z => by
      rw [hΦ_apply]
      have hb := hχ_bounds (euc4FstCLM z)
      have h0 : 0 ≤ χ (euc4FstCLM z) * ε_star := mul_nonneg hb.1 hεst0.le
      have hl : χ (euc4FstCLM z) * ε_star ≤ 1 / 4 := (mul_le_of_le_one_left hεst0.le hb.2).trans hεst_q
      change R_supp * ((fmStepFib r_cut (χ (euc4FstCLM z) * ε_star))^[N] (R_supp⁻¹ • euc4SndCLM z)) 1 = 0 ↔ z 3 = 0
      rw [mul_eq_zero, or_iff_right hRsupp_pos.ne', fm_stepN_v1_zero h0 hl N]
      change R_supp⁻¹ * z 3 = 0 ↔ z 3 = 0
      rw [mul_eq_zero, or_iff_right (inv_ne_zero hRsupp_pos.ne')]
    sheet_disj_wall := hDisjWall, sheet_core_hits_iff := hCoreHits
    sheet_core_transv_pos :=
      ⟨R_supp * (-(1 - r_mid ^ 2)⁻¹) * deriv fA (invA r_mid) * deriv (fingerFlatBump s_lo s_hi) r_star,
        (1 - r_mid ^ 2)⁻¹, by
      have h1 : 0 < (1 - r_mid ^ 2)⁻¹ := inv_pos.mpr (by nlinarith only [hrmid_pos, hrmid_lt1])
      have h2 : 0 < -(deriv (fingerFlatBump s_lo s_hi) r_star) := by linarith only [hderiv_pos_sign]
      have : R_supp * -(1 - r_mid ^ 2)⁻¹ * deriv fA (invA r_mid) * deriv (fingerFlatBump s_lo s_hi) r_star =
          R_supp * (1 - r_mid ^ 2)⁻¹ * deriv fA (invA r_mid) * (-(deriv (fingerFlatBump s_lo s_hi) r_star)) := by ring
      rw [this]; positivity, inv_pos.mpr (by nlinarith only [hrmid_pos, hrmid_lt1]),
      by simpa only [↓reduceIte] using hTransv true⟩
    sheet_core_transv_neg :=
      ⟨R_supp * (-(1 - r_mid ^ 2)⁻¹) * deriv fA (invA r_mid) * deriv (fingerFlatBump s_lo s_hi) (-r_star),
        (1 - r_mid ^ 2)⁻¹, by
      have h1 : 0 < (1 - r_mid ^ 2)⁻¹ := inv_pos.mpr (by nlinarith only [hrmid_pos, hrmid_lt1])
      have : R_supp * -(1 - r_mid ^ 2)⁻¹ * deriv fA (invA r_mid) * deriv (fingerFlatBump s_lo s_hi) (-r_star) =
          -(R_supp * (1 - r_mid ^ 2)⁻¹ * deriv fA (invA r_mid) * deriv (fingerFlatBump s_lo s_hi) (-r_star)) := by ring
      rw [this]; linarith only [show 0 < R_supp * (1 - r_mid ^ 2)⁻¹ * deriv fA (invA r_mid) *
        deriv (fingerFlatBump s_lo s_hi) (-r_star) by positivity],
      inv_pos.mpr (by nlinarith only [hrmid_pos, hrmid_lt1]),
      by simpa only [Bool.false_eq_true, ↓reduceIte] using hTransv false⟩
    x1Plus := x1Plus, yPlus := yPlus, hx1Plus_cd := hx1Plus_cd, hyPlus_cd := hyPlus_cd
    hx1Plus_band := hx1Plus_band
    hSheet_paramPlus := hSheet_plus
    hSheet_paramMinus := hSheet_minus
    sheet_preimage_le_iff := hPre_iff
  }⟩

/-- Linear reflection `(x₀, x₁, v₀, v₁) ↦ (x₀, x₁, -v₀, v₁)` conjugating `isB = false` to `isB = true`. -/
def childALead07_reflectV0 : SmoothEucDiffeo 4 where
  toEquiv :=
    { toFun := fun z => WithLp.toLp 2 ![z 0, z 1, -(z 2), z 3]
      invFun := fun z => WithLp.toLp 2 ![z 0, z 1, -(z 2), z 3]
      left_inv := fun z => by ext i; fin_cases i <;> simp
      right_inv := fun z => by ext i; fin_cases i <;> simp }
  contDiff_toFun := by
    have hc : ∀ i : Fin 4, ContDiff ℝ ∞ (fun z : Euc 4 => z i) := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by fin_cases i; exacts [hc 0, hc 1, (hc 2).neg, hc 3])
  contDiff_invFun := by
    have hc : ∀ i : Fin 4, ContDiff ℝ ∞ (fun z : Euc 4 => z i) := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by fin_cases i; exacts [hc 0, hc 1, (hc 2).neg, hc 3])

/-- **`isB = true` Twin**: Conjugates `ChildALead07FingerMoveModelData` by `v₀ ↦ -v₀`. -/
theorem childALead07_exists_fingerMoveModel4D_isB {ε₁ ε_ext r_x0 s_lo s_hi : ℝ}
    (hε₁ : 0 < ε₁) (hε : ε₁ < ε_ext) (hrx : 0 < r_x0) (hlo : 0 < s_lo) (hlh : s_lo < s_hi) :
    ∃ (D : ChildALead07FingerMoveModelData ε₁ ε_ext r_x0 s_lo s_hi) (Φ_B : SmoothEucDiffeo 4),
      Φ_B = (childALead07_reflectV0.trans D.Φ).trans childALead07_reflectV0 ∧
      (∀ z : Euc 4, r_x0 ≤ |z 0| → Φ_B.toEquiv z = z) ∧
      (∀ z : Euc 4, s_hi ≤ |z 1| → Φ_B.toEquiv z = z) ∧
      (∀ z : Euc 4, D.R_supp ≤ ‖euc4SndCLM z‖ → Φ_B.toEquiv z = z) ∧
      (∀ z : Euc 4, euc4FstCLM (Φ_B.toEquiv z) = euc4FstCLM z) ∧
      (∀ u₁ u₂ : ℝ,
        let z := Φ_B.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![-D.R_mid, u₂]))
        ¬ (z 1 = 0 ∧ z 3 = 0 ∧ z 2 ≤ 1 + ε₁)) ∧
      (∀ u₁ u₂ : ℝ,
        euc4SndCLM (Φ_B.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![-D.R_mid, u₂]))) = 0 ↔
          (u₁ = D.r_star ∧ u₂ = 0) ∨ (u₁ = -D.r_star ∧ u₂ = 0)) ∧
      (∀ v : Euc 2, ‖v‖ ≤ D.R_col →
        let v_ref : Euc 2 := WithLp.toLp 2 ![-(v 0), v 1]
        Φ_B.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, D.x1Plus v_ref], WithLp.toLp 2 ![-D.R_mid, D.yPlus v_ref])) =
          euc2ProdToEuc4 (WithLp.toLp 2 ![0, D.x1Plus v_ref], v) ∧
        Φ_B.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, -D.x1Plus v_ref], WithLp.toLp 2 ![-D.R_mid, D.yPlus v_ref])) =
          euc2ProdToEuc4 (WithLp.toLp 2 ![0, -D.x1Plus v_ref], v)) := by
  obtain ⟨D⟩ := childALead07_exists_fingerMoveModel4D hε₁ hε hrx hlo hlh
  let R := childALead07_reflectV0
  let Φ_B : SmoothEucDiffeo 4 := (R.trans D.Φ).trans R
  have hR_norm : ∀ z : Euc 4, ‖euc4SndCLM (R.toEquiv z)‖ = ‖euc4SndCLM z‖ := fun z => by
    have h1 := childALead07_euc2_norm_sq (euc4SndCLM (R.toEquiv z))
    have h2 := childALead07_euc2_norm_sq (euc4SndCLM z)
    change ‖euc4SndCLM (R.toEquiv z)‖ ^ 2 = (-(z 2)) ^ 2 + (z 3) ^ 2 at h1
    change ‖euc4SndCLM z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 at h2
    nlinarith only [h1, h2, norm_nonneg (euc4SndCLM (R.toEquiv z)), norm_nonneg (euc4SndCLM z)]
  have hR_sheet : ∀ u₁ u₂ : ℝ,
      R.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![-D.R_mid, u₂])) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![D.R_mid, u₂]) := fun u₁ u₂ => by
    ext i; fin_cases i <;> simp [R, childALead07_reflectV0, euc2ProdToEuc4]
  have hR_inv : ∀ z : Euc 4, R.toEquiv (R.toEquiv z) = z := fun z => by
    ext i; fin_cases i <;> simp [R, childALead07_reflectV0]
  refine ⟨D, Φ_B, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz; change R.toEquiv (D.Φ.toEquiv (R.toEquiv z)) = z
    rw [D.supp_x0 (R.toEquiv z) (by simpa [R, childALead07_reflectV0] using hz), hR_inv]
  · intro z hz; change R.toEquiv (D.Φ.toEquiv (R.toEquiv z)) = z
    rw [D.supp_x1 (R.toEquiv z) (by simpa [R, childALead07_reflectV0] using hz), hR_inv]
  · intro z hz; change R.toEquiv (D.Φ.toEquiv (R.toEquiv z)) = z
    rw [D.supp_v (R.toEquiv z) (by rw [hR_norm]; exact hz), hR_inv]
  · intro z; change euc4FstCLM (R.toEquiv (D.Φ.toEquiv (R.toEquiv z))) = euc4FstCLM z
    have hRfst : ∀ w : Euc 4, euc4FstCLM (R.toEquiv w) = euc4FstCLM w := fun w => by
      ext i; fin_cases i <;> simp [R, childALead07_reflectV0, euc4FstCLM, euc4ToEuc2Prod]
    rw [hRfst, D.preserves_base, hRfst]
  · intro u₁ u₂ z ⟨hz1, hz3, hz2⟩
    apply D.sheet_disj_wall u₁ u₂
    dsimp only [z] at hz1 hz3 hz2
    change (R.toEquiv (D.Φ.toEquiv (R.toEquiv _))) 1 = 0 at hz1
    change (R.toEquiv (D.Φ.toEquiv (R.toEquiv _))) 3 = 0 at hz3
    change (R.toEquiv (D.Φ.toEquiv (R.toEquiv _))) 2 ≤ 1 + ε₁ at hz2
    rw [hR_sheet] at hz1 hz3 hz2
    change (D.Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![D.R_mid, u₂]))) 1 = 0 at hz1
    change (D.Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![D.R_mid, u₂]))) 3 = 0 at hz3
    change -((D.Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![D.R_mid, u₂]))) 2) ≤ 1 + ε₁ at hz2
    exact ⟨hz1, hz3, by linarith only [hz2]⟩
  · intro u₁ u₂
    change euc4SndCLM (R.toEquiv (D.Φ.toEquiv (R.toEquiv _))) = 0 ↔ _
    rw [hR_sheet, ← D.sheet_core_hits_iff u₁ u₂]
    constructor <;> intro h
    · ext i; fin_cases i
      · have h0 := congrArg (fun w : Euc 2 => w 0) h
        change -((D.Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![D.R_mid, u₂]))) 2) = 0 at h0
        change (D.Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![D.R_mid, u₂]))) 2 = 0
        exact neg_eq_zero.mp h0
      · have h1 := congrArg (fun w : Euc 2 => w 1) h
        simpa [R, childALead07_reflectV0, euc4SndCLM, euc4ToEuc2Prod] using h1
    · ext i; fin_cases i
      · have h0 := congrArg (fun w : Euc 2 => w 0) h
        change (D.Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![D.R_mid, u₂]))) 2 = 0 at h0
        change -((D.Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![D.R_mid, u₂]))) 2) = 0
        exact neg_eq_zero.mpr h0
      · have h1 := congrArg (fun w : Euc 2 => w 1) h
        simpa [R, childALead07_reflectV0, euc4SndCLM, euc4ToEuc2Prod] using h1
  · intro v hv v_ref
    have hvref : ‖v_ref‖ ≤ D.R_col := by
      have h1 := childALead07_euc2_norm_sq v_ref; have h2 := childALead07_euc2_norm_sq v
      simp only [v_ref, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq] at h1
      nlinarith only [h1, h2, hv, norm_nonneg v_ref, norm_nonneg v]
    constructor
    · change R.toEquiv (D.Φ.toEquiv (R.toEquiv _)) = _
      rw [hR_sheet, D.hSheet_paramPlus v_ref hvref]
      ext i; fin_cases i <;> simp [R, childALead07_reflectV0, euc2ProdToEuc4, v_ref]
    · change R.toEquiv (D.Φ.toEquiv (R.toEquiv _)) = _
      rw [hR_sheet, D.hSheet_paramMinus v_ref hvref]
      ext i; fin_cases i <;> simp [R, childALead07_reflectV0, euc2ProdToEuc4, v_ref]

/-- **Global Manifold Lift of `ChildALead07FingerMoveModelData`** (for both distinct-branch and
source-local `CdxAstraV3B_02P` / `CdxSolUltra_01` self-hit patching!). -/
theorem childALead07_exists_manifold_fingerMoveDiffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U : Set Euc4} {E : Euc4 → M} {ε₁ ε_ext r_x0 s_lo s_hi R_chart : ℝ}
    (D : ChildALead07FingerMoveModelData ε₁ ε_ext r_x0 s_lo s_hi)
    (hε₁ : 0 < ε₁) (hR_pos : 0 < R_chart) (hBox_in_ball : r_x0 ^ 2 + s_hi ^ 2 + D.R_supp ^ 2 ≤ R_chart ^ 2)
    (hU_open : IsOpen U) (hBall_U : Metric.closedBall (0 : Euc4) R_chart ⊆ U)
    (hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U)
    (hE_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hE_inj : Set.InjOn E U) :
    ∃ Ψ : SmoothDiffeo4D M,
      (∀ z ∈ Metric.closedBall (0 : Euc4) R_chart, Ψ (E z) = E (D.Φ.toEquiv z)) ∧
      (∀ x : M, x ∉ E '' Metric.ball (0 : Euc4) R_chart → Ψ x = x) ∧
      MapsTo Ψ (E '' Metric.ball (0 : Euc4) R_chart) (E '' Metric.ball (0 : Euc4) R_chart) := by
  refine exists_smoothDiffeo4D_of_chart_supported hR_pos hU_open hBall_U hE_cd hE_bij hE_inj D.Φ ?_
  intro z hz
  have hge : R_chart ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz)
  have hsq : R_chart ^ 2 ≤ (z 0) ^ 2 + (z 1) ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
    have h4 := norm_sq_euc4 z
    have h2 := childALead07_euc2_norm_sq (euc4SndCLM z)
    change ‖euc4SndCLM z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 at h2
    nlinarith only [hge, hR_pos, h4, h2, norm_nonneg z]
  by_cases h0 : r_x0 ≤ |z 0|
  · exact D.supp_x0 z h0
  · by_cases h1 : s_hi ≤ |z 1|
    · exact D.supp_x1 z h1
    · push Not at h0 h1
      have h0sq : (z 0) ^ 2 < r_x0 ^ 2 := by nlinarith only [h0, sq_abs (z 0), abs_nonneg (z 0)]
      have h1sq : (z 1) ^ 2 < s_hi ^ 2 := by nlinarith only [h1, sq_abs (z 1), abs_nonneg (z 1)]
      have hRsupp_pos : 0 < D.R_supp := by obtain ⟨a1, a2, a3, _⟩ := D.hR_bounds; linarith only [hε₁, a1, a2, a3]
      have hv : D.R_supp ≤ ‖euc4SndCLM z‖ := by
        nlinarith only [hBox_in_ball, hsq, h0sq, h1sq, hRsupp_pos, norm_nonneg (euc4SndCLM z)]
      exact D.supp_v z hv

end DoubleHitFingerMove4D

#print axioms Poincare4DModern.Core.childALead07_exists_fingerMoveModel4D
#print axioms Poincare4DModern.Core.childALead07_exists_fingerMoveModel4D_isB
#print axioms Poincare4DModern.Core.childALead07_exists_manifold_fingerMoveDiffeo

end Poincare4DModern.Core
