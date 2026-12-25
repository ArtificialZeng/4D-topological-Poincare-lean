import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_01A_CoreAvoidLift4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage6OuterContract4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03A_Stage6ShiftLift4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 (Prop. 18.1 Step 3) — Part 1A: 4-Band Detour Collar, Real-Normal Stage-6 Tube & Height-2 Horizontal Slice
(`OAI_SwarmP1BDirect_Step3_UniDual_P181_01A_DetourAndHorizSlice4D`)

Self-contained geometric primitives for literal BKKPR Prop. 18.1 Step 3 (`Half2DualFMinusAndSeparate`):
1. **`p1bStep3_p181_glue_detourCap`**: 4-band normal-plane detour collar gluer connecting any shifted
   sub-stage cap `C_sh : SmoothCap4D (b.subDisc α₀ ρ₀)` onto `S.baseMap` on `r_lo ≤ ‖u‖ ≤ 1`,
   preserving `q.2 ≠ 0` along every nonzero normal shift `C_out.subCap α ρ_s`.
2. **`p1bStep3_p181_noSites_cap_lift`**: lifts any genus-0 OAI `FramedSurface` (`sites.sites = ∅`)
   directly into a globally embedded `SmoothCap4D b` whose every nonzero shift avoids `Φ '' r.image`.
3. **`p1bStep3_p181_stage6_realNormal_nbhd_full`**: strengthens `p1bStep3_sub1E_stage6_realNormal_nbhd`
   so that the ENTIRE `r₆.surface.image` lies inside `V_supp` where every point of `r₆.support`
   (surface + all arbitrarily twisted `.first` caps `r₆.cap p`) has `(e_r.symm y).2.im = 0`.
4. **`p1bStep3_p181_stageHorizSlice` & `p1bStep3_p181_grope2_horizSlice`**: compact horizontal slice
   (`v₁ = 0` across Stages 1 & 2 of a height-2 `SmoothModelGrope4D b 2`), with:
   - **`p1bStep3_p181_grope2_subGrope_zero_subset_open`**: for ANY open `U ⊇ grope2_horizSlice G`,
     there exists `ρ_keep ∈ (0, 1/32]` such that `(G.subGrope 0 ρ_keep).1.bodyCarrier ⊆ U`;
   - **`p1bStep3_p181_grope2_subGrope_disjoint_horizSlice`**: for EVERY nonzero shift
     `0 < |α| ≤ gropeShiftBound 2`, `0 < ρ ≤ |Real.sin α| / 4`, `(G.subGrope α ρ).1.bodyCarrier`
     is 100% disjoint from `p1bStep3_p181_grope2_horizSlice G`.
5. **`p1bStep3_p181_oaiStage_subStage_disj_zeroIm`**: `S.subStage α ρ` (`α ≠ 0`) avoids the entire
   real-normal slice `{w.im = 0, ‖w‖ < ρ_tube}` of `r.chart`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Smooth Step, Soft Normal Clamp & 4-Band Detour Collar Gluer -/

section DetourCollar

def p1bStep3_p181_s01 (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a))

lemma p1bStep3_p181_s01_contDiff (a b : ℝ) : ContDiff ℝ ∞ (p1bStep3_p181_s01 a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma p1bStep3_p181_s01_mem_Icc (a b t : ℝ) :
    0 ≤ p1bStep3_p181_s01 a b t ∧ p1bStep3_p181_s01 a b t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma p1bStep3_p181_s01_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    p1bStep3_p181_s01 a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma p1bStep3_p181_s01_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    p1bStep3_p181_s01 a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))

private def p181_softClamp (v : Euc2) : Euc2 :=
  (1 - Real.smoothTransition ((‖v‖ ^ 2 - (3 / 8 : ℝ) ^ 2) / ((1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2))) • v

private lemma p181_softClamp_contDiff : ContDiff ℝ ∞ p181_softClamp := by
  unfold p181_softClamp
  have hsq : ContDiff ℝ ∞ (fun v : Euc2 => ‖v‖ ^ 2) := by
    have : (fun v : Euc2 => ‖v‖ ^ 2) = fun v : Euc2 => (v 0) ^ 2 + (v 1) ^ 2 :=
      funext euc2_norm_sq_expand
    rw [this]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((hsq.sub contDiff_const).div_const _))).smul contDiff_id

private lemma p181_softClamp_eq_self {v : Euc2} (hv : ‖v‖ ≤ 3 / 8) :
    p181_softClamp v = v := by
  unfold p181_softClamp
  have hden : (0 : ℝ) < (1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2 := by norm_num
  have hnum : ‖v‖ ^ 2 - (3 / 8 : ℝ) ^ 2 ≤ 0 := by nlinarith [norm_nonneg v]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le),
    sub_zero, one_smul]

private lemma p181_softClamp_norm_le (v : Euc2) : ‖p181_softClamp v‖ ≤ 1 / 2 := by
  unfold p181_softClamp
  by_cases hv : ‖v‖ ≤ 1 / 2
  · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    have h0 : 0 ≤ Real.smoothTransition ((‖v‖ ^ 2 - (3 / 8 : ℝ) ^ 2) / ((1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2)) :=
      Real.smoothTransition.nonneg _
    nlinarith [norm_nonneg v]
  · push Not at hv
    have hden : (0 : ℝ) < (1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2 := by norm_num
    have hge : 1 ≤ (‖v‖ ^ 2 - (3 / 8 : ℝ) ^ 2) / ((1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2) := by
      rw [one_le_div hden]; nlinarith [norm_nonneg v]
    rw [Real.smoothTransition.one_of_one_le hge, sub_self, zero_smul, norm_zero]
    norm_num

private def p181_sSh (t : ℝ) : ℝ := 1 - (3 / 4 : ℝ) * (1 - p1bStep3_p181_s01 (3 / 4) (7 / 8) t)
private def p181_chiCl (t : ℝ) : ℝ := 1 - p1bStep3_p181_s01 (5 / 8) (3 / 4) t
private def p181_aIn (ρ₀ t : ℝ) : ℝ := 1 - (1 - ρ₀) * (1 - p1bStep3_p181_s01 (3 / 8) (1 / 2) t)
private def p181_c0 (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - p1bStep3_p181_s01 (1 / 2) (5 / 8) t) * p1bStep3_p181_s01 (1 / 8) (1 / 4) t
private def p181_c1 (α₀ t : ℝ) : ℝ := Real.sin α₀ * (1 - p1bStep3_p181_s01 (1 / 4) (3 / 8) t)

private def p181_detourV (α₀ ρ₀ t : ℝ) (v : Euc2) : Euc2 :=
  let w_cl : Euc2 := (1 - p181_chiCl t) • (p181_sSh t • v) +
    p181_chiCl t • p181_softClamp ((1 / 4 : ℝ) • v)
  p181_aIn ρ₀ t • w_cl + WithLp.toLp 2 ![p181_c0 t, p181_c1 α₀ t]

private def p181_detourH (r₀ r₁ α₀ ρ₀ : ℝ) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  let t := (‖u‖ - r₀) / (r₁ - r₀)
  euc2ProdToEuc4 (u, p181_detourV α₀ ρ₀ t v)

private lemma p181_detourV_contDiff (α₀ ρ₀ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Euc2 => p181_detourV α₀ ρ₀ p.1 p.2) := by
  have hsSh : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => p181_sSh p.1) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_const.sub
      ((p1bStep3_p181_s01_contDiff _ _).comp contDiff_fst)))
  have hchi : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => p181_chiCl p.1) :=
    contDiff_const.sub ((p1bStep3_p181_s01_contDiff _ _).comp contDiff_fst)
  have haIn : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => p181_aIn ρ₀ p.1) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_const.sub
      ((p1bStep3_p181_s01_contDiff _ _).comp contDiff_fst)))
  have hc0 : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => p181_c0 p.1) :=
    (contDiff_const.mul (contDiff_const.sub ((p1bStep3_p181_s01_contDiff _ _).comp contDiff_fst))).mul
      ((p1bStep3_p181_s01_contDiff _ _).comp contDiff_fst)
  have hc1 : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => p181_c1 α₀ p.1) :=
    contDiff_const.mul (contDiff_const.sub ((p1bStep3_p181_s01_contDiff _ _).comp contDiff_fst))
  have hwcl : ContDiff ℝ ∞ (fun p : ℝ × Euc2 =>
      (1 - p181_chiCl p.1) • (p181_sSh p.1 • p.2) +
      p181_chiCl p.1 • p181_softClamp ((1 / 4 : ℝ) • p.2)) :=
    ((contDiff_const.sub hchi).smul (hsSh.smul contDiff_snd)).add
      (hchi.smul (p181_softClamp_contDiff.comp (contDiff_snd.const_smul (1 / 4 : ℝ))))
  have hvec : ContDiff ℝ ∞ (fun p : ℝ × Euc2 =>
      (WithLp.toLp 2 ![p181_c0 p.1, p181_c1 α₀ p.1] : Euc2)) := by
    have hpi : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => fun i : Fin 2 => ![p181_c0 p.1, p181_c1 α₀ p.1] i) := by
      refine contDiff_pi.mpr fun i => ?_; fin_cases i
      · exact hc0
      · exact hc1
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  exact (haIn.smul hwcl).add hvec

private lemma p181_detourV_eq_affine {α₀ ρ₀ t : ℝ} {v : Euc2} (hv : ‖v‖ < 3 / 2) :
    p181_detourV α₀ ρ₀ t v =
      (p181_aIn ρ₀ t * p181_sSh t) • v + WithLp.toLp 2 ![p181_c0 t, p181_c1 α₀ t] := by
  have hq : ‖(1 / 4 : ℝ) • v‖ ≤ 3 / 8 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  have hcl : p181_softClamp ((1 / 4 : ℝ) • v) = (1 / 4 : ℝ) • v := p181_softClamp_eq_self hq
  unfold p181_detourV; rw [hcl]
  have hw : (1 - p181_chiCl t) • (p181_sSh t • v) + p181_chiCl t • ((1 / 4 : ℝ) • v) =
      p181_sSh t • v := by
    by_cases ht : 3 / 4 ≤ t
    · have h0 : p181_chiCl t = 0 := by
        unfold p181_chiCl; rw [p1bStep3_p181_s01_one (by norm_num) ht, sub_self]
      rw [h0, sub_zero, one_smul, zero_smul, add_zero]
    · push Not at ht
      have hs : p181_sSh t = 1 / 4 := by
        unfold p181_sSh; rw [p1bStep3_p181_s01_zero (by norm_num) ht.le]; ring
      rw [hs, ← add_smul]; simp
  rw [hw]; dsimp only; rw [smul_smul]

private lemma p181_detourV_eq_id {α₀ ρ₀ t : ℝ} (ht : 7 / 8 ≤ t) (v : Euc2) :
    p181_detourV α₀ ρ₀ t v = v := by
  have h1 : p181_sSh t = 1 := by
    unfold p181_sSh; rw [p1bStep3_p181_s01_one (by norm_num) ht]; ring
  have h2 : p181_chiCl t = 0 := by
    unfold p181_chiCl; rw [p1bStep3_p181_s01_one (by norm_num) (by linarith)]; ring
  have h3 : p181_aIn ρ₀ t = 1 := by
    unfold p181_aIn; rw [p1bStep3_p181_s01_one (by norm_num) (by linarith)]; ring
  have h4 : p181_c0 t = 0 := by
    unfold p181_c0; rw [p1bStep3_p181_s01_one (by norm_num) (by linarith)]; ring
  have h5 : p181_c1 α₀ t = 0 := by
    unfold p181_c1; rw [p1bStep3_p181_s01_one (by norm_num) (by linarith)]; ring
  unfold p181_detourV; rw [h1, h2, h3, h4, h5]
  ext i; fin_cases i <;> simp

private lemma p181_detourV_eq_sub {α₀ ρ₀ t : ℝ} (ht : t ≤ 1 / 8) (v : Euc2) :
    p181_detourV α₀ ρ₀ t v =
      WithLp.toLp 2 ![ρ₀ * (p181_softClamp ((1 / 4 : ℝ) • v)) 0,
        Real.sin α₀ + ρ₀ * (p181_softClamp ((1 / 4 : ℝ) • v)) 1] := by
  have h2 : p181_chiCl t = 1 := by
    unfold p181_chiCl; rw [p1bStep3_p181_s01_zero (by norm_num) (by linarith)]; ring
  have h3 : p181_aIn ρ₀ t = ρ₀ := by
    unfold p181_aIn; rw [p1bStep3_p181_s01_zero (by norm_num) (by linarith)]; ring
  have h4 : p181_c0 t = 0 := by
    unfold p181_c0; rw [p1bStep3_p181_s01_zero (by norm_num) ht]; ring
  have h5 : p181_c1 α₀ t = Real.sin α₀ := by
    unfold p181_c1; rw [p1bStep3_p181_s01_zero (by norm_num) (by linarith)]; ring
  unfold p181_detourV; rw [h2, h3, h4, h5]
  ext i; fin_cases i <;> simp [add_comm]

private lemma p181_aTot_bounds {ρ₀ : ℝ} (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (t : ℝ) :
    ρ₀ / 4 ≤ p181_aIn ρ₀ t * p181_sSh t ∧ p181_aIn ρ₀ t * p181_sSh t ≤ 1 := by
  have hs := p1bStep3_p181_s01_mem_Icc (3 / 4) (7 / 8) t
  have ha := p1bStep3_p181_s01_mem_Icc (3 / 8) (1 / 2) t
  have hs_lo : 1 / 4 ≤ p181_sSh t := by unfold p181_sSh; nlinarith
  have hs_hi : p181_sSh t ≤ 1 := by unfold p181_sSh; nlinarith
  have ha_lo : ρ₀ ≤ p181_aIn ρ₀ t := by unfold p181_aIn; nlinarith
  have ha_hi : p181_aIn ρ₀ t ≤ 1 := by unfold p181_aIn; nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma p181_detourV_norm_le_one {α₀ ρ₀ : ℝ}
    (hα0 : 0 < α₀) (hα200 : α₀ ≤ 1 / 200) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1)
    (t : ℝ) {v : Euc2} (hv : ‖v‖ ≤ 1) :
    ‖p181_detourV α₀ ρ₀ t v‖ ≤ 1 := by
  rw [p181_detourV_eq_affine (by linarith)]
  have hat := p181_aTot_bounds hρ0 hρ1 t
  by_cases ht : 5 / 8 ≤ t
  · have hc0 : p181_c0 t = 0 := by
      unfold p181_c0; rw [p1bStep3_p181_s01_one (by norm_num) ht]; ring
    have hc1 : p181_c1 α₀ t = 0 := by
      unfold p181_c1; rw [p1bStep3_p181_s01_one (by norm_num) (by linarith)]; ring
    have hzero : (WithLp.toLp 2 ![p181_c0 t, p181_c1 α₀ t] : Euc2) = 0 := by
      rw [hc0, hc1]; ext i; fin_cases i <;> simp
    rw [hzero, add_zero, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg v]
  · push Not at ht
    have hs : p181_sSh t = 1 / 4 := by
      unfold p181_sSh; rw [p1bStep3_p181_s01_zero (by norm_num) (by linarith)]; ring
    have ha_hi : p181_aIn ρ₀ t ≤ 1 := by
      unfold p181_aIn; nlinarith [p1bStep3_p181_s01_mem_Icc (3 / 8) (1 / 2) t]
    have ha_lo : 0 ≤ p181_aIn ρ₀ t := by
      unfold p181_aIn; nlinarith [p1bStep3_p181_s01_mem_Icc (3 / 8) (1 / 2) t]
    have h_at : p181_aIn ρ₀ t * p181_sSh t ≤ 1 / 4 := by rw [hs]; nlinarith
    have hc0_bd : 0 ≤ p181_c0 t ∧ p181_c0 t ≤ 1 / 2 := by
      unfold p181_c0
      have h1 := p1bStep3_p181_s01_mem_Icc (1 / 2) (5 / 8) t
      have h2 := p1bStep3_p181_s01_mem_Icc (1 / 8) (1 / 4) t
      exact ⟨by nlinarith, by nlinarith⟩
    have hsin_pos : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
    have hsin_le : Real.sin α₀ ≤ 1 / 200 := (Real.sin_le hα0.le).trans hα200
    have hc1_bd : 0 ≤ p181_c1 α₀ t ∧ p181_c1 α₀ t ≤ 1 / 200 := by
      unfold p181_c1
      have h1 := p1bStep3_p181_s01_mem_Icc (1 / 4) (3 / 8) t
      exact ⟨by nlinarith, by nlinarith⟩
    have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
    have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
    have hsq : ‖(p181_aIn ρ₀ t * p181_sSh t) • v + WithLp.toLp 2 ![p181_c0 t, p181_c1 α₀ t]‖ ^ 2 ≤ 1 := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hx : |(p181_aIn ρ₀ t * p181_sSh t) * v 0 + p181_c0 t| ≤ 3 / 4 := by
        rw [abs_le]; constructor <;> nlinarith [(abs_le.mp hv0).1, (abs_le.mp hv0).2]
      have hy : |(p181_aIn ρ₀ t * p181_sSh t) * v 1 + p181_c1 α₀ t| ≤ 3 / 8 := by
        rw [abs_le]; constructor <;> nlinarith [(abs_le.mp hv1).1, (abs_le.mp hv1).2]
      have hx2 : ((p181_aIn ρ₀ t * p181_sSh t) * v 0 + p181_c0 t) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((p181_aIn ρ₀ t * p181_sSh t) * v 0 + p181_c0 t)]
      have hy2 : ((p181_aIn ρ₀ t * p181_sSh t) * v 1 + p181_c1 α₀ t) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((p181_aIn ρ₀ t * p181_sSh t) * v 1 + p181_c1 α₀ t)]
      nlinarith
    nlinarith [norm_nonneg ((p181_aIn ρ₀ t * p181_sSh t) • v + WithLp.toLp 2 ![p181_c0 t, p181_c1 α₀ t])]

private lemma p181_detourV_ne_zero {α₀ ρ₀ : ℝ}
    (hα0 : 0 < α₀) (hα200 : α₀ ≤ 1 / 200) (hρ0 : 0 < ρ₀) (hρ_sin : ρ₀ ≤ Real.sin α₀ / 8)
    (t : ℝ) {v : Euc2} (hv : ‖v‖ ≤ 1) (hv1 : v 1 ≠ 0) :
    p181_detourV α₀ ρ₀ t v ≠ 0 := by
  have hsin_pos : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
  have hsin_le : Real.sin α₀ ≤ 1 / 200 := (Real.sin_le hα0.le).trans hα200
  have hρ1 : ρ₀ ≤ 1 := by linarith
  rw [p181_detourV_eq_affine (by linarith)]
  have hat := p181_aTot_bounds hρ0 hρ1 t
  intro h0
  by_cases ht1 : 3 / 8 ≤ t
  · have hc1 : p181_c1 α₀ t = 0 := by
      unfold p181_c1; rw [p1bStep3_p181_s01_one (by norm_num) ht1]; ring
    have h1 := congrArg (fun w : Euc2 => w 1) h0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, PiLp.zero_apply, hc1, add_zero] at h1
    exact mul_ne_zero (by linarith) hv1 h1
  · push Not at ht1
    by_cases ht2 : 1 / 4 ≤ t
    · have hc0 : p181_c0 t = 1 / 2 := by
        unfold p181_c0
        rw [p1bStep3_p181_s01_zero (by norm_num) (by linarith), p1bStep3_p181_s01_one (by norm_num) ht2]; ring
      have hs : p181_sSh t = 1 / 4 := by
        unfold p181_sSh; rw [p1bStep3_p181_s01_zero (by norm_num) (by linarith)]; ring
      have ha_hi : p181_aIn ρ₀ t ≤ 1 := by
        unfold p181_aIn; nlinarith [p1bStep3_p181_s01_mem_Icc (3 / 8) (1 / 2) t]
      have ha_lo : 0 ≤ p181_aIn ρ₀ t := by
        unfold p181_aIn; nlinarith [p1bStep3_p181_s01_mem_Icc (3 / 8) (1 / 2) t]
      have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
      have h1 := congrArg (fun w : Euc2 => w 0) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        PiLp.zero_apply, hc0, hs] at h1
      nlinarith [(abs_le.mp hv0).1, (abs_le.mp hv0).2]
    · push Not at ht2
      have hc1 : p181_c1 α₀ t = Real.sin α₀ := by
        unfold p181_c1; rw [p1bStep3_p181_s01_zero (by norm_num) ht2.le]; ring
      have ha : p181_aIn ρ₀ t = ρ₀ := by
        unfold p181_aIn; rw [p1bStep3_p181_s01_zero (by norm_num) (by linarith)]; ring
      have hs : p181_sSh t = 1 / 4 := by
        unfold p181_sSh; rw [p1bStep3_p181_s01_zero (by norm_num) (by linarith)]; ring
      have hv1_le : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
      have h1 := congrArg (fun w : Euc2 => w 1) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, PiLp.zero_apply, hc1, ha, hs] at h1
      nlinarith [(abs_le.mp hv1_le).1, (abs_le.mp hv1_le).2]

set_option maxHeartbeats 800000 in
private lemma p181_detourH_props {r₀ r₁ α₀ ρ₀ : ℝ}
    (hr : r₀ < r₁) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) :
    ContDiffOn ℝ ∞ (p181_detourH r₀ r₁ α₀ ρ₀) {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} ∧
    Set.InjOn (p181_detourH r₀ r₁ α₀ ρ₀)
      {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} ∧
    (∀ z : Euc4, 0 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).2‖ < 3 / 2 →
      Function.Bijective (fderiv ℝ (p181_detourH r₀ r₁ α₀ ρ₀) z)) := by
  have hOpen1 : IsOpen {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
  have ht_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => (‖(euc4ToEuc2Prod z).1‖ - r₀) / (r₁ - r₀))
      {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} := by
    intro z hz
    have hne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_pos_iff.mp hz
    have hn : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z :=
      (contDiffAt_norm (𝕜 := ℝ) hne).comp z euc4FstCLM.contDiff.contDiffAt
    exact ((hn.sub contDiffAt_const).div_const _).contDiffWithinAt
  have hH_cd : ContDiffOn ℝ ∞ (p181_detourH r₀ r₁ α₀ ρ₀) {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} := by
    intro z hz
    have ht_at : ContDiffAt ℝ ∞ (fun w : Euc4 => (‖(euc4ToEuc2Prod w).1‖ - r₀) / (r₁ - r₀)) z :=
      ht_cd.contDiffAt (hOpen1.mem_nhds hz)
    have hv_at : ContDiffAt ℝ ∞ ((fun p : ℝ × Euc2 => p181_detourV α₀ ρ₀ p.1 p.2) ∘
        fun w : Euc4 => ((‖(euc4ToEuc2Prod w).1‖ - r₀) / (r₁ - r₀), (euc4ToEuc2Prod w).2)) z :=
      (p181_detourV_contDiff α₀ ρ₀).contDiffAt.comp z (ht_at.prodMk euc4SndCLM.contDiff.contDiffAt)
    have hp_at : ContDiffAt ℝ ∞ (fun w : Euc4 =>
        ((euc4ToEuc2Prod w).1, p181_detourV α₀ ρ₀ ((‖(euc4ToEuc2Prod w).1‖ - r₀) / (r₁ - r₀)) (euc4ToEuc2Prod w).2)) z :=
      euc4FstCLM.contDiff.contDiffAt.prodMk hv_at
    have hcomp : ContDiffAt ℝ ∞ (euc2ProdToEuc4 ∘ fun w : Euc4 =>
        ((euc4ToEuc2Prod w).1, p181_detourV α₀ ρ₀ ((‖(euc4ToEuc2Prod w).1‖ - r₀) / (r₁ - r₀)) (euc4ToEuc2Prod w).2)) z :=
      contDiff_euc2ProdToEuc4.contDiffAt.comp z hp_at
    exact hcomp.contDiffWithinAt
  refine ⟨hH_cd, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    have hf := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
    have hs := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
    simp only [p181_detourH, euc4ToEuc2Prod_euc2ProdToEuc4] at hf hs
    rw [hf] at hs
    rw [p181_detourV_eq_affine hz₁.2, p181_detourV_eq_affine hz₂.2] at hs
    have hsc := add_right_cancel hs
    have ha_pos : 0 < p181_aIn ρ₀ ((‖(euc4ToEuc2Prod z₂).1‖ - r₀) / (r₁ - r₀)) *
        p181_sSh ((‖(euc4ToEuc2Prod z₂).1‖ - r₀) / (r₁ - r₀)) :=
      by linarith [(p181_aTot_bounds hρ0 hρ1 ((‖(euc4ToEuc2Prod z₂).1‖ - r₀) / (r₁ - r₀))).1]
    have hv : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 :=
      smul_right_injective Euc2 ha_pos.ne' hsc
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hf hv]
  · intro z hu hv
    let t_of (u : Euc2) : ℝ := (‖u‖ - r₀) / (r₁ - r₀)
    let a_of (u : Euc2) : ℝ := p181_aIn ρ₀ (t_of u) * p181_sSh (t_of u)
    let c_of (u : Euc2) : Euc2 := WithLp.toLp 2 ![p181_c0 (t_of u), p181_c1 α₀ (t_of u)]
    let F_loc : Euc4 → Euc4 := fun w =>
      euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, a_of (euc4ToEuc2Prod w).1 • (euc4ToEuc2Prod w).2 + c_of (euc4ToEuc2Prod w).1)
    let G_loc : Euc4 → Euc4 := fun w =>
      euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, (a_of (euc4ToEuc2Prod w).1)⁻¹ • ((euc4ToEuc2Prod w).2 - c_of (euc4ToEuc2Prod w).1))
    have hO : IsOpen {w : Euc4 | 0 < ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).2‖ < 3 / 2} :=
      hOpen1.inter (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
    have hEq_ev : p181_detourH r₀ r₁ α₀ ρ₀ =ᶠ[𝓝 z] F_loc := by
      filter_upwards [hO.mem_nhds ⟨hu, hv⟩] with w hw
      unfold p181_detourH F_loc
      apply congrArg euc2ProdToEuc4
      exact Prod.ext rfl (p181_detourV_eq_affine hw.2)
    have ht_at : ∀ u : Euc2, 0 < ‖u‖ → ContDiffAt ℝ ∞ t_of u := fun u hu' =>
      ((contDiffAt_norm (𝕜 := ℝ) (norm_pos_iff.mp hu')).sub contDiffAt_const).div_const _
    have ha_at : ∀ u : Euc2, 0 < ‖u‖ → ContDiffAt ℝ ∞ a_of u := fun u hu' =>
      ((contDiff_const.sub (contDiff_const.mul (contDiff_const.sub (p1bStep3_p181_s01_contDiff _ _)))).contDiffAt.comp u (ht_at u hu')).mul
        ((contDiff_const.sub (contDiff_const.mul (contDiff_const.sub (p1bStep3_p181_s01_contDiff _ _)))).contDiffAt.comp u (ht_at u hu'))
    have hc_at : ∀ u : Euc2, 0 < ‖u‖ → ContDiffAt ℝ ∞ c_of u := fun u hu' => by
      have hc0_at : ContDiffAt ℝ ∞ (fun u' => p181_c0 (t_of u')) u :=
        (((contDiff_const.mul (contDiff_const.sub (p1bStep3_p181_s01_contDiff _ _))).mul
          (p1bStep3_p181_s01_contDiff _ _)).contDiffAt.comp u (ht_at u hu'))
      have hc1_at : ContDiffAt ℝ ∞ (fun u' => p181_c1 α₀ (t_of u')) u :=
        ((contDiff_const.mul (contDiff_const.sub (p1bStep3_p181_s01_contDiff _ _))).contDiffAt.comp u (ht_at u hu'))
      have hpi : ContDiffAt ℝ ∞ (fun u' => fun i : Fin 2 => ![p181_c0 (t_of u'), p181_c1 α₀ (t_of u')] i) u := by
        refine contDiffAt_pi.mpr fun i => ?_; fin_cases i
        · exact hc0_at
        · exact hc1_at
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp u hpi
    have hF_cd : ContDiffAt ℝ ∞ F_loc z := by
      refine contDiff_euc2ProdToEuc4.contDiffAt.comp z (euc4FstCLM.contDiff.contDiffAt.prodMk ?_)
      exact (((ha_at _ hu).comp z euc4FstCLM.contDiff.contDiffAt).smul euc4SndCLM.contDiff.contDiffAt).add
        ((hc_at _ hu).comp z euc4FstCLM.contDiff.contDiffAt)
    have hFz_u : (euc4ToEuc2Prod (F_loc z)).1 = (euc4ToEuc2Prod z).1 := by simp [F_loc]
    have hG_cd : ContDiffAt ℝ ∞ G_loc (F_loc z) := by
      have huF : 0 < ‖(euc4ToEuc2Prod (F_loc z)).1‖ := by rwa [hFz_u]
      have ha_ne : a_of (euc4ToEuc2Prod (F_loc z)).1 ≠ 0 := by
        dsimp only [a_of]; linarith [(p181_aTot_bounds hρ0 hρ1 (t_of (euc4ToEuc2Prod (F_loc z)).1)).1]
      refine contDiff_euc2ProdToEuc4.contDiffAt.comp (F_loc z) (euc4FstCLM.contDiff.contDiffAt.prodMk ?_)
      exact ((((ha_at _ huF).inv ha_ne).comp (F_loc z) euc4FstCLM.contDiff.contDiffAt)).smul
        (euc4SndCLM.contDiff.contDiffAt.sub ((hc_at _ huF).comp (F_loc z) euc4FstCLM.contDiff.contDiffAt))
    have hGF : G_loc ∘ F_loc = id := by
      funext w; dsimp only [Function.comp_apply, id_eq, G_loc, F_loc]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_right, smul_smul]
      have ha_ne : a_of (euc4ToEuc2Prod w).1 ≠ 0 := by
        dsimp only [a_of]; linarith [(p181_aTot_bounds hρ0 hρ1 (t_of (euc4ToEuc2Prod w).1)).1]
      rw [inv_mul_cancel₀ ha_ne, one_smul]; exact euc2ProdToEuc4_euc4ToEuc2Prod w
    rw [hEq_ev.fderiv_eq]
    have hcomp := fderiv_comp z (hG_cd.differentiableAt (by simp)) (hF_cd.differentiableAt (by simp))
    rw [hGF, fderiv_id] at hcomp
    have hinj : Function.Injective (fderiv ℝ F_loc z) := fun x y hxy => by
      have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hcomp
      have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp
      calc x = (fderiv ℝ G_loc (F_loc z)) ((fderiv ℝ F_loc z) x) := by simpa using hx
        _ = (fderiv ℝ G_loc (F_loc z)) ((fderiv ℝ F_loc z) y) := by rw [hxy]
        _ = y := by simpa using hy.symm
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma p1bStep3_p181_norm_ge_half_in_puncturedDiscBase {g : ℕ} (hg : 1 ≤ g)
    {p : StandardHandle} (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖) :
    p ∈ puncturedDiscBase g hg := fun j => by
  by_contra hlt; push Not at hlt
  have := punctureBall_norm_lt_quarter hg j hlt.le
  linarith

set_option maxHeartbeats 1600000 in
/-- Standalone 4-band detour collar gluer: connects `C_sh : SmoothCap4D (b.subDisc α₀ ρ₀)` on
`‖u‖ ≤ r₀` smoothly to `b` via `S.baseMap ∘ p181_detourH r₀ r₁ α₀ ρ₀` on `r_lo ≤ ‖u‖ ≤ 1`. -/
theorem p1bStep3_p181_glue_detourCap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {α₀ ρ₀ : ℝ} (hα₀0 : 0 < α₀) (hα₀200 : α₀ ≤ 1 / 200)
    (hρ₀0 : 0 < ρ₀) (hρ₀sin : ρ₀ ≤ Real.sin α₀ / 8)
    (hα₀abs : |α₀| ≤ 1 / 200 := by rwa [abs_of_pos hα₀0])
    (hα₀16 : |α₀| ≤ 1 / 16 := hα₀abs.trans (by norm_num))
    (hρ₀32 : ρ₀ ≤ 1 / 32 := by
      have h1 : Real.sin α₀ ≤ 1 / 200 := (Real.sin_le hα₀0.le).trans hα₀200
      linarith)
    (C_sh : SmoothCap4D (b.subDisc hα₀16 hρ₀0 hρ₀32))
    {r_col r_lo : ℝ} (_hrcol_lt : r_col < 1)
    (hCsh_col : ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
      C_sh.disc.framing p = (S.subStage hα₀abs hρ₀0 hρ₀32).baseMap (handleToEuc4 p))
    (hrlo_col : r_col ≤ r_lo) (hrlo_34 : 3 / 4 ≤ r_lo) (hrlo_lt : r_lo < 1)
    (hCsh_open_b : Disjoint (C_sh.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range b.map)) :
    ∃ C_out : SmoothCap4D b,
      (∀ p : StandardHandle,
        C_out.disc.framing p ∈ Set.range C_sh.disc.framing ∨
        ∃ q : StandardHandle, r_lo ≤ ‖(q.1 : Euc2)‖ ∧ q.1 = p.1 ∧
          C_out.disc.framing p = S.baseMap (handleToEuc4 q)) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ < 1 →
        C_out.disc.framing p ∈ C_sh.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} ∨
        ∃ q : StandardHandle, r_lo ≤ ‖(q.1 : Euc2)‖ ∧ ‖(q.1 : Euc2)‖ < 1 ∧
          C_out.disc.framing p = S.baseMap (handleToEuc4 q)) ∧
      (∀ {α ρ_s : ℝ} (_hα0 : 0 < |α|) (hα16 : |α| ≤ 1 / 16)
        (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin α| / 4),
        let hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
        ∀ y ∈ Set.range (C_out.subCap hα16 hρs0 hρ32).disc.framing,
          y ∈ Set.range C_sh.disc.framing ∨
          ∃ q : StandardHandle, r_lo ≤ ‖(q.1 : Euc2)‖ ∧ (q.2 : Euc2) ≠ 0 ∧
            y = S.baseMap (handleToEuc4 q)) := by
  classical
  have hρ₀1 : ρ₀ ≤ 1 := hρ₀32.trans (by norm_num)
  let r₀ : ℝ := (2 * r_lo + 1) / 3
  let r₁ : ℝ := (r_lo + 2) / 3
  let r_mid : ℝ := r₀ + (r₁ - r₀) / 16
  have hrlo_r0 : r_lo < r₀ := by dsimp [r₀]; linarith
  have hr0_r1 : r₀ < r₁ := by dsimp [r₀, r₁]; linarith
  have hr1_lt1 : r₁ < 1 := by dsimp [r₁]; linarith
  have hr0_rmid : r₀ < r_mid := by dsimp [r_mid]; linarith
  have hrmid_lt : r_mid < r₀ + (r₁ - r₀) / 8 := by dsimp [r_mid]; linarith
  have hrmid_r1 : r_mid < r₁ := by dsimp [r_mid]; linarith
  let K_ann : Set Euc4 :=
    {z : Euc4 | r_lo ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKann_sub : K_ann ⊆ S.baseOpenDom := by
    intro z hz
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.2.1⟩,
       ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩)
    have hp_pb : p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
      p1bStep3_p181_norm_ge_half_in_puncturedDiscBase S.genus_pos
        (by change (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1])
    exact S.base_subset_dom ⟨p, hp_pb, by simp [p, handleToEuc4, euc2ProdToEuc4_euc4ToEuc2Prod]⟩
  have hKann_cpt : IsCompact K_ann := by
    have hcl : IsClosed K_ann :=
      (isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
    have hbd : K_ann ⊆ closedBall (0 : Euc4) 2 := fun z hz => by
      rw [mem_closedBall_zero_iff]
      have hle := norm_euc2ProdToEuc4_sub_le (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 0 0
      have h0 : euc2ProdToEuc4 (0, 0) = 0 := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [euc2ProdToEuc4_euc4ToEuc2Prod, h0, sub_zero, sub_zero, sub_zero] at hle
      linarith [hz.2.1, hz.2.2]
    exact (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl hbd
  obtain ⟨ε_B, hεB_pos, hεB_thick⟩ := hKann_cpt.exists_thickening_subset_open S.isOpen_baseOpenDom hKann_sub
  let ε_s : ℝ := min (ε_B / 4) (1 / 16)
  have hεs_pos : 0 < ε_s := lt_min (by positivity) (by norm_num)
  have hεs_16 : ε_s ≤ 1 / 16 := min_le_right _ _
  have hεs_B : 2 * ε_s < ε_B := by have : ε_s ≤ ε_B / 4 := min_le_left _ _; linarith
  have hAnn_dom : ∀ u v : Euc2, r_lo ≤ ‖u‖ → ‖u‖ ≤ 1 + ε_s → ‖v‖ ≤ 1 + ε_s →
      euc2ProdToEuc4 (u, v) ∈ S.baseOpenDom := by
    intro u v hu_lo hu_hi hv_hi
    let pr : Euc2 → Euc2 := fun w => if ‖w‖ ≤ 1 then w else ‖w‖⁻¹ • w
    have hpr_n : ∀ w : Euc2, ‖pr w‖ ≤ 1 := fun w => by
      dsimp only [pr]; split_ifs with h
      · exact h
      · have hp : 0 < ‖w‖ := by linarith
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    have hpr_lo : r_lo ≤ ‖pr u‖ := by
      dsimp only [pr]; split_ifs with h
      · exact hu_lo
      · have hp : 0 < ‖u‖ := by linarith
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']; exact hrlo_lt.le
    have hpr_d : ∀ w : Euc2, ‖w‖ ≤ 1 + ε_s → ‖w - pr w‖ ≤ ε_s := fun w hw => by
      dsimp only [pr]; split_ifs with h
      · rw [sub_self, norm_zero]; exact hεs_pos.le
      · push Not at h
        have hp : 0 < ‖w‖ := by linarith
        have hsub : w - ‖w‖⁻¹ • w = (1 - ‖w‖⁻¹) • w := by rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_of_nonneg (by have : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.le; linarith)]
        have hmul : (1 - ‖w‖⁻¹) * ‖w‖ = ‖w‖ - 1 := by field_simp [hp.ne']
        linarith
    refine hεB_thick (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (pr u, pr v),
      ⟨by simpa using hpr_lo, by simpa using hpr_n u, by simpa using hpr_n v⟩, ?_⟩)
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((norm_euc2ProdToEuc4_sub_le u v (pr u) (pr v)).trans
      (add_le_add (hpr_d u hu_hi) (hpr_d v hv_hi))) (by linarith)
  let sq_u : Euc2 → Euc2 := fun u =>
    let r := ‖u‖
    let s := p1bStep3_p181_s01 (1 + ε_s / 2) (1 + ε_s) r
    (((1 - s) * r + s * (1 + ε_s)) / r) • u
  let sq_v : Euc2 → Euc2 := fun v =>
    (1 - Real.smoothTransition ((‖v‖ ^ 2 - (1 + ε_s / 2) ^ 2) / ((1 + ε_s) ^ 2 - (1 + ε_s / 2) ^ 2))) • v
  have hsqu_cd : ContDiffOn ℝ ∞ sq_u {u : Euc2 | r_lo < ‖u‖} := by
    intro u hu
    have hu' : r_lo < ‖u‖ := hu
    have hne : u ≠ 0 := norm_pos_iff.mp (by linarith)
    have hn : ContDiffAt ℝ ∞ (fun w : Euc2 => ‖w‖) u := contDiffAt_norm (𝕜 := ℝ) hne
    have hs : ContDiffAt ℝ ∞ (fun w : Euc2 => p1bStep3_p181_s01 (1 + ε_s / 2) (1 + ε_s) ‖w‖) u :=
      (p1bStep3_p181_s01_contDiff _ _).contDiffAt.comp u hn
    have hsc : ContDiffAt ℝ ∞ (fun w : Euc2 =>
        ((1 - p1bStep3_p181_s01 (1 + ε_s / 2) (1 + ε_s) ‖w‖) * ‖w‖ +
          p1bStep3_p181_s01 (1 + ε_s / 2) (1 + ε_s) ‖w‖ * (1 + ε_s)) / ‖w‖) u :=
      (((contDiffAt_const.sub hs).mul hn).add (hs.mul contDiffAt_const)).div hn (norm_ne_zero_iff.mpr hne)
    exact (hsc.smul contDiffAt_id).contDiffWithinAt
  have hsqu_id : ∀ u : Euc2, r_lo < ‖u‖ → ‖u‖ ≤ 1 + ε_s / 2 → sq_u u = u := fun u hu1 hu2 => by
    have hpos : 0 < ‖u‖ := by linarith
    have hs0 : p1bStep3_p181_s01 (1 + ε_s / 2) (1 + ε_s) ‖u‖ = 0 := p1bStep3_p181_s01_zero (by linarith) hu2
    dsimp only [sq_u]; rw [hs0]; simp [div_self hpos.ne']
  have hsqu_bd : ∀ u : Euc2, r_lo < ‖u‖ → r_lo < ‖sq_u u‖ ∧ ‖sq_u u‖ ≤ 1 + ε_s := fun u hu => by
    have hpos : 0 < ‖u‖ := by linarith
    set s := p1bStep3_p181_s01 (1 + ε_s / 2) (1 + ε_s) ‖u‖
    have hs : 0 ≤ s ∧ s ≤ 1 := p1bStep3_p181_s01_mem_Icc (1 + ε_s / 2) (1 + ε_s) ‖u‖
    have hnum_pos : 0 < (1 - s) * ‖u‖ + s * (1 + ε_s) := by nlinarith
    have hnorm : ‖sq_u u‖ = (1 - s) * ‖u‖ + s * (1 + ε_s) := by
      dsimp only [sq_u]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hnum_pos.le hpos.le), div_mul_cancel₀ _ hpos.ne']
    rw [hnorm]; constructor
    · by_cases hs1 : s = 1
      · rw [hs1]; linarith
      · have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hs1
        have h1 : 0 < (1 - s) * (‖u‖ - r_lo) := mul_pos (by linarith) (by linarith)
        have h2 : 0 ≤ s * (1 + ε_s - r_lo) := mul_nonneg hs.1 (by linarith)
        linarith
    · by_cases hle : ‖u‖ ≤ 1 + ε_s
      · nlinarith
      · push Not at hle
        have hs1 : s = 1 := p1bStep3_p181_s01_one (by linarith) hle.le
        rw [hs1]; linarith
  have hsqv_cd : ContDiff ℝ ∞ sq_v := by
    unfold sq_v
    have hsq : ContDiff ℝ ∞ (fun v : Euc2 => ‖v‖ ^ 2) := by
      have : (fun v : Euc2 => ‖v‖ ^ 2) = fun v : Euc2 => (v 0) ^ 2 + (v 1) ^ 2 := funext euc2_norm_sq_expand
      rw [this]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((hsq.sub contDiff_const).div_const _))).smul contDiff_id
  have hsqv_id : ∀ v : Euc2, ‖v‖ ≤ 1 + ε_s / 2 → sq_v v = v := fun v hv => by
    unfold sq_v
    have hden : 0 < (1 + ε_s) ^ 2 - (1 + ε_s / 2) ^ 2 := by nlinarith
    have hnum : ‖v‖ ^ 2 - (1 + ε_s / 2) ^ 2 ≤ 0 := by nlinarith [norm_nonneg v]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le), sub_zero, one_smul]
  have hsqv_bd : ∀ v : Euc2, ‖sq_v v‖ ≤ 1 + ε_s := fun v => by
    unfold sq_v
    by_cases hv : ‖v‖ ≤ 1 + ε_s
    · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
      have h0 := Real.smoothTransition.nonneg ((‖v‖ ^ 2 - (1 + ε_s / 2) ^ 2) / ((1 + ε_s) ^ 2 - (1 + ε_s / 2) ^ 2))
      nlinarith [norm_nonneg v]
    · push Not at hv
      have hden : 0 < (1 + ε_s) ^ 2 - (1 + ε_s / 2) ^ 2 := by nlinarith
      have hge : 1 ≤ (‖v‖ ^ 2 - (1 + ε_s / 2) ^ 2) / ((1 + ε_s) ^ 2 - (1 + ε_s / 2) ^ 2) := by
        rw [one_le_div hden]; nlinarith [norm_nonneg v]
      rw [Real.smoothTransition.one_of_one_le hge, sub_self, zero_smul, norm_zero]; linarith
  have hDetour_norm_sq : ∀ t : ℝ, ∀ w : Euc2, ‖w‖ ≤ 1 + ε_s →
      ‖p181_detourV α₀ ρ₀ t w‖ ≤ 1 + ε_s := by
    intro t w hw
    have hw_lt : ‖w‖ < 3 / 2 := by linarith
    rw [p181_detourV_eq_affine hw_lt]
    have hat := p181_aTot_bounds hρ₀0 hρ₀1 t
    by_cases ht : 5 / 8 ≤ t
    · have hc0 : p181_c0 t = 0 := by unfold p181_c0; rw [p1bStep3_p181_s01_one (by norm_num) ht]; ring
      have hc1 : p181_c1 α₀ t = 0 := by unfold p181_c1; rw [p1bStep3_p181_s01_one (by norm_num) (by linarith)]; ring
      have hz : (WithLp.toLp 2 ![p181_c0 t, p181_c1 α₀ t] : Euc2) = 0 := by
        rw [hc0, hc1]; ext i; fin_cases i <;> simp
      rw [hz, add_zero, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg w]
    · push Not at ht
      have hs : p181_sSh t = 1 / 4 := by unfold p181_sSh; rw [p1bStep3_p181_s01_zero (by norm_num) (by linarith)]; ring
      have ha_hi : p181_aIn ρ₀ t ≤ 1 := by unfold p181_aIn; nlinarith [p1bStep3_p181_s01_mem_Icc (3 / 8) (1 / 2) t]
      have ha_lo : 0 ≤ p181_aIn ρ₀ t := by unfold p181_aIn; nlinarith [p1bStep3_p181_s01_mem_Icc (3 / 8) (1 / 2) t]
      have h_at : p181_aIn ρ₀ t * p181_sSh t ≤ 1 / 4 := by rw [hs]; nlinarith
      have hsin_pos : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi hα₀0 (by linarith [Real.two_le_pi])
      have hsin_le : Real.sin α₀ ≤ 1 / 200 := (Real.sin_le hα₀0.le).trans hα₀200
      have hc0_le : 0 ≤ p181_c0 t ∧ p181_c0 t ≤ 1 / 2 := by
        unfold p181_c0
        exact ⟨by nlinarith [p1bStep3_p181_s01_mem_Icc (1 / 2) (5 / 8) t, p1bStep3_p181_s01_mem_Icc (1 / 8) (1 / 4) t],
          by nlinarith [p1bStep3_p181_s01_mem_Icc (1 / 2) (5 / 8) t, p1bStep3_p181_s01_mem_Icc (1 / 8) (1 / 4) t]⟩
      have hc1_le : 0 ≤ p181_c1 α₀ t ∧ p181_c1 α₀ t ≤ 1 / 200 := by
        unfold p181_c1
        exact ⟨by nlinarith [p1bStep3_p181_s01_mem_Icc (1 / 4) (3 / 8) t],
          by nlinarith [p1bStep3_p181_s01_mem_Icc (1 / 4) (3 / 8) t]⟩
      have hc_norm : ‖(WithLp.toLp 2 ![p181_c0 t, p181_c1 α₀ t] : Euc2)‖ ≤ 5 / 8 := by
        have hsq : ‖(WithLp.toLp 2 ![p181_c0 t, p181_c1 α₀ t] : Euc2)‖ ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by
          rw [euc2_norm_sq_expand]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
        nlinarith [norm_nonneg (WithLp.toLp 2 ![p181_c0 t, p181_c1 α₀ t] : Euc2)]
      calc ‖(p181_aIn ρ₀ t * p181_sSh t) • w + WithLp.toLp 2 ![p181_c0 t, p181_c1 α₀ t]‖
          ≤ ‖(p181_aIn ρ₀ t * p181_sSh t) • w‖ + ‖(WithLp.toLp 2 ![p181_c0 t, p181_c1 α₀ t] : Euc2)‖ :=
            norm_add_le _ _
        _ = (p181_aIn ρ₀ t * p181_sSh t) * ‖w‖ + ‖(WithLp.toLp 2 ![p181_c0 t, p181_c1 α₀ t] : Euc2)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        _ ≤ (1 / 4) * (1 + ε_s) + 5 / 8 := by nlinarith [norm_nonneg w]
        _ ≤ 1 + ε_s := by linarith
  let F_in : Euc4 → M := fun z =>
    C_sh.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, p181_softClamp ((1 / 4 : ℝ) • sq_v (euc4ToEuc2Prod z).2)))
  let G_out : Euc4 → Euc4 := fun z =>
    p181_detourH r₀ r₁ α₀ ρ₀ (euc2ProdToEuc4 (sq_u (euc4ToEuc2Prod z).1, sq_v (euc4ToEuc2Prod z).2))
  let F_out : Euc4 → M := S.baseMap ∘ G_out
  let extM : Euc4 → M := fun z => if ‖(euc4ToEuc2Prod z).1‖ < r_mid then F_in z else F_out z
  have hOverlap : ∀ z : Euc4, r_lo < ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ < r₀ + (r₁ - r₀) / 8 → F_in z = F_out z := by
    intro z hlo hhi
    set u := (euc4ToEuc2Prod z).1
    set v := (euc4ToEuc2Prod z).2
    have hu_lt1 : ‖u‖ < 1 := by linarith
    have hsqu : sq_u u = u := hsqu_id u hlo (by linarith)
    set w := p181_softClamp ((1 / 4 : ℝ) • sq_v v)
    have hw_le1 : ‖w‖ ≤ 1 := (p181_softClamp_norm_le _).trans (by norm_num)
    let p_in : StandardHandle :=
      (⟨u, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨w, mem_closedBall_zero_iff.mpr hw_le1⟩)
    have hFin : F_in z = C_sh.disc.framing p_in := C_sh.disc.extMap_eq p_in
    rw [hFin, hCsh_col p_in (by change r_col ≤ ‖u‖; linarith)]
    have hSub_eq : (S.subStage hα₀abs hρ₀0 hρ₀32).baseMap (handleToEuc4 p_in) =
        S.baseMap (euc2ProdToEuc4 (u, normalStripBlendMap α₀ ρ₀ u w)) := rfl
    rw [hSub_eq, normalStripBlendMap_eq_affine (by linarith)]
    dsimp only [F_out, Function.comp_apply, G_out]
    rw [hsqu]
    unfold p181_detourH
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    have ht_le : (‖u‖ - r₀) / (r₁ - r₀) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [p181_detourV_eq_sub ht_le (sq_v v)]
  have hext_ev_in : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < r₀ + (r₁ - r₀) / 8 → extM =ᶠ[𝓝 z] F_in := by
    intro z hz
    have hO : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r₀ + (r₁ - r₀) / 8} :=
      isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const
    filter_upwards [hO.mem_nhds hz] with w hw
    dsimp only [extM]; split_ifs with h
    · rfl
    · exact (hOverlap w (by linarith) hw).symm
  have hext_ev_out : ∀ z : Euc4, r_lo < ‖(euc4ToEuc2Prod z).1‖ → extM =ᶠ[𝓝 z] F_out := by
    intro z hz
    have hO : IsOpen {w : Euc4 | r_lo < ‖(euc4ToEuc2Prod w).1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
    filter_upwards [hO.mem_nhds hz] with w hw
    dsimp only [extM]; split_ifs with h
    · exact hOverlap w hw (by linarith)
    · rfl
  have hFin_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in := by
    have hmap : ContDiff ℝ ∞ (fun z : Euc4 =>
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, p181_softClamp ((1 / 4 : ℝ) • sq_v (euc4ToEuc2Prod z).2))) :=
      contDiff_euc2ProdToEuc4.comp (euc4FstCLM.contDiff.prodMk
        (p181_softClamp_contDiff.comp ((hsqv_cd.comp euc4SndCLM.contDiff).const_smul (1 / 4 : ℝ))))
    exact C_sh.disc.contMDiff_extMap.comp hmap.contMDiff
  have hGout_in : ∀ z : Euc4, r_lo < ‖(euc4ToEuc2Prod z).1‖ → G_out z ∈ S.baseOpenDom := fun z hz => by
    have hsu := hsqu_bd (euc4ToEuc2Prod z).1 hz
    have hsv := hsqv_bd (euc4ToEuc2Prod z).2
    dsimp only [G_out, p181_detourH]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact hAnn_dom _ _ hsu.1.le hsu.2 (hDetour_norm_sq _ _ hsv)
  have hGout_cd : ContDiffOn ℝ ∞ G_out {z : Euc4 | r_lo < ‖(euc4ToEuc2Prod z).1‖} := by
    have hinner : ContDiffOn ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4 (sq_u (euc4ToEuc2Prod z).1, sq_v (euc4ToEuc2Prod z).2))
        {z : Euc4 | r_lo < ‖(euc4ToEuc2Prod z).1‖} :=
      contDiff_euc2ProdToEuc4.comp_contDiffOn
        ((hsqu_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz).prodMk
          (hsqv_cd.comp euc4SndCLM.contDiff).contDiffOn)
    exact (p181_detourH_props hr0_r1 hρ₀0 hρ₀1).1.comp hinner fun z hz => by
      simp only [mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith [(hsqu_bd (euc4ToEuc2Prod z).1 hz).1]
  have hext_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM := fun z => by
    by_cases h : ‖(euc4ToEuc2Prod z).1‖ < r_mid
    · exact (hFin_cd z).congr_of_eventuallyEq (hext_ev_in z (by linarith))
    · push Not at h
      have hz_lo : r_lo < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      have hO : IsOpen {w : Euc4 | r_lo < ‖(euc4ToEuc2Prod w).1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
      have hFout_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out z :=
        (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds (hGout_in z hz_lo))).comp z
          (hGout_cd.contDiffAt (hO.mem_nhds hz_lo)).contMDiffAt
      exact hFout_at.congr_of_eventuallyEq (hext_ev_out z hz_lo)
  have hfr_in_eq : ∀ p : StandardHandle, ‖(p.1 : Euc2)‖ < r_mid →
      extM (handleToEuc4 p) = C_sh.disc.framing (p.1, ⟨(1 / 4 : ℝ) • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩) := fun p hp => by
    have h1 : extM (handleToEuc4 p) = F_in (handleToEuc4 p) :=
      (hext_ev_in _ (by simpa [handleToEuc4] using lt_trans hp hrmid_lt)).self_of_nhds
    rw [h1]; dsimp only [F_in]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hsqv_id p.2.1 (by linarith [mem_closedBall_zero_iff.mp p.2.2]),
      p181_softClamp_eq_self (by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [mem_closedBall_zero_iff.mp p.2.2])]
    exact C_sh.disc.extMap_eq (p.1, ⟨(1 / 4 : ℝ) • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  have hfr_out_eq : ∀ p : StandardHandle, r_lo < ‖(p.1 : Euc2)‖ →
      extM (handleToEuc4 p) = S.baseMap (p181_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p)) := fun p hp => by
    have h1 : extM (handleToEuc4 p) = F_out (handleToEuc4 p) :=
      (hext_ev_out _ (by simpa [handleToEuc4] using hp)).self_of_nhds
    rw [h1]; dsimp only [F_out, Function.comp_apply, G_out]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hsqu_id p.1.1 hp (by linarith [mem_closedBall_zero_iff.mp p.1.2]),
      hsqv_id p.2.1 (by linarith [mem_closedBall_zero_iff.mp p.2.2])]
  let frC : C(StandardHandle, M) :=
    ⟨fun p => extM (handleToEuc4 p), hext_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  have hDetour_handle : ∀ p : StandardHandle, r_lo < ‖(p.1 : Euc2)‖ →
      ∃ q : StandardHandle, q.1 = p.1 ∧
        q.2.1 = p181_detourV α₀ ρ₀ ((‖(p.1 : Euc2)‖ - r₀) / (r₁ - r₀)) p.2.1 ∧
        handleToEuc4 q = p181_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p) ∧
        q ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun p hp => by
    let q : StandardHandle :=
      (p.1, ⟨p181_detourV α₀ ρ₀ ((‖(p.1 : Euc2)‖ - r₀) / (r₁ - r₀)) p.2.1,
        mem_closedBall_zero_iff.mpr (p181_detourV_norm_le_one hα₀0 hα₀200 hρ₀0 hρ₀1 _
          (mem_closedBall_zero_iff.mp p.2.2))⟩)
    exact ⟨q, rfl, rfl, by simp [q, handleToEuc4, p181_detourH, euc4ToEuc2Prod_euc2ProdToEuc4],
      p1bStep3_p181_norm_ge_half_in_puncturedDiscBase S.genus_pos (by change (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖; linarith)⟩
  let disc : CInfFramedDisc b :=
    { framing := frC
      agrees_boundary := fun q => by
        have hq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        change extM (handleToEuc4 q.1) = b.map q
        rw [hfr_out_eq q.1 (by linarith)]
        have ht1 : 7 / 8 ≤ (‖(q.1.1 : Euc2)‖ - r₀) / (r₁ - r₀) := by
          rw [hq1, le_div_iff₀ (by linarith)]; linarith
        have hEqH : p181_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 q.1) = handleToEuc4 q.1 := by
          unfold p181_detourH; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [p181_detourV_eq_id ht1]
        rw [hEqH]; exact S.agrees_b q
      disjoint_K := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
        change extM (handleToEuc4 p) ∈ K at hK
        by_cases hp : ‖(p.1 : Euc2)‖ < r_mid
        · rw [hfr_in_eq p hp] at hK
          exact Set.disjoint_left.mp C_sh.disc.disjoint_K (mem_range_self _) hK
        · push Not at hp
          rw [hfr_out_eq p (by linarith)] at hK
          obtain ⟨q, _, _, hqH, hqpb⟩ := hDetour_handle p (by linarith)
          rw [← hqH] at hK
          exact Set.disjoint_left.mp S.toThickened.disjoint_K
            (by rw [S.thickening_eq]; exact Or.inl ⟨handleToEuc4 q, ⟨q, hqpb, rfl⟩, rfl⟩) hK
      locally_injective := fun p => by
        by_cases hp : ‖(p.1 : Euc2)‖ < r_mid
        · let q_p : StandardHandle := (p.1, ⟨(1 / 4 : ℝ) • p.2.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
            nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
          obtain ⟨V_c, hVc_nhd, hVc_inj⟩ := C_sh.disc.locally_injective q_p
          let g_sh : StandardHandle → StandardHandle := fun x =>
            (x.1, ⟨(1 / 4 : ℝ) • x.2.1, by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
              nlinarith [mem_closedBall_zero_iff.mp x.2.2]⟩)
          have hg_cont : Continuous g_sh := Continuous.prodMk continuous_fst
            (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).const_smul (1 / 4 : ℝ)) _)
          have hO1 : IsOpen {x : StandardHandle | ‖(x.1 : Euc2)‖ < r_mid} :=
            isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
          refine ⟨{x : StandardHandle | ‖(x.1 : Euc2)‖ < r_mid} ∩ g_sh ⁻¹' V_c,
            Filter.inter_mem (hO1.mem_nhds hp) (hg_cont.continuousAt.preimage_mem_nhds hVc_nhd), ?_⟩
          intro x₁ hx₁ x₂ hx₂ hEq
          change extM (handleToEuc4 x₁) = extM (handleToEuc4 x₂) at hEq
          rw [hfr_in_eq x₁ hx₁.1, hfr_in_eq x₂ hx₂.1] at hEq
          have hgEq := hVc_inj hx₁.2 hx₂.2 hEq
          have h1 : x₁.1 = x₂.1 := by
            have := congrArg Prod.fst hgEq; exact this
          have h2 : (1 / 4 : ℝ) • x₁.2.1 = (1 / 4 : ℝ) • x₂.2.1 := by
            have := congrArg (fun a : StandardHandle => a.2.1) hgEq; exact this
          exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 (by norm_num : (1 / 4 : ℝ) ≠ 0) h2))
        · push Not at hp
          have hO2 : IsOpen {x : StandardHandle | r_lo < ‖(x.1 : Euc2)‖} :=
            isOpen_lt continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
          refine ⟨{x : StandardHandle | r_lo < ‖(x.1 : Euc2)‖}, hO2.mem_nhds (show r_lo < ‖(p.1 : Euc2)‖ by linarith), ?_⟩
          intro x₁ hx₁ x₂ hx₂ hEq
          change extM (handleToEuc4 x₁) = extM (handleToEuc4 x₂) at hEq
          rw [hfr_out_eq x₁ hx₁, hfr_out_eq x₂ hx₂] at hEq
          obtain ⟨q₁, _, _, hq1H, hq1pb⟩ := hDetour_handle x₁ hx₁
          obtain ⟨q₂, _, _, hq2H, hq2pb⟩ := hDetour_handle x₂ hx₂
          rw [← hq1H, ← hq2H] at hEq
          have hqEq := S.injOn_base ⟨q₁, hq1pb, rfl⟩ ⟨q₂, hq2pb, rfl⟩ hEq
          rw [hq1H, hq2H] at hqEq
          have hHinj := (p181_detourH_props hr0_r1 hρ₀0 hρ₀1).2.1
            ⟨by simpa [handleToEuc4] using lt_trans (by linarith : (0 : ℝ) < r_lo) hx₁,
             by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp x₁.2.2) (by norm_num)⟩
            ⟨by simpa [handleToEuc4] using lt_trans (by linarith : (0 : ℝ) < r_lo) hx₂,
             by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp x₂.2.2) (by norm_num)⟩ hqEq
          exact isEmbedding_handleToEuc4.injective hHinj
      extMap := extM
      contMDiff_extMap := hext_cd
      extMap_eq := fun _ => rfl }
  let C_out : SmoothCap4D b :=
    { disc := disc
      bij_fderiv := fun p => by
        by_cases hp : ‖(p.1 : Euc2)‖ < r_mid
        · let L : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((1 / 4 : ℝ) • euc4SndCLM))
          let q_p : StandardHandle := (p.1, ⟨(1 / 4 : ℝ) • p.2.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
            nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
          have hLp : L (handleToEuc4 p) = handleToEuc4 q_p := by
            change euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1, (1 / 4 : ℝ) • (euc4ToEuc2Prod (handleToEuc4 p)).2) = _
            simp [q_p, handleToEuc4]
          have hO : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r₀ + (r₁ - r₀) / 8 ∧ ‖(euc4ToEuc2Prod w).2‖ < 1 + ε_s / 2} :=
            (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
              (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
          have hev_L : extM =ᶠ[𝓝 (handleToEuc4 p)] (C_sh.disc.extMap ∘ L) := by
            filter_upwards [hext_ev_in (handleToEuc4 p) (by simpa [handleToEuc4] using lt_trans hp hrmid_lt),
              hO.mem_nhds ⟨by simpa [handleToEuc4] using lt_trans hp hrmid_lt,
                by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by linarith)⟩] with w hw1 hw2
            rw [hw1]; dsimp only [F_in, Function.comp_apply]
            rw [hsqv_id _ hw2.2.le, p181_softClamp_eq_self (by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [hw2.2, hεs_16])]; rfl
          have hev_ch : (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) =ᶠ[𝓝 (handleToEuc4 p)]
              ((chartAt Euc4 (C_sh.disc.extMap (handleToEuc4 q_p)) ∘ C_sh.disc.extMap) ∘ L) := by
            have hval : extM (handleToEuc4 p) = C_sh.disc.extMap (handleToEuc4 q_p) := by
              rw [← hLp]; exact hev_L.self_of_nhds
            rw [hval]; exact hev_L.fun_comp (chartAt Euc4 _)
          change Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p))
          rw [hev_ch.fderiv_eq]
          have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
              (chartAt Euc4 (C_sh.disc.extMap (handleToEuc4 q_p))) (C_sh.disc.extMap (handleToEuc4 q_p)) :=
            (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := _)).contMDiffAt
              ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))
          have hd1 : DifferentiableAt ℝ (chartAt Euc4 (C_sh.disc.extMap (handleToEuc4 q_p)) ∘ C_sh.disc.extMap)
              (L (handleToEuc4 p)) :=
            ((hch_at.comp (handleToEuc4 q_p) (C_sh.disc.contMDiff_extMap (handleToEuc4 q_p))).mdifferentiableAt (by simp)).differentiableAt
          rw [fderiv_comp (handleToEuc4 p) (by rwa [hLp]) L.differentiableAt, hLp, L.fderiv]
          have hL_bij : Function.Bijective L := by
            have hinj : Function.Injective L := fun x y hxy => by
              have hxy' : euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, (1 / 4 : ℝ) • (euc4ToEuc2Prod x).2) =
                  euc2ProdToEuc4 ((euc4ToEuc2Prod y).1, (1 / 4 : ℝ) • (euc4ToEuc2Prod y).2) := hxy
              have h1 : (euc4ToEuc2Prod x).1 = (euc4ToEuc2Prod y).1 := by
                simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hxy'
              have h2 : (1 / 4 : ℝ) • (euc4ToEuc2Prod x).2 = (1 / 4 : ℝ) • (euc4ToEuc2Prod y).2 := by
                simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).2) hxy'
              rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y,
                Prod.ext h1 (smul_right_injective Euc2 (by norm_num : (1 / 4 : ℝ) ≠ 0) h2)]
            exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
          exact (C_sh.bij_fderiv q_p).comp hL_bij
        · push Not at hp
          have hp_lo : r_lo < ‖(p.1 : Euc2)‖ := by linarith
          have hO : IsOpen {w : Euc4 | r_lo < ‖(euc4ToEuc2Prod w).1‖ ∧
              ‖(euc4ToEuc2Prod w).1‖ < 1 + ε_s / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ < 1 + ε_s / 2} :=
            (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
              ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
                (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
          have hev_H : extM =ᶠ[𝓝 (handleToEuc4 p)] (S.baseMap ∘ p181_detourH r₀ r₁ α₀ ρ₀) := by
            filter_upwards [hext_ev_out (handleToEuc4 p) (by simpa [handleToEuc4] using hp_lo),
              hO.mem_nhds ⟨by simpa [handleToEuc4] using hp_lo,
                by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.1.2) (by linarith),
                by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by linarith)⟩] with w hw1 hw2
            rw [hw1]; dsimp only [F_out, Function.comp_apply, G_out]
            rw [hsqu_id _ hw2.1 hw2.2.1.le, hsqv_id _ hw2.2.2.le, euc2ProdToEuc4_euc4ToEuc2Prod]
          have hHp_dom : p181_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p) ∈ S.baseOpenDom := by
            obtain ⟨q, _, _, hqH, hqpb⟩ := hDetour_handle p hp_lo
            rw [← hqH]; exact S.base_subset_dom ⟨q, hqpb, rfl⟩
          have hev_ch : (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) =ᶠ[𝓝 (handleToEuc4 p)]
              ((chartAt Euc4 (S.baseMap (p181_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p))) ∘ S.baseMap) ∘
                p181_detourH r₀ r₁ α₀ ρ₀) := by
            have hval : extM (handleToEuc4 p) = S.baseMap (p181_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p)) :=
              hev_H.self_of_nhds
            rw [hval]; exact hev_H.fun_comp (chartAt Euc4 _)
          change Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p))
          rw [hev_ch.fderiv_eq]
          have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
              (chartAt Euc4 (S.baseMap (p181_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p))))
              (S.baseMap (p181_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p))) :=
            (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := _)).contMDiffAt
              ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))
          have hd1 : DifferentiableAt ℝ
              (chartAt Euc4 (S.baseMap (p181_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p))) ∘ S.baseMap)
              (p181_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p)) :=
            ((hch_at.comp _ (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hHp_dom))).mdifferentiableAt (by simp)).differentiableAt
          have hOpenPos : IsOpen {w : Euc4 | 0 < ‖(euc4ToEuc2Prod w).1‖} :=
            isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
          have hd2 : DifferentiableAt ℝ (p181_detourH r₀ r₁ α₀ ρ₀) (handleToEuc4 p) :=
            ((p181_detourH_props hr0_r1 hρ₀0 hρ₀1).1.contDiffAt
              (hOpenPos.mem_nhds (by simpa [handleToEuc4] using lt_trans (by linarith : (0 : ℝ) < r_lo) hp_lo))).differentiableAt (by simp)
          rw [fderiv_comp (handleToEuc4 p) hd1 hd2]
          exact (S.bij_fderiv_baseMap _ hHp_dom).comp
            ((p181_detourH_props hr0_r1 hρ₀0 hρ₀1).2.2 (handleToEuc4 p)
              (by simpa [handleToEuc4] using lt_trans (by linarith : (0 : ℝ) < r_lo) hp_lo)
              (by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by norm_num)))
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
        replace hEq := hEq.symm
        change extM (handleToEuc4 p) = b.map q at hEq
        by_cases hlt : ‖(p.1 : Euc2)‖ < r_mid
        · rw [hfr_in_eq p hlt] at hEq
          let q_p : StandardHandle := (p.1, ⟨(1 / 4 : ℝ) • p.2.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
            nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
          exact Set.disjoint_left.mp hCsh_open_b ⟨q_p, hp, rfl⟩ ⟨q, hEq.symm⟩
        · push Not at hlt
          rw [hfr_out_eq p (by linarith), ← S.agrees_b q] at hEq
          obtain ⟨q', hq'1, _, hq'H, hq'pb⟩ := hDetour_handle p (by linarith)
          rw [← hq'H] at hEq
          have hqb_pb : q.1 ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
            p1bStep3_p181_norm_ge_half_in_puncturedDiscBase S.genus_pos
              (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
          have hInj := isEmbedding_handleToEuc4.injective
            (S.injOn_base ⟨q', hq'pb, rfl⟩ ⟨q.1, hqb_pb, rfl⟩ hEq)
          have hlt1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
          have hpq : p.1 = q.1.1 := hq'1.symm.trans (congrArg Prod.fst hInj)
          rw [hpq, mem_sphere_zero_iff_norm.mp q.2] at hlt1
          exact lt_irrefl 1 hlt1 }
  refine ⟨C_out, ?_, ?_, ?_⟩
  · intro p
    by_cases hlt : ‖(p.1 : Euc2)‖ < r_mid
    · left; change extM (handleToEuc4 p) ∈ _; rw [hfr_in_eq p hlt]; exact mem_range_self _
    · push Not at hlt; right
      obtain ⟨q, hq1, _, hqH, _⟩ := hDetour_handle p (by linarith)
      exact ⟨q, by rw [hq1]; linarith, hq1, (hfr_out_eq p (by linarith)).trans (congrArg S.baseMap hqH.symm)⟩
  · intro p hp
    by_cases hlt : ‖(p.1 : Euc2)‖ < r_mid
    · left; change extM (handleToEuc4 p) ∈ _; rw [hfr_in_eq p hlt]
      exact ⟨(p.1, ⟨(1 / 4 : ℝ) • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩), mem_ball_zero_iff.mpr hp, rfl⟩
    · push Not at hlt; right
      obtain ⟨q, hq1, _, hqH, _⟩ := hDetour_handle p (by linarith)
      exact ⟨q, by rw [hq1]; linarith, by rw [hq1]; exact hp, (hfr_out_eq p (by linarith)).trans (congrArg S.baseMap hqH.symm)⟩
  · intro α ρ_s hα0 hα16 hρs0 hρs
    dsimp only
    rintro y ⟨p, rfl⟩
    let hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
    set v_s : ClosedD2 := ⟨WithLp.toLp 2 ![ρ_s * p.2.1 0, Real.sin α + ρ_s * p.2.1 1],
      mem_closedBall_zero_iff.mpr (by
        have h1 := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32 (u := torusBaseE0)
          (mem_closedBall_zero_iff.mp p.2.2)
        rwa [normalStripBlendMap_eq_affine (by rw [norm_torusBaseE0]; norm_num)] at h1)⟩
    have hv1_ne : v_s.1 1 ≠ 0 := by
      simp only [v_s, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact fplus_affine_y_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
    have hsub_eq : (C_out.subCap hα16 hρs0 hρ32).disc.framing p = extM (handleToEuc4 (p.1, v_s)) := rfl
    rw [hsub_eq]
    by_cases hlt : ‖(p.1 : Euc2)‖ < r_mid
    · left; rw [hfr_in_eq (p.1, v_s) hlt]; exact mem_range_self _
    · push Not at hlt; right
      obtain ⟨q, hq1, hq2, hqH, _⟩ := hDetour_handle (p.1, v_s) (by linarith)
      refine ⟨q, by rw [hq1]; linarith, ?_, (hfr_out_eq (p.1, v_s) (by linarith)).trans (congrArg S.baseMap hqH.symm)⟩
      rw [hq2]
      exact p181_detourV_ne_zero hα₀0 hα₀200 hρ₀0 hρ₀sin _ (mem_closedBall_zero_iff.mp v_s.2) hv1_ne

end DetourCollar

/-! ## Section 2 — Zero-Sites `FramedSurface` Globally Embedded Lift -/

section NoSitesCapLift

lemma p1bStep3_p181_noSites_image_eq (r : FramedSurface) (hempty : r.sites.sites = ∅) :
    r.image = r.attachingBoundary.chart '' (closedUnitDisk ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    rcases r.sites.mem_surface_iff.mp hx with ⟨z, hz, rfl⟩ | ⟨p, hp, _, _, _⟩
    · exact ⟨(z, 0), ⟨hz.1, rfl⟩, rfl⟩
    · rw [hempty] at hp; exact hp.elim
  · rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hns := surface_of_no_sites hempty
    exact ⟨r.sites.planeInclusion z, r.sites.plane_mem_surface (hns.2.1.symm ▸ hz), rfl⟩

set_option maxHeartbeats 1200000 in
/-- Lifts any zero-sites OAI `FramedSurface` (`sites.sites = ∅`, e.g. a genus-0 Stage-6 surface)
into a globally embedded `SmoothCap4D b` whose every nonzero shift avoids `Φ '' r.image`. -/
theorem p1bStep3_p181_noSites_cap_lift
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r_cap : FramedSurface) (hempty : r_cap.sites.sites = ∅)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hrcap_W : r_cap.image ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ (ρ_max ρ_tube : ℝ), 0 < ρ_max ∧ 0 < ρ_tube ∧ 2 * ρ_max < ρ_tube ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
        ∀ {b : FramedDiskBoundary M K} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = Φ (r_cap.attachingBoundary.chart
              (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
          ∃ C : SmoothCap4D b,
            Function.Injective C.disc.framing ∧
            Set.range C.disc.framing ⊆ Φ '' W ∧
            Set.range C.disc.framing ⊆
              Φ '' (r_cap.chart '' (r_cap.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) ∧
            (∀ p : StandardHandle,
              C.disc.framing p = Φ (r_cap.attachingBoundary.chart
                (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
            (∀ {α ρ_s : ℝ} (_hα0 : 0 < |α|) (hα16 : |α| ≤ 1 / 16)
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin α| / 4),
              let hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
              Disjoint (Set.range (C.subCap hα16 hρs0 hρ32).disc.framing) (Φ '' r_cap.image)) := by
  classical
  have hns := surface_of_no_sites hempty
  obtain ⟨C_η, hC_pos, hC_bd⟩ := p1bStep3_collarChi_deriv_bound hη0
  obtain ⟨e_r, U_surf, O_base, _, ρ_tube, _, he_dif, he_eq,
    _, hU_sub, hρtube_pos, htube_sub, hOb_open, hOb_pd, hOb_src, hOb_surf, _, _, _, _⟩ :=
    p1bStep3_oai_stage_openTube r_cap hWo hrcap_W
  have hcl_Ob : closedUnitDisk ⊆ O_base := hns.2.1 ▸ hOb_pd
  obtain ⟨ε_d, hεd_pos, _hεd_thick⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hOb_open hcl_Ob
  let ρ_max : ℝ := min (1 / (4 * C_η)) (min ((1 - η / 2) / 2) (min (ρ_tube / 4) (min (ε_d / 4) (1 / 4))))
  have hρmax_pos : 0 < ρ_max :=
    lt_min (by positivity) (lt_min (by linarith) (lt_min (by positivity) (lt_min (by positivity) (by norm_num))))
  refine ⟨ρ_max, ρ_tube, hρmax_pos, hρtube_pos, ?_, ?_⟩
  · have : ρ_max ≤ ρ_tube / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  · intro ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd _hTW_id sgn hsgn hb_eq
    have hρC : ρ_base * C_η ≤ 1 / 4 := by
      have h1 : ρ_base ≤ 1 / (4 * C_η) := (hρ_lt.trans_le (min_le_left _ _)).le
      have h2 := mul_le_mul_of_nonneg_right h1 hC_pos.le
      have h3 : 1 / (4 * C_η) * C_η = 1 / 4 := by field_simp [hC_pos.ne']
      linarith
    have hρ_rad : ρ_base < (1 - η / 2) / 2 :=
      hρ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hρ_tube4 : ρ_base < ρ_tube / 4 :=
      hρ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    obtain ⟨hUp_open, hp_cd, hp_bij, hp_inj⟩ :=
      p1bStep3_polarCollarMap_contDiff_bij_inj hη0 (by linarith) hρ0 hsgn hC_pos hC_bd hρC hρ_rad
    let bc : Euc4 → complexTwoSpace := fun z => p1bStep3_polarCollarMap η ρ_base sgn (TW z)
    let U_dom : Set Euc4 := {z : Euc4 | |(euc4ToEuc2Prod z).2 1| < 3 / 2} ∩
      bc ⁻¹' (O_base ×ˢ ball (0 : ℂ) ρ_tube)
    have hUpol_o : IsOpen {z : Euc4 | |(euc4ToEuc2Prod z).2 1| < 3 / 2} :=
      isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous))
        continuous_const
    have hbc_cd : ContDiffOn ℝ ∞ bc {z : Euc4 | |(euc4ToEuc2Prod z).2 1| < 3 / 2} :=
      hp_cd.comp hTW_cd.contDiffOn fun z hz => by show |(euc4ToEuc2Prod (TW z)).2 1| < 3 / 2; rw [hTW_snd]; exact hz
    have hUdom_o : IsOpen U_dom :=
      hbc_cd.continuousOn.isOpen_inter_preimage hUpol_o (hOb_open.prod isOpen_ball)
    have hbc_handle : ∀ p : StandardHandle,
        ‖(bc (handleToEuc4 p)).1‖ ≤ ‖(p.1 : Euc2)‖ ∧ ‖(bc (handleToEuc4 p)).2‖ ≤ 2 * ρ_base := by
      intro p
      have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad
        (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
        (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
        (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
      have h1 : ‖(bc (handleToEuc4 p)).1‖ ≤ ‖(p.1 : Euc2)‖ := by
        have := hbd.1; rw [hTW_norm] at this; simpa [bc, handleToEuc4] using this
      exact ⟨h1, hbd.2.1⟩
    have hH_sub_U : handleToEuc4 '' (univ : Set StandardHandle) ⊆ U_dom := by
      rintro _ ⟨p, -, rfl⟩
      have hb := hbc_handle p
      have hv1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| < 3 / 2 := by
        have h1 : |(p.2 : Euc2) 1| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
      refine ⟨hv1, hcl_Ob (mem_closedUnitDisk_iff.mpr (hb.1.trans (mem_closedBall_zero_iff.mp p.1.2))),
        mem_ball_zero_iff.mpr (by linarith [hb.2, hρ_tube4])⟩
    let F_raw : Euc4 → M := fun z => Φ (r_cap.attachingBoundary.chart (bc z))
    have hF_reg : ∀ z ∈ U_dom,
        ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_raw z ∧
        Function.Bijective (fderiv ℝ (chartAt Euc4 (F_raw z) ∘ F_raw) z) := by
      intro z hz
      have hTW_in : |(euc4ToEuc2Prod (TW z)).2 1| < 3 / 2 := by rw [hTW_snd]; exact hz.1
      have hbc_at : ContDiffAt ℝ ∞ bc z :=
        (hp_cd.contDiffAt (hUp_open.mem_nhds hTW_in)).comp z hTW_cd.contDiffAt
      have hbc_bij : Function.Bijective (fderiv ℝ bc z) := by
        change Function.Bijective (fderiv ℝ (p1bStep3_polarCollarMap η ρ_base sgn ∘ TW) z)
        rw [fderiv_comp z ((hp_cd.contDiffAt (hUp_open.mem_nhds hTW_in)).differentiableAt (by simp))
          (hTW_cd.differentiable (by simp) z)]
        exact (hp_bij _ hTW_in).comp (hTW_bij z)
      have htb_ld : LocalDiffeoAt (r_cap.chart ∘ r_cap.sites.thickenedBase) (bc z) := by
        have h1 : LocalDiffeoAt r_cap.sites.thickenedBase (bc z) :=
          (r_cap.sites.diffeoOn_planeInclusion.localDiffeoAt _ (hOb_src hz.2.1)).prodMap
            (LocalDiffeoAt.id _)
        have h2 : LocalDiffeoAt r_cap.chart (r_cap.sites.thickenedBase (bc z)) := by
          have hmem : r_cap.sites.thickenedBase (bc z) ∈ e_r.source :=
            (htube_sub ⟨hOb_surf (mem_image_of_mem r_cap.sites.planeInclusion hz.2.1), hz.2.2⟩).1
          rw [← he_eq]; exact he_dif.localDiffeoAt _ hmem
        exact h1.join h2
      have hch_W : r_cap.attachingBoundary.chart (bc z) ∈ W :=
        (htube_sub ⟨hOb_surf (mem_image_of_mem r_cap.sites.planeInclusion hz.2.1), hz.2.2⟩).2
      obtain ⟨hmid_cd, hmid_bij⟩ := localDiffeoAt_euc_contDiffAt_and_bij_A9 htb_ld
      have hcomp_cd : ContDiffAt ℝ ∞ ((r_cap.chart ∘ r_cap.sites.thickenedBase) ∘ bc) z :=
        hmid_cd.comp z hbc_at
      have hcomp_bij : Function.Bijective (fderiv ℝ ((r_cap.chart ∘ r_cap.sites.thickenedBase) ∘ bc) z) := by
        rw [fderiv_comp z (hmid_cd.differentiableAt (by simp)) (hbc_at.differentiableAt (by simp))]
        exact hmid_bij.comp hbc_bij
      exact p1bStep3_contMDiff_comp_chart hWo hΦ_cd hΦ_bij hcomp_cd hcomp_bij hch_W
    have hF_inj : Function.Injective (fun p : StandardHandle => F_raw (handleToEuc4 p)) := by
      intro p₁ p₂ hEq
      have h1 := hH_sub_U ⟨p₁, mem_univ _, rfl⟩
      have h2 := hH_sub_U ⟨p₂, mem_univ _, rfl⟩
      have hs1 := htube_sub (a := (r_cap.sites.planeInclusion (bc (handleToEuc4 p₁)).1, (bc (handleToEuc4 p₁)).2))
        ⟨hOb_surf (mem_image_of_mem r_cap.sites.planeInclusion h1.2.1), h1.2.2⟩
      have hs2 := htube_sub (a := (r_cap.sites.planeInclusion (bc (handleToEuc4 p₂)).1, (bc (handleToEuc4 p₂)).2))
        ⟨hOb_surf (mem_image_of_mem r_cap.sites.planeInclusion h2.2.1), h2.2.2⟩
      have hcEq := hΦ_inj hs1.2 hs2.2 hEq
      have hpEq := e_r.injOn hs1.1 hs2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hcEq)
      have hz1 : (bc (handleToEuc4 p₁)).1 = (bc (handleToEuc4 p₂)).1 :=
        r_cap.sites.diffeoOn_planeInclusion.injOn (hOb_src h1.2.1) (hOb_src h2.2.1) (congrArg Prod.fst hpEq)
      have hz2 : (bc (handleToEuc4 p₁)).2 = (bc (handleToEuc4 p₂)).2 := by
        have := congrArg Prod.snd hpEq; exact this
      have hbcEq : bc (handleToEuc4 p₁) = bc (handleToEuc4 p₂) := Prod.ext hz1 hz2
      have htw_le : ∀ p : StandardHandle,
          ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ ≤ 1 ∧ |(euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1| ≤ 3 / 2 :=
        fun p => ⟨by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2,
          by rw [hTW_snd]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
             have h1' : |(p.2 : Euc2) 1| ≤ 1 :=
               (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
             linarith⟩
      exact isEmbedding_handleToEuc4.injective
        (hTW_inj (hp_inj (htw_le p₁).2 (htw_le p₂).2 hbcEq))
    obtain ⟨extM, hext_cd, hext_ev, hfr_eq⟩ :=
      extend_contMDiffOn_standardHandle_to_euc4 hUdom_o hH_sub_U
        (fun z hz => (hF_reg z hz).1.contMDiffWithinAt)
    let frC : C(StandardHandle, M) :=
      ⟨fun p => extM (handleToEuc4 p), hext_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    have hfr_sub_tube : Set.range frC ⊆
        Φ '' (r_cap.chart '' (r_cap.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) := by
      rintro _ ⟨p, rfl⟩
      change extM (handleToEuc4 p) ∈ _; rw [hfr_eq p]
      have hb := hbc_handle p
      have hcl : (bc (handleToEuc4 p)).1 ∈ r_cap.sites.puncturedDisk :=
        hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr (hb.1.trans (mem_closedBall_zero_iff.mp p.1.2))
      exact ⟨_, ⟨(r_cap.sites.planeInclusion (bc (handleToEuc4 p)).1, (bc (handleToEuc4 p)).2),
        ⟨r_cap.sites.plane_mem_surface hcl, mem_closedBall_zero_iff.mpr hb.2⟩, rfl⟩, rfl⟩
    have hfr_sub_W : Set.range frC ⊆ Φ '' W := by
      rintro _ ⟨p, rfl⟩
      change extM (handleToEuc4 p) ∈ _; rw [hfr_eq p]
      have h1 := hH_sub_U ⟨p, mem_univ _, rfl⟩
      exact ⟨_, (htube_sub ⟨hOb_surf (mem_image_of_mem r_cap.sites.planeInclusion h1.2.1), h1.2.2⟩).2, rfl⟩
    let disc : CInfFramedDisc b :=
      { framing := frC
        agrees_boundary := fun q => by change extM (handleToEuc4 q.1) = _; rw [hfr_eq q.1, hb_eq q]
        disjoint_K := hW_K.mono_left hfr_sub_W
        locally_injective := fun _ => ⟨univ, univ_mem, (fun p₁ _ p₂ _ h => hF_inj (by
          change extM (handleToEuc4 p₁) = extM (handleToEuc4 p₂) at h
          rwa [hfr_eq p₁, hfr_eq p₂] at h))⟩
        extMap := extM
        contMDiff_extMap := hext_cd
        extMap_eq := fun _ => rfl }
    let C : SmoothCap4D b :=
      { disc := disc
        bij_fderiv := fun p => by
          have hev : (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) =ᶠ[𝓝 (handleToEuc4 p)]
              (chartAt Euc4 (F_raw (handleToEuc4 p)) ∘ F_raw) := by
            rw [hfr_eq p]
            exact (hext_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩).fun_comp (chartAt Euc4 (F_raw (handleToEuc4 p)))
          change Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p))
          rw [hev.fderiv_eq]
          exact (hF_reg _ (hH_sub_U ⟨p, mem_univ _, rfl⟩)).2
        open_disj_bdy := by
          rw [Set.disjoint_left]
          rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
          have hEq' : F_raw (handleToEuc4 p) = F_raw (handleToEuc4 q.1) := by
            have h1 := hfr_eq p; have h2 := hfr_eq q.1
            have h3 := hb_eq q
            exact h1.symm.trans (hEq.symm.trans h3)
          have hpq := hF_inj hEq'
          have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
          rw [hpq, mem_sphere_zero_iff_norm.mp q.2] at hlt
          exact lt_irrefl 1 hlt }
    refine ⟨C, fun p₁ p₂ h => hF_inj (by change F_raw _ = F_raw _; rw [← hfr_eq p₁, ← hfr_eq p₂]; exact h),
      hfr_sub_W, hfr_sub_tube, fun p => hfr_eq p, ?_⟩
    intro α ρ_s hα0 hα16 hρs0 hρs
    let hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨y, hy_img, hEq⟩
    set p' : StandardHandle := (p.1, ⟨WithLp.toLp 2 ![ρ_s * p.2.1 0, Real.sin α + ρ_s * p.2.1 1],
      mem_closedBall_zero_iff.mpr (by
        have h1 := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32 (u := torusBaseE0)
          (mem_closedBall_zero_iff.mp p.2.2)
        rwa [normalStripBlendMap_eq_affine (by rw [norm_torusBaseE0]; norm_num)] at h1)⟩)
    have hEq' : C.disc.framing p' = Φ y := hEq.symm
    change extM (handleToEuc4 p') = Φ y at hEq'
    rw [hfr_eq p'] at hEq'
    have hy_in : y ∈ r_cap.attachingBoundary.chart '' (closedUnitDisk ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
      rwa [← p1bStep3_p181_noSites_image_eq r_cap hempty]
    rcases hy_in with ⟨⟨z₀, w₀⟩, ⟨hz₀, hw₀⟩, rfl⟩
    have hw0 : w₀ = 0 := hw₀; subst hw0
    have h1 := hH_sub_U ⟨p', mem_univ _, rfl⟩
    have hs1 := htube_sub (a := (r_cap.sites.planeInclusion (bc (handleToEuc4 p')).1, (bc (handleToEuc4 p')).2))
      ⟨hOb_surf (mem_image_of_mem r_cap.sites.planeInclusion h1.2.1), h1.2.2⟩
    have hs2 := htube_sub (a := (r_cap.sites.planeInclusion z₀, 0))
      ⟨hOb_surf (mem_image_of_mem r_cap.sites.planeInclusion (hcl_Ob hz₀)), mem_ball_self hρtube_pos⟩
    have hcEq := hΦ_inj hs1.2 hs2.2 hEq'
    have hpEq := e_r.injOn hs1.1 hs2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hcEq)
    have him0 : (bc (handleToEuc4 p')).2.im = 0 := by
      have h2 : (bc (handleToEuc4 p')).2 = 0 := congrArg Prod.snd hpEq
      rw [h2]; simp
    have hv1_ne : (euc4ToEuc2Prod (TW (handleToEuc4 p'))).2 1 ≠ 0 := by
      rw [hTW_snd]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p', Matrix.cons_val_one, Matrix.cons_val_zero]
      exact fplus_affine_y_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
    have hv1_bd : |(euc4ToEuc2Prod (TW (handleToEuc4 p'))).2 1| ≤ 1 := by
      rw [hTW_snd]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p'.2.1 1).trans (mem_closedBall_zero_iff.mp p'.2.2)
    exact fplus_polarCollarMap_im_ne_zero hρ0 hsgn hv1_bd hv1_ne him0

end NoSitesCapLift

/-! ## Section 3 — Stage-6 Full Real-Normal Neighborhood & `subStage` Zero-`im` Disjointness -/

section Stage6RealNormal

/-- Full-surface version of `p1bStep3_sub1E_stage6_realNormal_nbhd`: the open neighborhood `V_supp`
contains ALL of `r₆.surface.image`, and every point of `r₆.support ∩ V_supp` (including all
arbitrarily twisted `.first` caps `r₆.cap p`) has `(e_r.symm y).2.im = 0`. -/
theorem p1bStep3_p181_stage6_realNormal_nbhd_full (r₆ : TowerStage .partiallyCapped)
    {W : Set complexTwoSpace} (hWo : IsOpen W) (hr₆_W : r₆.support ⊆ W) :
    ∃ (e_r : OpenPartialHomeomorph (r₆.surface.sites.ambientSurface × ℂ) complexTwoSpace)
      (U_surf : Set r₆.surface.sites.ambientSurface) (ρ_tube : ℝ) (V_supp : Set complexTwoSpace),
      r₆.surface.sites.zeroSection ⊆ e_r.source ∧
      DiffeoOn (⇑e_r) e_r.source ∧
      (⇑e_r = r₆.surface.chart) ∧
      IsOpen U_surf ∧ r₆.surface.sites.surface ⊆ U_surf ∧ 0 < ρ_tube ∧
      U_surf ×ˢ ball (0 : ℂ) ρ_tube ⊆ e_r.source ∩ r₆.surface.chart ⁻¹' W ∧
      IsOpen V_supp ∧ r₆.surface.image ⊆ V_supp ∧
      V_supp ⊆ e_r '' (U_surf ×ˢ ball (0 : ℂ) (ρ_tube / 2)) ∧
      (∀ y ∈ V_supp, y ∈ r₆.support → (e_r.symm y).2.im = 0) := by
  classical
  obtain ⟨e_r, U_surf, _, _, ρ_tube, hzero_src, he_dif, he_eq,
    hU_open, hU_sub, hρ_pos, htube_sub, _⟩ :=
    p1bStep3_oai_stage_openTube r₆.surface hWo (r₆.body.trans hr₆_W)
  let W_half : Set complexTwoSpace := e_r '' (U_surf ×ˢ ball (0 : ℂ) (ρ_tube / 2))
  have hWhalf_open : IsOpen W_half :=
    e_r.isOpen_image_of_subset_source (hU_open.prod isOpen_ball)
      ((Set.prod_mono Subset.rfl (ball_subset_ball (by linarith))).trans (htube_sub.trans inter_subset_left))
  have hSurf_Whalf : r₆.surface.image ⊆ W_half := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨(s, 0), ⟨hU_sub hs, mem_ball_self (by positivity)⟩, ?_⟩
    rw [congrFun he_eq]; rfl
  have hCap_split (p : r₆.surface.sites.sites) :
      ∃ K_in : Set complexTwoSpace, IsCompact K_in ∧ Disjoint K_in r₆.surface.image ∧
        ∀ y ∈ (r₆.cap p.1).image, y ∉ K_in →
          y ∈ W_half ∧ (e_r.symm y).2.im = 0 := by
    have hgerm : SameBoundaryGerm (r₆.cap p.1).attachingBoundary.chart
        (r₆.surface.outgoingBoundary (p, .first)).chart := r₆.boundaryMatches rfl p
    obtain ⟨V_g, hVg_nhds, hVg_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm
    obtain ⟨V_g', hVg'_open, hVg'_sub, hVg'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVg_nhds
    obtain ⟨δ_g, hδg_pos, hδg_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVg'_open hVg'_sub
    let δ : ℝ := min (δ_g / 2) (min (ρ_tube / 4) (1 / 2))
    have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    let K_in : Set complexTwoSpace :=
      (r₆.cap p.1).attachingBoundary.chart '' (closedBall (0 : ℂ) (1 - δ) ×ˢ ({(0 : ℂ)} : Set ℂ))
    have hKin_sub_int : K_in ⊆ (r₆.cap p.1).interiorImage := by
      rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hz_lt1 : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
      have hz_pd : z ∈ (r₆.cap p.1).sites.puncturedDisk := ⟨mem_closedUnitDisk_iff.mpr hz_lt1.le, by
        rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]; intro q hq
        rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩
      refine ⟨⟨(r₆.cap p.1).sites.planeInclusion z, (r₆.cap p.1).sites.plane_mem_surface hz_pd, rfl⟩, ?_⟩
      rintro ⟨u, hu, hEq⟩
      rcases attachingCircle_iff.mp hu with ⟨hu1, hu2⟩
      have hu_pd : u.1 ∈ (r₆.cap p.1).sites.puncturedDisk := ⟨mem_closedUnitDisk_iff.mpr hu1.le, by
        rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]; intro q hq
        rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩
      have hEq' : (r₆.cap p.1).parametrization ((r₆.cap p.1).sites.planeInclusion u.1) =
          (r₆.cap p.1).parametrization ((r₆.cap p.1).sites.planeInclusion z) := by
        have hEq0 : (r₆.cap p.1).chart ((r₆.cap p.1).sites.planeInclusion u.1, u.2) =
            (r₆.cap p.1).chart ((r₆.cap p.1).sites.planeInclusion z, 0) := hEq
        rwa [hu2] at hEq0
      have hpl := (r₆.cap p.1).embeddingOn_parametrization.injOn
        ((r₆.cap p.1).sites.plane_mem_surface hu_pd) ((r₆.cap p.1).sites.plane_mem_surface hz_pd) hEq'
      have hz_eq := (r₆.cap p.1).sites.diffeoOn_planeInclusion.injOn
        ((r₆.cap p.1).sites.puncturedDisk_subset_chart hu_pd)
        ((r₆.cap p.1).sites.puncturedDisk_subset_chart hz_pd) hpl
      rw [← hz_eq] at hz_lt1; linarith
    have hKin_cpt : IsCompact K_in := by
      have hcont : ContinuousOn (r₆.cap p.1).attachingBoundary.chart
          (closedBall (0 : ℂ) (1 - δ) ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
        have heq : (r₆.cap p.1).attachingBoundary.chart = (r₆.cap p.1).chart ∘ (r₆.cap p.1).sites.thickenedBase := rfl
        rw [heq]
        refine (r₆.cap p.1).diffeoOn.cont.comp ((r₆.cap p.1).sites.thickenedBase_diffeoOn.cont.mono ?_) ?_
        · rintro ⟨z, w⟩ ⟨hz, hw⟩
          have hw0 : w = 0 := hw; subst hw0
          have hz_le : ‖z‖ ≤ 1 := (mem_closedBall_zero_iff.mp hz).trans (by linarith)
          exact ⟨⟨mem_closedUnitDisk_iff.mpr hz_le, by
            rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]; intro q hq
            rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩, rfl⟩
        · rintro ⟨z, w⟩ ⟨hz, hw⟩
          have hw0 : w = 0 := hw; subst hw0
          have hz_le : ‖z‖ ≤ 1 := (mem_closedBall_zero_iff.mp hz).trans (by linarith)
          exact ⟨(r₆.cap p.1).sites.plane_mem_surface ⟨mem_closedUnitDisk_iff.mpr hz_le, by
            rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]; intro q hq
            rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩, rfl⟩
      exact ((isCompact_closedBall (0 : ℂ) (1 - δ)).prod isCompact_singleton).image_of_continuousOn hcont
    have hKin_disj : Disjoint K_in r₆.surface.image :=
      (r₆.disjointFromSurface rfl p.1 p.2).symm.mono_left hKin_sub_int
    refine ⟨K_in, hKin_cpt, hKin_disj, fun y hy hy_nK => ?_⟩
    rw [p1bStep3_p181_noSites_image_eq (r₆.cap p.1) (r₆.capsHaveNoSites rfl p.1 p.2)] at hy
    rcases hy with ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz_gt : 1 - δ < ‖z‖ := by
      by_contra hle; push Not at hle
      exact hy_nK ⟨(z, 0), ⟨mem_closedBall_zero_iff.mpr hle, rfl⟩, rfl⟩
    have hz_le : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
    have hrad1 : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
    have hz_Vg : (z, (0 : ℂ)) ∈ V_g := hVg'_mem (hδg_thick (Metric.mem_thickening_iff.mpr
      ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have hsc := scale_radialDirection z
        have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
          rw [sub_smul, one_smul, hsc]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
        have hδ_g2 : δ ≤ δ_g / 2 := min_le_left _ _
        linarith⟩))
    have hEq_ch := hVg_eq (z, 0) hz_Vg
    rw [FramedSurface.outgoingBoundary_eq, Function.comp_apply, HandleSites.outletChart_base] at hEq_ch
    have hgen_mem : r₆.surface.sites.generatingCircle p.1 .first (radialDirection z) ∈ r₆.surface.sites.surface :=
      (r₆.surface.sites.axisCircles_subset_interior
        (r₆.surface.sites.generatingCircle_axisCircles p.2 .first _)).1
    have ht_lt : ‖((TorusFactor.first.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ < ρ_tube / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, TorusFactor.signedDistance, id_eq, abs_of_nonneg (by linarith)]
      have hδ_r : δ ≤ ρ_tube / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hpt_mem : (r₆.surface.sites.generatingCircle p.1 .first (radialDirection z),
        ((TorusFactor.first.signedDistance (1 - ‖z‖) : ℝ) : ℂ)) ∈ U_surf ×ˢ ball (0 : ℂ) (ρ_tube / 2) :=
      ⟨hU_sub hgen_mem, mem_ball_zero_iff.mpr ht_lt⟩
    have hpt_src : (r₆.surface.sites.generatingCircle p.1 .first (radialDirection z),
        ((TorusFactor.first.signedDistance (1 - ‖z‖) : ℝ) : ℂ)) ∈ e_r.source :=
      (htube_sub ⟨hpt_mem.1, ball_subset_ball (by linarith) hpt_mem.2⟩).1
    have hEq_er : (r₆.cap p.1).attachingBoundary.chart (z, 0) =
        e_r (r₆.surface.sites.generatingCircle p.1 .first (radialDirection z),
          ((TorusFactor.first.signedDistance (1 - ‖z‖) : ℝ) : ℂ)) := by
      rw [hEq_ch, congrFun he_eq]
    refine ⟨⟨_, hpt_mem, hEq_er.symm⟩, ?_⟩
    rw [hEq_er, e_r.left_inv hpt_src]; simp
  let _instS : Fintype r₆.surface.sites.sites := r₆.surface.sites.finite.fintype
  choose K_in hKin_cpt hKin_disj hKin_prop using hCap_split
  let K_bad : Set complexTwoSpace := ⋃ p : r₆.surface.sites.sites, K_in p
  have hKbad_cl : IsClosed K_bad := (isCompact_iUnion hKin_cpt).isClosed
  let V_supp : Set complexTwoSpace := W_half \ K_bad
  have hVsupp_open : IsOpen V_supp := hWhalf_open.sdiff hKbad_cl
  have hSurf_Vsupp : r₆.surface.image ⊆ V_supp := fun y hy =>
    ⟨hSurf_Whalf hy, by
      intro hmem; rcases mem_iUnion.mp hmem with ⟨p, hp⟩
      exact Set.disjoint_left.mp (hKin_disj p) hp hy⟩
  refine ⟨e_r, U_surf, ρ_tube, V_supp, hzero_src, he_dif, he_eq,
    hU_open, hU_sub, hρ_pos, htube_sub, hVsupp_open, hSurf_Vsupp, sdiff_subset, ?_⟩
  intro y hy hy_sup
  rw [r₆.support_eq_caps_union rfl] at hy_sup
  rcases hy_sup with hyS | hyC
  · rcases hyS with ⟨s, hs, rfl⟩
    have hmem_src : (s, (0 : ℂ)) ∈ e_r.source :=
      (htube_sub ⟨hU_sub hs, mem_ball_self hρ_pos⟩).1
    have heq_e : r₆.surface.parametrization s = e_r (s, 0) := by
      rw [congrFun he_eq]; rfl
    rw [heq_e, e_r.left_inv hmem_src]; simp
  · rcases mem_iUnion₂.mp hyC with ⟨p, hp, hyp⟩
    have hnot : y ∉ K_in ⟨p, hp⟩ := fun h => hy.2 (mem_iUnion.mpr ⟨⟨p, hp⟩, h⟩)
    exact (hKin_prop ⟨p, hp⟩ y hyp hnot).2

set_option maxHeartbeats 1200000 in
/-- `S.subStage α ρ` (`α ≠ 0`) avoids the entire `{w.im = 0, ‖w‖ < ρ_tube}` slice of `r.chart`. -/
theorem p1bStep3_p181_oaiStage_subStage_disj_zeroIm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (r : FramedSurface) {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hΦ_inj : InjOn Φ W)
    {e_r : OpenPartialHomeomorph (r.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf : Set r.sites.ambientSurface} {ρ_tube : ℝ}
    (he_eq : ⇑e_r = r.chart) (hsurf_sub : r.sites.surface ⊆ U_surf)
    (htube_sub : U_surf ×ˢ ball (0 : ℂ) ρ_tube ⊆ e_r.source ∩ r.chart ⁻¹' W)
    {η ρ_base sgn : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) (hρ0 : 0 < ρ_base) (hsgn : |sgn| = 1)
    (hρ_tube : 2 * ρ_base < ρ_tube) (hρ_eta : ρ_base < η / 2)
    {TW : Euc4 → Euc4}
    (hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
    (hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
    (hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
    (hη_sites : ∀ p ∈ r.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hρ_lam : 2 * Real.pi * (ρ_base / 8) ≤ 1)
    {instF : Fintype r.sites.sites}
    (e : Fin (Fintype.card r.sites.sites) ≃ r.sites.sites)
    (S : SmoothModelSurfaceStage4D b) (hG : S.toThickened.genus = Fintype.card r.sites.sites)
    (hS_torus : ∀ (j : Fin (Fintype.card r.sites.sites)) (z : Euc4),
      S.torusMap (j.cast hG.symm) z =
        Φ (r.chart (Prod.map (r.sites.torusInclusion (e j).1) id
          (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (ρ_base / 8)) (ρ_base / 8) sgn z))))
    (hS_base : ∀ p : StandardHandle, p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos →
      ∃ u' : ClosedD2,
        (∀ j : Fin (Fintype.card r.sites.sites), (e j).1.radius ≤ ‖euc2ToComplex_A9 u'.1 - (e j).1.center‖) ∧
        S.baseMap (handleToEuc4 p) =
          Φ (r.chart (r.sites.thickenedBase
            (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (u', p.2)))))))
    {α ρ_s : ℝ} (hα0 : 0 < |α|) (hα : |α| ≤ 1 / 200) (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin α| / 4) :
    have hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 (hα.trans (by norm_num)) hρs
    Disjoint (S.subStage hα hρs0 hρ32).toThickened.thickening
      (Φ '' (r.chart '' {x : r.sites.ambientSurface × ℂ |
        x.1 ∈ U_surf ∧ ‖x.2‖ < ρ_tube ∧ x.2.im = 0})) := by
  have hα16 : |α| ≤ 1 / 16 := hα.trans (by norm_num)
  have hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
  have hρ_rad : ρ_base < (1 - η / 2) / 2 := by linarith
  have hsgn_ne : sgn ≠ 0 := by intro h0; rw [h0, abs_zero] at hsgn; norm_num at hsgn
  have hlam0 : 0 < 2 * Real.pi * (ρ_base / 8) := by positivity
  have hρtor0 : 0 < ρ_base / 8 := by positivity
  rw [Set.disjoint_left]
  rintro y hyS ⟨_, ⟨⟨s, w⟩, ⟨hs, hw_lt, hw_im⟩, rfl⟩, rfl⟩
  have hsw_src := htube_sub ⟨hs, mem_ball_zero_iff.mpr hw_lt⟩
  rw [(S.subStage hα hρs0 hρ32).thickening_eq] at hyS
  rcases hyS with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hyT
  · set v_sh : ClosedD2 := ⟨normalStripBlendMap α ρ_s p.1.1 p.2.1,
      mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32 (mem_closedBall_zero_iff.mp p.2.2))⟩
    have hEq' : S.baseMap (handleToEuc4 (p.1, v_sh)) = Φ (r.chart (s, w)) := by
      change S.baseMap (baseStripMap4D α ρ_s (handleToEuc4 p)) = Φ (r.chart (s, w)) at hEq
      have harg : baseStripMap4D α ρ_s (handleToEuc4 p) = handleToEuc4 (p.1, v_sh) := by
        simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v_sh]
      rwa [harg] at hEq
    obtain ⟨u', hu'_sites, hS_eq⟩ := hS_base (p.1, v_sh) hp
    rw [hS_eq] at hEq'
    set pc := p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (u', v_sh)))
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad
      (u := (euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).1)
      (v := (euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).2)
      (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp u'.2)
      (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp v_sh.2)
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
    have hpc1_pd : pc.1 ∈ r.sites.puncturedDisk := by
      refine ⟨mem_closedUnitDisk_iff.mpr (by
        have h1 : ‖pc.1‖ ≤ ‖(euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).1‖ := hbd.1
        rw [hTW_norm] at h1
        have hu'1 : ‖(u' : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u'.2
        have h1' : ‖pc.1‖ ≤ ‖(u' : Euc2)‖ := by simpa [handleToEuc4] using h1
        exact h1'.trans hu'1), ?_⟩
      intro hmem
      rcases mem_iUnion₂.mp hmem with ⟨q, hq, hqin⟩
      let jq := e.symm ⟨q, hq⟩
      have hq_eq : (e jq).1 = q := by simp [jq]
      have hdist_lt : ‖pc.1 - (e jq).1.center‖ < (e jq).1.radius := by
        rw [← hq_eq] at hqin
        rw [ScaledDisk.mem_image_iff, mem_ball_zero_iff] at hqin
        have hinv : (e jq).1.inverse.parametrize pc.1 = ((e jq).1.radius⁻¹ : ℝ) • (pc.1 - (e jq).1.center) := by
          change (-(e jq).1.radius⁻¹) • (e jq).1.center + (e jq).1.radius⁻¹ • pc.1 = _; rw [neg_smul, smul_sub]; abel
        rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (e jq).1.radius_pos.le)] at hqin
        have := mul_lt_mul_of_pos_left hqin (e jq).1.radius_pos
        rwa [← mul_assoc, mul_inv_cancel₀ (e jq).1.radius_pos.ne', one_mul, mul_one] at this
      by_cases hu_le : ‖(u' : Euc2)‖ ≤ 1 - η / 2
      · have htw_eq : TW (handleToEuc4 (u', v_sh)) = handleToEuc4 (u', v_sh) :=
          hTW_id _ (by simpa [handleToEuc4] using hu_le)
        have hpc1 : pc.1 = euc2ToComplex_A9 u'.1 := by
          dsimp only [pc]; rw [htw_eq, p1bStep3_polarCollarMap_eq_inner (by simpa [handleToEuc4] using hu_le)]
          simp [handleToEuc4]
        rw [hpc1] at hdist_lt; linarith [hu'_sites jq]
      · push Not at hu_le
        have hgt : 1 - η / 2 < ‖(euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).1‖ := by
          rw [hTW_norm]; simpa [handleToEuc4] using hu_le
        have hpc_norm : 1 - η < ‖pc.1‖ := by
          dsimp only [pc]; rw [p1bStep3_polarCollarMap_eq_outer hgt]
          have hch := p1bStep3_collarChi_mem_Icc η ‖(euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).1‖
          have hcos := Real.cos_le_one ((euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).2 1 / 8)
          have h1 : p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).1‖ *
              Real.cos ((euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).2 1 / 8) ≤ 1 := by nlinarith [hch.1, hch.2, hcos]
          have hpos_r : 0 < ‖(euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).1‖ -
              ρ_base * p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).1‖ *
                Real.cos ((euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).2 1 / 8) := by nlinarith
          dsimp only [p1bStep3_radNorm2D]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos_r.le (by linarith)),
            LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)]
          nlinarith
        have htri : ‖pc.1‖ ≤ ‖pc.1 - (e jq).1.center‖ + ‖(e jq).1.center‖ := by
          have := norm_add_le (pc.1 - (e jq).1.center) (e jq).1.center; simpa using this
        linarith [hη_sites (e jq).1 (e jq).2, (e jq).1.radius_pos]
    have hpc_src := htube_sub (a := (r.sites.planeInclusion pc.1, pc.2))
      ⟨hsurf_sub (r.sites.plane_mem_surface hpc1_pd),
        mem_ball_zero_iff.mpr (lt_of_le_of_lt hbd.2.1 hρ_tube)⟩
    have hcEq := hΦ_inj hpc_src.2 hsw_src.2 hEq'
    have hpEq := e_r.injOn hpc_src.1 hsw_src.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hcEq)
    have him0 : pc.2.im = 0 := by rw [congrArg Prod.snd hpEq]; exact hw_im
    have hv1_ne : (euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).2 1 ≠ 0 := by
      rw [hTW_snd]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v_sh]
      exact fplus_normalStripBlend_y_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
    have hv1_bd : |(euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).2 1| ≤ 1 := by
      rw [hTW_snd]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_sh.1 1).trans (mem_closedBall_zero_iff.mp v_sh.2)
    exact fplus_polarCollarMap_im_ne_zero hρ0 hsgn hv1_bd hv1_ne him0
  · rcases mem_iUnion.mp hyT with ⟨j, z, hz_mpt, hEq⟩
    let j0 : Fin (Fintype.card r.sites.sites) := j.cast hG
    have hj_eq : j = j0.cast hG.symm := by ext; rfl
    rcases hz_mpt with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, -⟩, rfl⟩
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφ : ‖φ.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hstrip_mem : torusStripMap α ρ_s (torusThickMap θ.1 φ.1 v.1) ∈ modelPuncturedTorus4D :=
      torusStripMap_maps_modelPuncturedTorus4D hα16 hρs0 hρ32 ⟨_, ⟨((θ, φ), v), ⟨hq, trivial⟩, rfl⟩, rfl⟩
    change S.torusMap j (torusStripMap α ρ_s (torusThickMap θ.1 φ.1 v.1)) = _ at hEq
    rw [torusStripMap_on_thick hθ hφ hv] at hstrip_mem hEq
    rcases hstrip_mem with ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hq', -⟩, hEq_st⟩
    have hθ' : ‖θ'.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ'.2
    have hφ' : ‖φ'.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ'.2
    have hv' : ‖v'.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v'.2
    have hv_eq : v'.1 = normalStripMap α ρ_s v.1 := by
      have h1 := (torusThickInv_leftInverse hθ' hφ' hv').2.2
      dsimp only at hEq_st
      rw [hEq_st] at h1
      have hnv : ‖normalStripMap α ρ_s v.1‖ ≤ 1 := by
        have := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32 (u := 0) hv
        rwa [normalStripBlendMap_eq_strip (by simp)] at this
      have h2 := (torusThickInv_leftInverse ((norm_circlePinchMap (thetaPinchScale ρ_s v.1) θ.1).trans hθ)
        ((norm_circlePinchMap (phiPinchScale ρ_s v.1) φ.1).trans hφ) hnv).2.2
      exact h1.symm.trans h2
    rw [← hEq_st, hj_eq, hS_torus j0] at hEq
    set tw := p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (ρ_base / 8)) (ρ_base / 8) sgn
      (torusThickMap θ'.1 φ'.1 v'.1)
    have htw1 : tw.1 ∈ puncturedTorus :=
      p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hρ_lam hq' v'
    have htw2_eq : tw.2 = p1bStep3_normalSign sgn ((ρ_base / 8) • euc2ToComplex_A9 v'.1) := by
      dsimp only [tw, p1bStep3_oaiTorusPinchedMapSigned]
      rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hθ' hφ' hv']
    have htw2_lt : ‖tw.2‖ < ρ_tube := by
      rw [htw2_eq]
      have hns : ‖p1bStep3_normalSign sgn ((ρ_base / 8) • euc2ToComplex_A9 v'.1)‖ =
          ‖(ρ_base / 8) • euc2ToComplex_A9 v'.1‖ := by
        have hsq : ‖p1bStep3_normalSign sgn ((ρ_base / 8) • euc2ToComplex_A9 v'.1)‖ ^ 2 =
            ‖(ρ_base / 8) • euc2ToComplex_A9 v'.1‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply, Complex.normSq_apply]
          have hs2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
          simp only [p1bStep3_normalSign]
          have : (sgn * ((ρ_base / 8) • euc2ToComplex_A9 v'.1).im) *
              (sgn * ((ρ_base / 8) • euc2ToComplex_A9 v'.1).im) =
              ((ρ_base / 8) • euc2ToComplex_A9 v'.1).im * ((ρ_base / 8) • euc2ToComplex_A9 v'.1).im := by
            linear_combination ((ρ_base / 8) • euc2ToComplex_A9 v'.1).im ^ 2 * hs2
          linarith
        nlinarith [norm_nonneg (p1bStep3_normalSign sgn ((ρ_base / 8) • euc2ToComplex_A9 v'.1)),
          norm_nonneg ((ρ_base / 8) • euc2ToComplex_A9 v'.1)]
      rw [hns, norm_smul, Real.norm_of_nonneg hρtor0.le, LinearIsometryEquiv.norm_map]
      nlinarith
    have hpin_src := htube_sub (a := (r.sites.torusInclusion (e j0).1 tw.1, tw.2))
      ⟨hsurf_sub (r.sites.torus_mem_surface (e j0).2 _ htw1), mem_ball_zero_iff.mpr htw2_lt⟩
    have hcEq := hΦ_inj hpin_src.2 hsw_src.2 hEq
    have hpEq := e_r.injOn hpin_src.1 hsw_src.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hcEq)
    have him0 : tw.2.im = 0 := by rw [congrArg Prod.snd hpEq]; exact hw_im
    rw [htw2_eq, hv_eq] at him0
    have hy_ne := fplus_normalStrip_y_ne_zero hα0 hα16 hρs0 hρs hv
    simp only [p1bStep3_normalSign, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at him0
    exact mul_ne_zero hsgn_ne (mul_ne_zero hρtor0.ne' hy_ne) him0

end Stage6RealNormal

/-! ## Section 4 — Height-2 Grope Horizontal Slice (`v₁ = 0`): Compactness, `subGrope 0` Shrinkage & Disjointness -/

section Grope2HorizSlice

/-- The compact horizontal (`v₁ = 0`, and `v = 0` on `3/4 < ‖u‖`) 3D slice of a `SmoothModelSurfaceStage4D b`. -/
def p1bStep3_p181_stageHorizSlice
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) : Set M :=
  S.baseMap '' (handleToEuc4 '' {p : StandardHandle |
      p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos ∧ (p.2 : Euc2) 1 = 0 ∧
      (3 / 4 < ‖(p.1 : Euc2)‖ → (p.2 : Euc2) 0 = 0)}) ∪
  ⋃ j : Fin S.toThickened.genus,
    S.torusMap j '' {z : Euc4 | ∃ q : BoundaryS1 × BoundaryS1, q ∈ torusPunctured2D ∧
      ∃ v : ClosedD2, (v.1 : Euc2) 1 = 0 ∧ z = torusThickMap q.1.1 q.2.1 v.1}

/-- The compact horizontal (`v₁ = 0`) slice across Stages 1 & 2 of a height-2 `SmoothModelGrope4D b 2`. -/
def p1bStep3_p181_grope2_horizSlice
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2) : Set M :=
  p1bStep3_p181_stageHorizSlice G.stage ∪
  (⋃ j : Fin G.stage.toThickened.genus, p1bStep3_p181_stageHorizSlice (G.childA j).stage) ∪
  (⋃ j : Fin G.stage.toThickened.genus, p1bStep3_p181_stageHorizSlice (G.childB j).stage)

lemma p1bStep3_p181_stageHorizSlice_subset_thickening
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) :
    p1bStep3_p181_stageHorizSlice S ⊆ S.toThickened.thickening := by
  rw [S.thickening_eq]
  refine union_subset
    ((image_mono (image_mono (by exact fun _ h => h.1))).trans subset_union_left)
    ((iUnion_mono fun j => image_mono ?_).trans subset_union_right)
  rintro z ⟨q, hq, v, -, rfl⟩
  exact ⟨(q, v), ⟨hq, trivial⟩, rfl⟩

lemma p1bStep3_p181_grope2_horizSlice_subset_bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2) :
    p1bStep3_p181_grope2_horizSlice G ⊆ SmoothModelGrope4D.bodyCarrier G := by
  refine union_subset (union_subset
    ((p1bStep3_p181_stageHorizSlice_subset_thickening G.stage).trans (subset_union_left.trans subset_union_left))
    (iUnion_subset fun j =>
      ((p1bStep3_p181_stageHorizSlice_subset_thickening (G.childA j).stage).trans
        (subset_union_left.trans subset_union_left)).trans
        ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childA l)) j).trans
          (subset_union_right.trans subset_union_left))))
    (iUnion_subset fun j =>
      ((p1bStep3_p181_stageHorizSlice_subset_thickening (G.childB j).stage).trans
        (subset_union_left.trans subset_union_left)).trans
        ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childB l)) j).trans subset_union_right))

lemma p1bStep3_p181_isCompact_stageHorizSlice
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) :
    IsCompact (p1bStep3_p181_stageHorizSlice S) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hBase_cpt : IsCompact (handleToEuc4 '' {p : StandardHandle |
      p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos ∧ (p.2 : Euc2) 1 = 0 ∧
      (3 / 4 < ‖(p.1 : Euc2)‖ → (p.2 : Euc2) 0 = 0)}) := by
    have hcl_pb : IsClosed (puncturedDiscBase S.toThickened.genus S.genus_pos) :=
      isClosed_puncturedDiscBase S.toThickened.genus S.genus_pos
    have hcl_y : IsClosed {p : StandardHandle | (p.2 : Euc2) 1 = 0} :=
      isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const
    have hcl_out : IsClosed {p : StandardHandle | 3 / 4 < ‖(p.1 : Euc2)‖ → (p.2 : Euc2) 0 = 0} := by
      have hEq : {p : StandardHandle | 3 / 4 < ‖(p.1 : Euc2)‖ → (p.2 : Euc2) 0 = 0} =
          ({p : StandardHandle | 3 / 4 < ‖(p.1 : Euc2)‖} ∩ {p : StandardHandle | (p.2 : Euc2) 0 ≠ 0})ᶜ := by
        ext p; simp only [mem_compl_iff, mem_inter_iff, mem_ofPred_eq, not_and, not_not]
      rw [hEq]
      exact ((isOpen_lt continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).inter
        (isOpen_ne.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).isClosed_compl
    exact (hcl_pb.inter (hcl_y.inter hcl_out)).isCompact.image isEmbedding_handleToEuc4.continuous
  have hTor_cpt : ∀ j : Fin S.toThickened.genus, IsCompact {z : Euc4 |
      ∃ q : BoundaryS1 × BoundaryS1, q ∈ torusPunctured2D ∧
      ∃ v : ClosedD2, (v.1 : Euc2) 1 = 0 ∧ z = torusThickMap q.1.1 q.2.1 v.1} := fun _ => by
    let P : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) :=
      torusPunctured2D ×ˢ {v : ClosedD2 | (v.1 : Euc2) 1 = 0}
    have hP_cl : IsClosed P := by
      refine IsClosed.prod ?_ ?_
      · exact isClosed_le continuous_const
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
            (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
      · exact isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val)
          continuous_const
    have hcont : Continuous (fun x : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
        torusThickMap x.1.1.1 x.1.2.1 x.2.1) := by
      unfold torusThickMap
      refine contDiff_euc2ProdToEuc4.continuous.comp (Continuous.prodMk ?_ ?_)
      · exact (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
      · exact (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    have hEq : {z : Euc4 | ∃ q : BoundaryS1 × BoundaryS1, q ∈ torusPunctured2D ∧
        ∃ v : ClosedD2, (v.1 : Euc2) 1 = 0 ∧ z = torusThickMap q.1.1 q.2.1 v.1} =
        (fun x : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap x.1.1.1 x.1.2.1 x.2.1) '' P := by
      ext z; constructor
      · rintro ⟨q, hq, v, hv, rfl⟩; exact ⟨(q, v), ⟨hq, hv⟩, rfl⟩
      · rintro ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩; exact ⟨q, hq, v, hv, rfl⟩
    rw [hEq]; exact hP_cl.isCompact.image hcont
  refine (hBase_cpt.image_of_continuousOn
      (S.contMDiffOn_baseMap.continuousOn.mono
        (fun _ ⟨p, hp, hEq⟩ => S.base_subset_dom ⟨p, hp.1, hEq⟩))).union ?_
  refine isCompact_iUnion fun j => (hTor_cpt j).image_of_continuousOn
    ((S.contMDiffOn_torusMap j).continuousOn.mono fun z hz => ?_)
  rcases hz with ⟨q, hq, v, -, rfl⟩
  exact S.torus_subset_dom j ⟨(q, v), ⟨hq, trivial⟩, rfl⟩

lemma p1bStep3_p181_isCompact_grope2_horizSlice
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2) :
    IsCompact (p1bStep3_p181_grope2_horizSlice G) :=
  ((p1bStep3_p181_isCompact_stageHorizSlice G.stage).union
    (isCompact_iUnion fun j => p1bStep3_p181_isCompact_stageHorizSlice (G.childA j).stage)).union
    (isCompact_iUnion fun j => p1bStep3_p181_isCompact_stageHorizSlice (G.childB j).stage)

set_option maxHeartbeats 800000 in
/-- For ANY open `U ⊇ p1bStep3_p181_stageHorizSlice S`, there exists `ρ₀ ∈ (0, 1/32]` such that
for ALL `0 < ρ ≤ ρ₀`, `(S.subStage 0 ρ).toThickened.thickening ⊆ U`! -/
theorem p1bStep3_p181_stage_subStage_zero_subset_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {U : Set M} (hUo : IsOpen U) (hU_sub : p1bStep3_p181_stageHorizSlice S ⊆ U) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 / 32 ∧
      ∀ {ρ : ℝ} (hρ0 : 0 < ρ) (_hρ : ρ ≤ ρ₀) (hρ32 : ρ ≤ 1 / 32),
        (S.subStage (by norm_num : |(0 : ℝ)| ≤ 1 / 200) hρ0 hρ32).toThickened.thickening ⊆ U := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  -- Base thickening radius `δ_b`:
  let A_b : Set Euc4 := handleToEuc4 '' {p : StandardHandle |
      p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos ∧ (p.2 : Euc2) 1 = 0 ∧
      (3 / 4 < ‖(p.1 : Euc2)‖ → (p.2 : Euc2) 0 = 0)}
  have hAb_cpt : IsCompact A_b := by
    have hcl_pb : IsClosed (puncturedDiscBase S.toThickened.genus S.genus_pos) :=
      isClosed_puncturedDiscBase S.toThickened.genus S.genus_pos
    have hcl_y : IsClosed {p : StandardHandle | (p.2 : Euc2) 1 = 0} :=
      isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const
    have hcl_out : IsClosed {p : StandardHandle | 3 / 4 < ‖(p.1 : Euc2)‖ → (p.2 : Euc2) 0 = 0} := by
      have hEq : {p : StandardHandle | 3 / 4 < ‖(p.1 : Euc2)‖ → (p.2 : Euc2) 0 = 0} =
          ({p : StandardHandle | 3 / 4 < ‖(p.1 : Euc2)‖} ∩ {p : StandardHandle | (p.2 : Euc2) 0 ≠ 0})ᶜ := by
        ext p; simp only [mem_compl_iff, mem_inter_iff, mem_ofPred_eq, not_and, not_not]
      rw [hEq]
      exact ((isOpen_lt continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).inter
        (isOpen_ne.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).isClosed_compl
    exact (hcl_pb.inter (hcl_y.inter hcl_out)).isCompact.image isEmbedding_handleToEuc4.continuous
  have hOb_open : IsOpen (S.baseOpenDom ∩ S.baseMap ⁻¹' U) :=
    S.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage S.isOpen_baseOpenDom hUo
  have hAb_sub : A_b ⊆ S.baseOpenDom ∩ S.baseMap ⁻¹' U := by
    rintro z ⟨p, hp, rfl⟩
    exact ⟨S.base_subset_dom ⟨p, hp.1, rfl⟩, hU_sub (Or.inl ⟨_, ⟨p, hp, rfl⟩, rfl⟩)⟩
  obtain ⟨δ_b, hδb_pos, hδb_thick⟩ := hAb_cpt.exists_thickening_subset_open hOb_open hAb_sub
  -- Torus thickening radii `δ'_j`:
  have hTor_ex : ∀ j : Fin S.toThickened.genus, ∃ δ' : ℝ, 0 < δ' ∧
      ∀ (q : BoundaryS1 × BoundaryS1) (_hq : q ∈ torusPunctured2D) (v : ClosedD2),
        |(v.1 : Euc2) 1| < δ' → S.torusMap j (torusThickMap q.1.1 q.2.1 v.1) ∈ U := fun j => by
    let A_t : Set Euc4 := {z : Euc4 | ∃ q : BoundaryS1 × BoundaryS1, q ∈ torusPunctured2D ∧
      ∃ v : ClosedD2, (v.1 : Euc2) 1 = 0 ∧ z = torusThickMap q.1.1 q.2.1 v.1}
    let P : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) :=
      torusPunctured2D ×ˢ {v : ClosedD2 | (v.1 : Euc2) 1 = 0}
    have hP_cl : IsClosed P :=
      (isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).prod
      (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val)
        continuous_const)
    let fT : (BoundaryS1 × BoundaryS1) × ClosedD2 → Euc4 := fun x => torusThickMap x.1.1.1 x.1.2.1 x.2.1
    have hfT_cont : Continuous fT := by
      change Continuous (fun x : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
        euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * x.2.1 0) • x.1.1.1, (1 + (1 / 4 : ℝ) * x.2.1 1) • x.1.2.1))
      refine contDiff_euc2ProdToEuc4.continuous.comp (Continuous.prodMk ?_ ?_)
      · exact (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
      · exact (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    have hAt_eq : A_t = fT '' P := by
      ext z; constructor
      · rintro ⟨q, hq, v, hv, rfl⟩; exact ⟨(q, v), ⟨hq, hv⟩, rfl⟩
      · rintro ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩; exact ⟨q, hq, v, hv, rfl⟩
    have hAt_cpt : IsCompact A_t := hAt_eq ▸ hP_cl.isCompact.image hfT_cont
    have hOt_open : IsOpen (S.torusOpenDom j ∩ (S.torusMap j) ⁻¹' U) :=
      (S.contMDiffOn_torusMap j).continuousOn.isOpen_inter_preimage (S.isOpen_torusOpenDom j) hUo
    have hAt_sub : A_t ⊆ S.torusOpenDom j ∩ (S.torusMap j) ⁻¹' U := by
      rintro z hz
      rcases hz with ⟨q, hq, v, hv, rfl⟩
      exact ⟨S.torus_subset_dom j ⟨(q, v), ⟨hq, trivial⟩, rfl⟩,
        hU_sub (Or.inr (mem_iUnion.mpr ⟨j, _, ⟨q, hq, v, hv, rfl⟩, rfl⟩))⟩
    obtain ⟨δ_t, hδt_pos, hδt_thick⟩ := hAt_cpt.exists_thickening_subset_open hOt_open hAt_sub
    have huc := isCompact_univ.uniformContinuousOn_of_continuous hfT_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ', hδ'_pos, hδ'⟩ := huc δ_t hδt_pos
    refine ⟨δ', hδ'_pos, fun q hq v hv1 => ?_⟩
    have hv0_le : |v.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans (mem_closedBall_zero_iff.mp v.2)
    let v₀ : ClosedD2 := ⟨WithLp.toLp 2 ![v.1 0, 0], mem_closedBall_zero_iff.mpr (by
      have hsq : ‖(WithLp.toLp 2 ![v.1 0, 0] : Euc2)‖ ^ 2 ≤ 1 := by
        rw [euc2_norm_sq_expand]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [sq_abs (v.1 0), abs_nonneg (v.1 0)]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![v.1 0, 0] : Euc2)])⟩
    have hdist_vv0 : dist v v₀ < δ' := by
      change dist v.1 v₀.1 < δ'
      rw [dist_eq_norm]
      have hsq : ‖v.1 - v₀.1‖ ^ 2 = (v.1 1) ^ 2 := by
        rw [euc2_norm_sq_expand]; simp [v₀]
      have hnorm : ‖v.1 - v₀.1‖ = |v.1 1| := by
        have h1 : ‖v.1 - v₀.1‖ ^ 2 = |v.1 1| ^ 2 := by rw [sq_abs]; exact hsq
        nlinarith [norm_nonneg (v.1 - v₀.1), abs_nonneg (v.1 1)]
      rw [hnorm]; exact hv1
    have hdist_x : dist (q, v) (q, v₀) < δ' := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hdist_vv0
    have hmem_th : torusThickMap q.1.1 q.2.1 v.1 ∈ Metric.thickening δ_t A_t :=
      Metric.mem_thickening_iff.mpr ⟨fT (q, v₀), ⟨q, hq, v₀, by simp [v₀], rfl⟩,
        hδ' (q, v) (mem_univ _) (q, v₀) (mem_univ _) hdist_x⟩
    exact (hδt_thick hmem_th).2
  choose δ_tor hδtor_pos hδtor using hTor_ex
  let sR : Finset ℝ := insert (1 / 32 : ℝ) (insert (δ_b / 4) (Finset.univ.image fun j => δ_tor j / 4))
  let ρ₀ : ℝ := sR.min' (Finset.insert_nonempty _ _)
  have hρ₀_pos : 0 < ρ₀ := by
    dsimp only [ρ₀]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [sR, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | ⟨j, rfl⟩
    · norm_num
    · positivity
    · linarith [hδtor_pos j]
  have hρ₀_32 : ρ₀ ≤ 1 / 32 := Finset.min'_le sR _ (by simp [sR])
  refine ⟨ρ₀, hρ₀_pos, hρ₀_32, fun {ρ} hρ0 hρ hρ32 => ?_⟩
  have hα0 : |(0 : ℝ)| ≤ 1 / 200 := by norm_num
  have hα16 : |(0 : ℝ)| ≤ 1 / 16 := by norm_num
  have hρ_b : ρ ≤ δ_b / 4 := hρ.trans (Finset.min'_le sR _ (by simp [sR]))
  intro y hy
  rw [(S.subStage hα0 hρ0 hρ32).thickening_eq] at hy
  rcases hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyT
  · set v' := normalStripBlendMap 0 ρ p.1.1 p.2.1
    have hv'_le : ‖v'‖ ≤ 1 := normalStripBlendMap_maps_closedD2 hα16 hρ0 hρ32 (mem_closedBall_zero_iff.mp p.2.2)
    have hv'1_le : |v' 1| ≤ 2 * ρ := by
      have h1 := normalStripBlendMap_y_in_band hα16 hρ0 hρ32 (u := p.1.1) (mem_closedBall_zero_iff.mp p.2.2)
      rwa [Real.sin_zero, sub_zero] at h1
    have hv'0_le : |v' 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 0).trans hv'_le
    have harg_b : baseStripMap4D 0 ρ (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, v') := by
      simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']
    have hmem_th : baseStripMap4D 0 ρ (handleToEuc4 p) ∈ Metric.thickening δ_b A_b := by
      rw [harg_b]
      by_cases hu34 : 3 / 4 < ‖(p.1 : Euc2)‖
      · let v₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
        refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 (p.1, v₀), ⟨(p.1, v₀), ⟨hp, by simp [v₀], fun _ => by simp [v₀]⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hsub := norm_euc2ProdToEuc4_sub_le p.1.1 v' p.1.1 0
        rw [sub_self, norm_zero, zero_add, sub_zero] at hsub
        have hv'_aff : v' = ρ • p.2.1 := by
          dsimp only [v']; rw [normalStripBlendMap_eq_affine hu34.le, Real.sin_zero, zero_add]
          ext i; fin_cases i <;> simp
        have hnv' : ‖v'‖ ≤ ρ := by
          rw [hv'_aff, norm_smul, Real.norm_of_nonneg hρ0.le]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2]
        have hhd : handleToEuc4 (p.1, v₀) = euc2ProdToEuc4 (p.1.1, 0) := rfl
        rw [hhd]; linarith
      · let v₀ : ClosedD2 := ⟨WithLp.toLp 2 ![v' 0, 0], mem_closedBall_zero_iff.mpr (by
          have hsq : ‖(WithLp.toLp 2 ![v' 0, 0] : Euc2)‖ ^ 2 ≤ 1 := by
            rw [euc2_norm_sq_expand]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            nlinarith [sq_abs (v' 0), abs_nonneg (v' 0)]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![v' 0, 0] : Euc2)])⟩
        refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 (p.1, v₀), ⟨(p.1, v₀), ⟨hp, by simp [v₀], fun hgt => (hu34 hgt).elim⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hsub := norm_euc2ProdToEuc4_sub_le p.1.1 v' p.1.1 v₀.1
        rw [sub_self, norm_zero, zero_add] at hsub
        have hsq : ‖v' - v₀.1‖ ^ 2 = (v' 1) ^ 2 := by rw [euc2_norm_sq_expand]; simp [v₀]
        have hnorm : ‖v' - v₀.1‖ = |v' 1| := by
          have h1 : ‖v' - v₀.1‖ ^ 2 = |v' 1| ^ 2 := by rw [sq_abs]; exact hsq
          nlinarith [norm_nonneg (v' - v₀.1), abs_nonneg (v' 1)]
        have hhd : handleToEuc4 (p.1, v₀) = euc2ProdToEuc4 (p.1.1, v₀.1) := rfl
        rw [hhd]; linarith
    exact (hδb_thick hmem_th).2
  · rcases mem_iUnion.mp hyT with ⟨j, z, hz_mpt, rfl⟩
    have hρ_j : ρ ≤ δ_tor j / 4 := hρ.trans (Finset.min'_le sR _ (by
      simp only [sR, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr ⟨j, rfl⟩)))
    rcases hz_mpt with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, -⟩, rfl⟩
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφ : ‖φ.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hstrip_mem : torusStripMap 0 ρ (torusThickMap θ.1 φ.1 v.1) ∈ modelPuncturedTorus4D :=
      torusStripMap_maps_modelPuncturedTorus4D hα16 hρ0 hρ32 ⟨_, ⟨((θ, φ), v), ⟨hq, trivial⟩, rfl⟩, rfl⟩
    change S.torusMap j (torusStripMap 0 ρ (torusThickMap θ.1 φ.1 v.1)) ∈ U
    rw [torusStripMap_on_thick hθ hφ hv] at hstrip_mem ⊢
    rcases hstrip_mem with ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hq', -⟩, hEq_st⟩
    have hv_eq : v'.1 = normalStripMap 0 ρ v.1 := by
      have h1 := (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ'.2)
        (mem_sphere_zero_iff_norm.mp φ'.2) (mem_closedBall_zero_iff.mp v'.2)).2.2
      dsimp only at hEq_st; rw [hEq_st] at h1
      have hnv : ‖normalStripMap 0 ρ v.1‖ ≤ 1 := by
        have := normalStripBlendMap_maps_closedD2 hα16 hρ0 hρ32 (u := 0) hv
        rwa [normalStripBlendMap_eq_strip (by simp)] at this
      have h2 := (torusThickInv_leftInverse ((norm_circlePinchMap (thetaPinchScale ρ v.1) θ.1).trans hθ)
        ((norm_circlePinchMap (phiPinchScale ρ v.1) φ.1).trans hφ) hnv).2.2
      exact h1.symm.trans h2
    rw [← hEq_st]
    have hv'1_le : |v'.1 1| ≤ 2 * ρ := by
      rw [hv_eq]
      have h1 := normalStripBlendMap_y_in_band hα16 hρ0 hρ32 (u := 0) hv
      rwa [normalStripBlendMap_eq_strip (by simp), Real.sin_zero, sub_zero] at h1
    exact hδtor j (θ', φ') hq' v' (by linarith [hδtor_pos j])

/-- For ANY open `U ⊇ p1bStep3_p181_grope2_horizSlice G`, there exists `ρ_keep ∈ (0, 1/32]` such
that `(G.subGrope 0 ρ_keep).1.bodyCarrier ⊆ U`! -/
theorem p1bStep3_p181_grope2_subGrope_zero_subset_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2)
    {U : Set M} (hUo : IsOpen U) (hU_sub : p1bStep3_p181_grope2_horizSlice G ⊆ U) :
    ∃ ρ_keep : ℝ, 0 < ρ_keep ∧ ρ_keep ≤ 1 / 32 ∧
      ∀ {ρ : ℝ} (hρ0 : 0 < ρ) (_hρ : ρ ≤ ρ_keep) (hρ32 : ρ ≤ 1 / 32)
        (hα0 : |(0 : ℝ)| ≤ gropeShiftBound 2),
        SmoothModelGrope4D.bodyCarrier (G.subGrope hα0 hρ0 hρ32).1 ⊆ U := by
  classical
  obtain ⟨ρ1, hρ1_pos, hρ1_32, hS1⟩ :=
    p1bStep3_p181_stage_subStage_zero_subset_open G.stage hUo
      ((subset_union_left.trans subset_union_left).trans hU_sub)
  have hA_ex : ∀ j : Fin G.stage.toThickened.genus, ∃ ρa : ℝ, 0 < ρa ∧ ρa ≤ 1 / 32 ∧
      ∀ {ρ : ℝ} (hρ0 : 0 < ρ) (_hρ : ρ ≤ ρa) (hρ32 : ρ ≤ 1 / 32),
        ((G.childA j).stage.subStage (by norm_num : |(0 : ℝ)| ≤ 1 / 200) hρ0 hρ32).toThickened.thickening ⊆ U := fun j =>
    p1bStep3_p181_stage_subStage_zero_subset_open (G.childA j).stage hUo
      (((subset_iUnion (fun l => p1bStep3_p181_stageHorizSlice (G.childA l).stage) j).trans
        (subset_union_right.trans subset_union_left)).trans hU_sub)
  have hB_ex : ∀ j : Fin G.stage.toThickened.genus, ∃ ρb : ℝ, 0 < ρb ∧ ρb ≤ 1 / 32 ∧
      ∀ {ρ : ℝ} (hρ0 : 0 < ρ) (_hρ : ρ ≤ ρb) (hρ32 : ρ ≤ 1 / 32),
        ((G.childB j).stage.subStage (by norm_num : |(0 : ℝ)| ≤ 1 / 200) hρ0 hρ32).toThickened.thickening ⊆ U := fun j =>
    p1bStep3_p181_stage_subStage_zero_subset_open (G.childB j).stage hUo
      (((subset_iUnion (fun l => p1bStep3_p181_stageHorizSlice (G.childB l).stage) j).trans
        subset_union_right).trans hU_sub)
  choose ρA hρA_pos hρA_32 hSA using hA_ex
  choose ρB hρB_pos hρB_32 hSB using hB_ex
  let sR : Finset ℝ := insert ρ1 ((Finset.univ.image ρA) ∪ (Finset.univ.image ρB))
  let ρ_keep : ℝ := sR.min' (Finset.insert_nonempty _ _)
  have hρk_pos : 0 < ρ_keep := by
    dsimp only [ρ_keep]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [sR, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact hρ1_pos
    · exact hρA_pos j
    · exact hρB_pos j
  have hρk_32 : ρ_keep ≤ 1 / 32 := (Finset.min'_le sR _ (by simp [sR])).trans hρ1_32
  refine ⟨ρ_keep, hρk_pos, hρk_32, fun {ρ} hρ0 hρ hρ32 hα0 => ?_⟩
  have hρ_le1 : ρ ≤ ρ1 := hρ.trans (Finset.min'_le sR _ (by simp [sR]))
  have hρ_leA : ∀ j, ρ ≤ ρA j := fun j => hρ.trans (Finset.min'_le sR _ (by
    simp only [sR, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inl ⟨j, rfl⟩)))
  have hρ_leB : ∀ j, ρ ≤ ρB j := fun j => hρ.trans (Finset.min'_le sR _ (by
    simp only [sR, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr ⟨j, rfl⟩)))
  have hchild1_body : ∀ {b' : FramedDiskBoundary M K} (H : SmoothModelGrope4D b' 1),
      SmoothModelGrope4D.bodyCarrier H = H.stage.toThickened.thickening := fun H => by
    apply Subset.antisymm
    · refine union_subset (union_subset Subset.rfl (iUnion_subset fun k => ?_)) (iUnion_subset fun k => ?_)
      · exact H.stage.toThickened.basisA_subset k
      · exact H.stage.toThickened.basisB_subset k
    · exact subset_union_left.trans subset_union_left
  have hsub_th_congr : ∀ {b' : FramedDiskBoundary M K} (S' : SmoothModelSurfaceStage4D b')
      {α₁ α₂ : ℝ} (h₁ : |α₁| ≤ 1 / 200) (h₂ : |α₂| ≤ 1 / 200), α₁ = α₂ →
      (S'.subStage h₁ hρ0 hρ32).toThickened.thickening = (S'.subStage h₂ hρ0 hρ32).toThickened.thickening := by
    rintro b' S' α₁ _ h₁ h₂ rfl; rfl
  intro y hy
  rcases hy with (hy1 | hyA) | hyB
  · exact hS1 hρ0 hρ_le1 hρ32 hy1
  · rcases mem_iUnion.mp hyA with ⟨j, hyAj⟩
    have hyAj_b : y ∈ SmoothModelGrope4D.bodyCarrier ((G.subGrope hα0 hρ0 hρ32).1.childA j) := hyAj
    rw [hchild1_body] at hyAj_b
    have hαA200 : |Real.arcsin (8 * (0 : ℝ))| ≤ 1 / 200 := by simp
    have hyAj_s : y ∈ ((G.childA j).stage.subStage hαA200 hρ0 hρ32).toThickened.thickening := hyAj_b
    have hyAj' : y ∈ ((G.childA j).stage.subStage (by norm_num : |(0 : ℝ)| ≤ 1 / 200) hρ0 hρ32).toThickened.thickening :=
      (hsub_th_congr (G.childA j).stage hαA200 (by norm_num : |(0 : ℝ)| ≤ 1 / 200) (by simp)) ▸ hyAj_s
    exact hSA j hρ0 (hρ_leA j) hρ32 hyAj'
  · rcases mem_iUnion.mp hyB with ⟨j, hyBj⟩
    have hyBj_b : y ∈ SmoothModelGrope4D.bodyCarrier ((G.subGrope hα0 hρ0 hρ32).1.childB j) := hyBj
    rw [hchild1_body] at hyBj_b
    have hαB200 : |-Real.arcsin (8 * (0 : ℝ))| ≤ 1 / 200 := by simp
    have hyBj_s : y ∈ ((G.childB j).stage.subStage hαB200 hρ0 hρ32).toThickened.thickening := hyBj_b
    have hyBj' : y ∈ ((G.childB j).stage.subStage (by norm_num : |(0 : ℝ)| ≤ 1 / 200) hρ0 hρ32).toThickened.thickening :=
      (hsub_th_congr (G.childB j).stage hαB200 (by norm_num : |(0 : ℝ)| ≤ 1 / 200) (by simp)) ▸ hyBj_s
    exact hSB j hρ0 (hρ_leB j) hρ32 hyBj'

set_option maxHeartbeats 800000 in
/-- For ANY nonzero shift `0 < |α| ≤ 1/200`, `0 < ρ ≤ |Real.sin α| / 4`,
`(S.subStage α ρ).toThickened.thickening` is 100% disjoint from `p1bStep3_p181_stageHorizSlice S`. -/
theorem p1bStep3_p181_stage_subStage_disjoint_horizSlice
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {α ρ : ℝ} (hα0 : 0 < |α|) (hα : |α| ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ |Real.sin α| / 4) :
    have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 (hα.trans (by norm_num)) hρ
    Disjoint (S.subStage hα hρ0 hρ32).toThickened.thickening (p1bStep3_p181_stageHorizSlice S) := by
  have hα16 : |α| ≤ 1 / 16 := hα.trans (by norm_num)
  have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hα16 hρ
  have hbase_mem : ∀ {p : StandardHandle},
      p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos →
      baseStripMap4D α ρ (handleToEuc4 p) ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos := by
    intro p hp
    let v' : ClosedD2 := ⟨normalStripBlendMap α ρ p.1.1 p.2.1,
      mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα16 hρ0 hρ32 (mem_closedBall_zero_iff.mp p.2.2))⟩
    exact ⟨(p.1, v'), hp, by simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']⟩
  have hseam_v : ∀ (j : Fin S.toThickened.genus) (p : StandardHandle)
      (hp : p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos)
      (z : Euc4) (hz : z ∈ modelPuncturedTorus4D),
      S.baseMap (handleToEuc4 p) = S.torusMap j z →
      (p.2 : Euc2) = torusThickInvV z := by
    intro j p hp z hz hEq
    have hmem : S.baseMap (handleToEuc4 p) ∈
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
          (S.torusMap j '' modelPuncturedTorus4D) :=
      ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, hEq.symm ▸ ⟨z, hz, rfl⟩⟩
    rw [S.base_inter_torus j] at hmem
    rcases hmem with ⟨_, ⟨q, hq_seam, rfl⟩, hbase_eq⟩
    have hq_punc := punctureSeam_subset_puncturedDiscBase S.genus_pos j hq_seam
    have hpq : q = p := isEmbedding_handleToEuc4.injective
      (S.injOn_base ⟨q, hq_punc, rfl⟩ ⟨p, hp, rfl⟩ hbase_eq)
    subst hpq
    let uDir : BoundaryS1 := ⟨(punctureRadius S.toThickened.genus)⁻¹ •
        ((q.1 : Euc2) - punctureCenter S.toThickened.genus j), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (punctureRadius_pos S.genus_pos), hq_seam, inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne']⟩
    let qAtt : attachingRegion := ⟨(boundaryS1ToD2 uDir, q.2), uDir.2⟩
    have hq_eq : punctureSeamMap S.toThickened.genus S.genus_pos j qAtt = q := by
      apply Prod.ext
      · apply Subtype.ext
        change punctureCenter S.toThickened.genus j + punctureRadius S.toThickened.genus •
          ((punctureRadius S.toThickened.genus)⁻¹ • ((q.1 : Euc2) - punctureCenter S.toThickened.genus j)) = q.1.1
        rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne', one_smul, add_sub_cancel]
      · rfl
    have htorEq : S.torusMap j z = S.torusMap j (torusThickMap
        (S.seamParam j uDir).1.1.1 (S.seamParam j uDir).1.2.1 q.2.1) := by
      rw [← hEq]; nth_rw 1 [← hq_eq]; rw [S.seam_glue j qAtt]; rfl
    have hzEq := S.injOn_torus j hz
      ⟨((S.seamParam j uDir).1, q.2), ⟨le_of_eq (S.seamParam j uDir).2.symm, trivial⟩, rfl⟩ htorEq
    rw [hzEq]
    exact (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp (S.seamParam j uDir).1.1.2)
      (mem_sphere_zero_iff_norm.mp (S.seamParam j uDir).1.2.2) (mem_closedBall_zero_iff.mp q.2.2)).2.2.symm
  rw [Set.disjoint_left]
  intro y hyS hyH
  rw [(S.subStage hα hρ0 hρ32).thickening_eq] at hyS
  rcases hyS with ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩ | hyST
  · set v₁' : ClosedD2 := ⟨normalStripBlendMap α ρ p₁.1.1 p₁.2.1,
      mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα16 hρ0 hρ32 (mem_closedBall_zero_iff.mp p₁.2.2))⟩
    have hv₁'_ne : v₁'.1 1 ≠ 0 :=
      fplus_normalStripBlend_y_ne_zero hα0 hα16 hρ0 hρ (mem_closedBall_zero_iff.mp p₁.2.2)
    have hbase_eq : (S.subStage hα hρ0 hρ32).baseMap (handleToEuc4 p₁) = S.baseMap (handleToEuc4 (p₁.1, v₁')) := by
      change S.baseMap (baseStripMap4D α ρ (handleToEuc4 p₁)) = _
      congr 1; simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v₁']
    rw [hbase_eq] at hyH
    rcases hyH with ⟨_, ⟨p₂, ⟨hp₂, hp₂_y, _⟩, rfl⟩, hEq⟩ | hyHT
    · have hpEq := isEmbedding_handleToEuc4.injective (S.injOn_base ⟨p₂, hp₂, rfl⟩ ⟨(p₁.1, v₁'), hp₁, rfl⟩ hEq)
      have hvEq : p₂.2.1 = v₁'.1 := congrArg (fun q : StandardHandle => q.2.1) hpEq
      exact hv₁'_ne (hvEq ▸ hp₂_y)
    · rcases mem_iUnion.mp hyHT with ⟨j, z₂, ⟨q₂, hq₂, v₂, hv₂_y, rfl⟩, hEq⟩
      have hvEq := hseam_v j (p₁.1, v₁') hp₁ (torusThickMap q₂.1.1 q₂.2.1 v₂.1)
        ⟨(q₂, v₂), ⟨hq₂, trivial⟩, rfl⟩ hEq.symm
      rw [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q₂.1.2)
        (mem_sphere_zero_iff_norm.mp q₂.2.2) (mem_closedBall_zero_iff.mp v₂.2)).2.2] at hvEq
      exact hv₁'_ne (hvEq.symm ▸ hv₂_y)
  · rcases mem_iUnion.mp hyST with ⟨j₁, z₁, hz₁, rfl⟩
    rcases hz₁ with ⟨⟨⟨θ₁, φ₁⟩, v₁⟩, ⟨hq₁, -⟩, rfl⟩
    have hθ₁ : ‖θ₁.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ₁.2
    have hφ₁ : ‖φ₁.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ₁.2
    have hv₁ : ‖v₁.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v₁.2
    have hts_mem : torusStripMap α ρ (torusThickMap θ₁.1 φ₁.1 v₁.1) ∈ modelPuncturedTorus4D :=
      torusStripMap_maps_modelPuncturedTorus4D hα16 hρ0 hρ32 ⟨_, ⟨((θ₁, φ₁), v₁), ⟨hq₁, trivial⟩, rfl⟩, rfl⟩
    have hv_inv1 : torusThickInvV (torusStripMap α ρ (torusThickMap θ₁.1 φ₁.1 v₁.1)) = normalStripMap α ρ v₁.1 := by
      rw [torusStripMap_on_thick hθ₁ hφ₁ hv₁]
      exact (torusThickInv_leftInverse ((norm_circlePinchMap (thetaPinchScale ρ v₁.1) θ₁.1).trans hθ₁)
        ((norm_circlePinchMap (phiPinchScale ρ v₁.1) φ₁.1).trans hφ₁)
        (normalStripMap_maps_closedD2 hα16 hρ0 hρ32 hv₁)).2.2
    have hv₁_ne : (normalStripMap α ρ v₁.1) 1 ≠ 0 := fplus_normalStrip_y_ne_zero hα0 hα16 hρ0 hρ hv₁
    rcases hyH with ⟨_, ⟨p₂, ⟨hp₂, hp₂_y, _⟩, rfl⟩, hEq⟩ | hyHT
    · have hvEq := hseam_v j₁ p₂ hp₂ (torusStripMap α ρ (torusThickMap θ₁.1 φ₁.1 v₁.1)) hts_mem hEq
      rw [hv_inv1] at hvEq
      exact hv₁_ne (hvEq ▸ hp₂_y)
    · rcases mem_iUnion.mp hyHT with ⟨j₂, z₂, ⟨q₂, hq₂, v₂, hv₂_y, rfl⟩, hEq⟩
      by_cases hj : j₁ = j₂
      · subst hj
        have hzEq := S.injOn_torus j₁ ⟨(q₂, v₂), ⟨hq₂, trivial⟩, rfl⟩ hts_mem hEq
        have hvEq := congrArg torusThickInvV hzEq
        rw [hv_inv1, (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q₂.1.2)
          (mem_sphere_zero_iff_norm.mp q₂.2.2) (mem_closedBall_zero_iff.mp v₂.2)).2.2] at hvEq
        exact hv₁_ne (hvEq ▸ hv₂_y)
      · exact Set.disjoint_left.mp (S.torus_pw_disjoint hj)
          ⟨_, hts_mem, rfl⟩ ⟨_, ⟨(q₂, v₂), ⟨hq₂, trivial⟩, rfl⟩, hEq⟩

/-- For ANY height-2 `SmoothModelGrope4D b 2` and ANY nonzero shift `0 < |α| ≤ gropeShiftBound 2`,
`0 < ρ ≤ |Real.sin α| / 4`, `(G.subGrope α ρ).1.bodyCarrier` is 100% disjoint from
`p1bStep3_p181_grope2_horizSlice G`! -/
theorem p1bStep3_p181_grope2_subGrope_disjoint_horizSlice
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2)
    {α ρ : ℝ} (hα0 : 0 < |α|) (hα : |α| ≤ gropeShiftBound 2)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ |Real.sin α| / 4) :
    have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 ((hα.trans (gropeShiftBound_le_200 2)).trans (by norm_num)) hρ
    Disjoint (SmoothModelGrope4D.bodyCarrier (G.subGrope hα hρ0 hρ32).1)
      (p1bStep3_p181_grope2_horizSlice G) := by
  have hα200 : |α| ≤ 1 / 200 := hα.trans (gropeShiftBound_le_200 2)
  have hα16 : |α| ≤ 1 / 16 := hα200.trans (by norm_num)
  have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hα16 hρ
  obtain ⟨hαA0, hαA, hρA⟩ := fplus_arcsin_eight_shift hα0 hα hρ
  have hαB0 : 0 < |-Real.arcsin (8 * α)| := by rwa [abs_neg]
  have hαB : |-Real.arcsin (8 * α)| ≤ gropeShiftBound 1 := by rwa [abs_neg]
  have hρB : ρ ≤ |Real.sin (-Real.arcsin (8 * α))| / 4 := by rwa [Real.sin_neg, abs_neg]
  have hαA200 : |Real.arcsin (8 * α)| ≤ 1 / 200 := hαA.trans (gropeShiftBound_le_200 1)
  have hαB200 : |-Real.arcsin (8 * α)| ≤ 1 / 200 := hαB.trans (gropeShiftBound_le_200 1)
  have hchild1_body : ∀ {b' : FramedDiskBoundary M K} (H : SmoothModelGrope4D b' 1),
      SmoothModelGrope4D.bodyCarrier H = H.stage.toThickened.thickening := fun H =>
    Subset.antisymm
      (union_subset (union_subset Subset.rfl (iUnion_subset fun k => H.stage.toThickened.basisA_subset k))
        (iUnion_subset fun k => H.stage.toThickened.basisB_subset k))
      (subset_union_left.trans subset_union_left)
  have hS1_disj := p1bStep3_p181_stage_subStage_disjoint_horizSlice G.stage hα0 hα200 hρ0 hρ
  have hA_disj : ∀ j, Disjoint (((G.childA j).stage.subStage hαA200 hρ0 hρ32).toThickened.thickening)
      (p1bStep3_p181_stageHorizSlice (G.childA j).stage) := fun j =>
    p1bStep3_p181_stage_subStage_disjoint_horizSlice (G.childA j).stage hαA0 hαA200 hρ0 hρA
  have hB_disj : ∀ j, Disjoint (((G.childB j).stage.subStage hαB200 hρ0 hρ32).toThickened.thickening)
      (p1bStep3_p181_stageHorizSlice (G.childB j).stage) := fun j =>
    p1bStep3_p181_stage_subStage_disjoint_horizSlice (G.childB j).stage hαB0 hαB200 hρ0 hρB
  have hStage_bdy_horiz : ∀ {b' : FramedDiskBoundary M K} (S' : SmoothModelSurfaceStage4D b')
      (y : M), y ∈ p1bStep3_p181_stageHorizSlice S' → y ∈ Set.range b'.map →
      ∃ p : attachingRegion, (p.1.2 : Euc2) 1 = 0 ∧ b'.map p = y := by
    intro b' S' y hyH hyb
    rcases hyb with ⟨q, rfl⟩
    rcases hyH with ⟨_, ⟨p, ⟨hp, hp_y, _⟩, rfl⟩, hEq⟩ | hyHT
    · have hq_pb : q.1 ∈ puncturedDiscBase S'.toThickened.genus S'.genus_pos :=
        p1bStep3_p181_norm_ge_half_in_puncturedDiscBase S'.genus_pos
          (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
      have hEq' : S'.baseMap (handleToEuc4 p) = S'.baseMap (handleToEuc4 q.1) := hEq.trans (S'.agrees_b q).symm
      have hpq := isEmbedding_handleToEuc4.injective (S'.injOn_base ⟨p, hp, rfl⟩ ⟨q.1, hq_pb, rfl⟩ hEq')
      exact ⟨q, by rw [← hpq]; exact hp_y, rfl⟩
    · rcases mem_iUnion.mp hyHT with ⟨j, z, ⟨qt, hqt, vt, -, rfl⟩, hEq⟩
      exact False.elim (Set.disjoint_left.mp (S'.torus_disjoint_bdry j)
        ⟨_, ⟨(qt, vt), ⟨hqt, trivial⟩, rfl⟩, hEq⟩ (mem_range_self q))
  have hbasisA_mem_tor : ∀ p : attachingRegion,
      torusBasisAMap p ∈ modelPuncturedTorus4D ∧
      (1 / 16 : ℝ) < ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := fun p => by
    have hw0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hφ0 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) 0 ≤ -(1 / 2) := by
      rw [rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_zero]
      have hcos : 1 - ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) ^ 2 / 2 ≤
          Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := Real.one_sub_sq_div_two_le_cos
      nlinarith [sq_abs ((p.1.2 : Euc 2) 0), (abs_le.mp hw0).1, (abs_le.mp hw0).2]
    have hφ_dist : (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, torusBaseE0, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs]
      nlinarith
    have hgt : (1 / 16 : ℝ) < ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
      nlinarith [sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]
    let θ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
    let φ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    exact ⟨⟨((θ, φ), v), ⟨hgt.le, trivial⟩, rfl⟩, hgt⟩
  have hbasisB_mem_tor : ∀ p : attachingRegion,
      torusBasisBMap p ∈ modelPuncturedTorus4D ∧
      (1 / 16 : ℝ) < ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
        ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2 := fun p => by
    have hw0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hθ0 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) 0 ≤ -(1 / 2) := by
      rw [rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_zero]
      have hcos : 1 - ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) ^ 2 / 2 ≤
          Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := Real.one_sub_sq_div_two_le_cos
      nlinarith [sq_abs ((p.1.2 : Euc 2) 0), (abs_le.mp hw0).1, (abs_le.mp hw0).2]
    have hθ_dist : (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, torusBaseE0, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs]
      nlinarith
    have hgt : (1 / 16 : ℝ) < ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
        ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2 := by
      nlinarith [sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]
    let θ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let φ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    exact ⟨⟨((θ, φ), v), ⟨hgt.le, trivial⟩, rfl⟩, hgt⟩
  have hInv_basisA : ∀ q : attachingRegion,
      torusThickInvTheta (torusBasisAMap q) = q.1.1.1 ∧
      torusThickInvPhi (torusBasisAMap q) = rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0 ∧
      torusThickInvV (torusBasisAMap q) = rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusBaseE0 := fun q =>
    torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q.2)
      (by rw [norm_rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0, norm_torusAntiE0])
      (le_of_eq (by rw [norm_rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusBaseE0, norm_torusBaseE0]))
  have hInv_basisB : ∀ q : attachingRegion,
      torusThickInvTheta (torusBasisBMap q) = rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0 ∧
      torusThickInvPhi (torusBasisBMap q) = q.1.1.1 ∧
      torusThickInvV (torusBasisBMap q) = rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0 := fun q =>
    torusThickInv_leftInverse
      (by rw [norm_rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0, norm_torusAntiE0])
      (mem_sphere_zero_iff_norm.mp q.2)
      (le_of_eq (by rw [norm_rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0, norm_torusAntiE0]))
  have hBasisA_disj_base : ∀ j : Fin G.stage.toThickened.genus,
      Disjoint (Set.range (G.stage.toThickened.basisA j).map)
        (G.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos)) := fun j => by
    rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hbase
    have hmem : (G.stage.toThickened.basisA j).map q ∈
        (G.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos)) ∩
          (G.stage.torusMap j '' modelPuncturedTorus4D) :=
      ⟨hbase, (G.stage.basisA_subset_bdry j ⟨q, rfl⟩).1⟩
    rw [G.stage.base_inter_torus j] at hmem
    rcases hmem with ⟨_, ⟨qs, hqs_seam, rfl⟩, hEq_s⟩
    let uDir : BoundaryS1 := ⟨(punctureRadius G.stage.toThickened.genus)⁻¹ •
        ((qs.1 : Euc2) - punctureCenter G.stage.toThickened.genus j), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (punctureRadius_pos G.stage.genus_pos), hqs_seam,
        inv_mul_cancel₀ (punctureRadius_pos G.stage.genus_pos).ne']⟩
    let qAtt : attachingRegion := ⟨(boundaryS1ToD2 uDir, qs.2), uDir.2⟩
    have hq_eq : punctureSeamMap G.stage.toThickened.genus G.stage.genus_pos j qAtt = qs := by
      apply Prod.ext
      · apply Subtype.ext
        change punctureCenter G.stage.toThickened.genus j + punctureRadius G.stage.toThickened.genus •
          ((punctureRadius G.stage.toThickened.genus)⁻¹ • ((qs.1 : Euc2) - punctureCenter G.stage.toThickened.genus j)) = qs.1.1
        rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos G.stage.genus_pos).ne', one_smul, add_sub_cancel]
      · rfl
    have htorEq : G.stage.torusMap j (torusThickMap
        (G.stage.seamParam j uDir).1.1.1 (G.stage.seamParam j uDir).1.2.1 qs.2.1) =
        G.stage.torusMap j (torusBasisAMap q) := by
      rw [← G.stage.basisA_eq j q, ← hEq_s, ← hq_eq, G.stage.seam_glue j qAtt]; rfl
    have hzEq := G.stage.injOn_torus j
      ⟨((G.stage.seamParam j uDir).1, qs.2), ⟨le_of_eq (G.stage.seamParam j uDir).2.symm, trivial⟩, rfl⟩
      (hbasisA_mem_tor q).1 htorEq
    have h1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp (G.stage.seamParam j uDir).1.1.2)
      (mem_sphere_zero_iff_norm.mp (G.stage.seamParam j uDir).1.2.2) (mem_closedBall_zero_iff.mp qs.2.2)
    have h2 := hInv_basisA q
    have hθEq : (G.stage.seamParam j uDir).1.1.1 = q.1.1.1 := by
      have := congrArg torusThickInvTheta hzEq; rw [h1.1] at this; exact this.trans h2.1
    have hφEq : (G.stage.seamParam j uDir).1.2.1 = rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0 := by
      have := congrArg torusThickInvPhi hzEq; rw [h1.2.1] at this; exact this.trans h2.2.1
    have hbdry : ‖(G.stage.seamParam j uDir).1.1.1 - torusBaseE0‖ ^ 2 +
        ‖(G.stage.seamParam j uDir).1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := (G.stage.seamParam j uDir).2
    rw [hθEq, hφEq] at hbdry
    linarith [(hbasisA_mem_tor q).2]
  have hBasisB_disj_base : ∀ j : Fin G.stage.toThickened.genus,
      Disjoint (Set.range (G.stage.toThickened.basisB j).map)
        (G.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos)) := fun j => by
    rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hbase
    have hmem : (G.stage.toThickened.basisB j).map q ∈
        (G.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos)) ∩
          (G.stage.torusMap j '' modelPuncturedTorus4D) :=
      ⟨hbase, (G.stage.basisB_subset_bdry j ⟨q, rfl⟩).1⟩
    rw [G.stage.base_inter_torus j] at hmem
    rcases hmem with ⟨_, ⟨qs, hqs_seam, rfl⟩, hEq_s⟩
    let uDir : BoundaryS1 := ⟨(punctureRadius G.stage.toThickened.genus)⁻¹ •
        ((qs.1 : Euc2) - punctureCenter G.stage.toThickened.genus j), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (punctureRadius_pos G.stage.genus_pos), hqs_seam,
        inv_mul_cancel₀ (punctureRadius_pos G.stage.genus_pos).ne']⟩
    let qAtt : attachingRegion := ⟨(boundaryS1ToD2 uDir, qs.2), uDir.2⟩
    have hq_eq : punctureSeamMap G.stage.toThickened.genus G.stage.genus_pos j qAtt = qs := by
      apply Prod.ext
      · apply Subtype.ext
        change punctureCenter G.stage.toThickened.genus j + punctureRadius G.stage.toThickened.genus •
          ((punctureRadius G.stage.toThickened.genus)⁻¹ • ((qs.1 : Euc2) - punctureCenter G.stage.toThickened.genus j)) = qs.1.1
        rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos G.stage.genus_pos).ne', one_smul, add_sub_cancel]
      · rfl
    have htorEq : G.stage.torusMap j (torusThickMap
        (G.stage.seamParam j uDir).1.1.1 (G.stage.seamParam j uDir).1.2.1 qs.2.1) =
        G.stage.torusMap j (torusBasisBMap q) := by
      rw [← G.stage.basisB_eq j q, ← hEq_s, ← hq_eq, G.stage.seam_glue j qAtt]; rfl
    have hzEq := G.stage.injOn_torus j
      ⟨((G.stage.seamParam j uDir).1, qs.2), ⟨le_of_eq (G.stage.seamParam j uDir).2.symm, trivial⟩, rfl⟩
      (hbasisB_mem_tor q).1 htorEq
    have h1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp (G.stage.seamParam j uDir).1.1.2)
      (mem_sphere_zero_iff_norm.mp (G.stage.seamParam j uDir).1.2.2) (mem_closedBall_zero_iff.mp qs.2.2)
    have h2 := hInv_basisB q
    have hθEq : (G.stage.seamParam j uDir).1.1.1 = rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0 := by
      have := congrArg torusThickInvTheta hzEq; rw [h1.1] at this; exact this.trans h2.1
    have hφEq : (G.stage.seamParam j uDir).1.2.1 = q.1.1.1 := by
      have := congrArg torusThickInvPhi hzEq; rw [h1.2.1] at this; exact this.trans h2.2.1
    have hbdry : ‖(G.stage.seamParam j uDir).1.1.1 - torusBaseE0‖ ^ 2 +
        ‖(G.stage.seamParam j uDir).1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := (G.stage.seamParam j uDir).2
    rw [hθEq, hφEq] at hbdry
    linarith [(hbasisB_mem_tor q).2]
  have hSubDisc_disj_y0 : ∀ {b' : FramedDiskBoundary M K} {β : ℝ} (hβ0 : 0 < |β|) (hβ16 : |β| ≤ 1 / 16)
      (hρβ : ρ ≤ |Real.sin β| / 4),
      ∀ y, y ∈ Set.range (b'.subDisc hβ16 hρ0 hρ32).map →
      ∀ p : attachingRegion, (p.1.2 : Euc2) 1 = 0 → b'.map p ≠ y := by
    rintro b' β hβ0 hβ16 hρβ _ ⟨q, rfl⟩ p hp_y hEq
    have hqEq := b'.isEmbedding.injective hEq
    have hy : (p.1.2 : Euc2) 1 = Real.sin β + ρ * (q.1.2 : Euc2) 1 := by
      have := congrArg (fun a : attachingRegion => (a.1.2 : Euc2) 1) hqEq
      simpa [subDiscAttachingCoord, Matrix.cons_val_one] using this
    rw [hp_y] at hy
    exact fplus_affine_y_ne_zero hβ0 hβ16 hρ0 hρβ (mem_closedBall_zero_iff.mp q.1.2.2) hy.symm
  rw [Set.disjoint_left]
  intro y hyG hyH
  rcases hyG with (hy1 | hyA) | hyB
  · have hy1' : y ∈ (G.stage.subStage hα200 hρ0 hρ32).toThickened.thickening := hy1
    rcases hyH with (hyH1 | hyHA) | hyHB
    · exact Set.disjoint_left.mp hS1_disj hy1' hyH1
    · rcases mem_iUnion.mp hyHA with ⟨j, hj⟩
      have hj_th : y ∈ SmoothModelGrope4D.bodyCarrier (G.childA j) :=
        Or.inl (Or.inl (p1bStep3_p181_stageHorizSlice_subset_thickening (G.childA j).stage hj))
      have hy_bA : y ∈ Set.range (G.stage.toThickened.basisA j).map :=
        G.childA_inter_stage j ▸ ⟨hj_th, G.stage.subStage_thickening_subset hα200 hρ0 hρ32 hy1'⟩
      obtain ⟨p, hp_y, hp_eq⟩ := hStage_bdy_horiz (G.childA j).stage y hj hy_bA
      rcases hy_bA with ⟨q, hq⟩
      have htor : y ∈ (G.stage.subStage hα200 hρ0 hρ32).torusMap j '' modelPuncturedTorus4D := by
        rw [(G.stage.subStage hα200 hρ0 hρ32).thickening_eq] at hy1'
        rcases hy1' with hb' | ht'
        · exfalso
          have hb_sub : (G.stage.subStage hα200 hρ0 hρ32).baseMap ''
              (handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos) ⊆
              G.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos) := by
            rintro _ ⟨_, ⟨p', hp', rfl⟩, rfl⟩
            exact ⟨_, ⟨(p'.1, ⟨normalStripBlendMap α ρ p'.1.1 p'.2.1,
              mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα16 hρ0 hρ32
                (mem_closedBall_zero_iff.mp p'.2.2))⟩), hp',
              by simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]⟩, rfl⟩
          exact Set.disjoint_left.mp (hBasisA_disj_base j) ⟨q, hq⟩ (hb_sub hb')
        · rcases mem_iUnion.mp ht' with ⟨j', z', hz', rfl⟩
          by_cases hjj : j' = j
          · subst hjj; exact ⟨z', hz', rfl⟩
          · exfalso
            have hts_sub := torusStripMap_maps_modelPuncturedTorus4D hα16 hρ0 hρ32 ⟨z', hz', rfl⟩
            exact Set.disjoint_left.mp (G.stage.torus_pw_disjoint hjj) ⟨_, hts_sub, rfl⟩
              (G.stage.basisA_subset_bdry j ⟨q, hq⟩).1
      rcases htor with ⟨z, hz, hzeq⟩
      rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hqz, -⟩, rfl⟩
      have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      have hφ : ‖φ.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
      have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      have hts_mem : torusStripMap α ρ (torusThickMap θ.1 φ.1 v.1) ∈ modelPuncturedTorus4D :=
        torusStripMap_maps_modelPuncturedTorus4D hα16 hρ0 hρ32 ⟨_, ⟨((θ, φ), v), ⟨hqz, trivial⟩, rfl⟩, rfl⟩
      have hba_eq : G.stage.torusMap j (torusStripMap α ρ (torusThickMap θ.1 φ.1 v.1)) =
          G.stage.torusMap j (torusBasisAMap q) := hzeq.trans (hq.symm.trans (G.stage.basisA_eq j q))
      have hzEq := G.stage.injOn_torus j hts_mem (hbasisA_mem_tor q).1 hba_eq
      have hv_eq := congrArg torusThickInvV hzEq
      rw [torusStripMap_on_thick hθ hφ hv] at hv_eq
      have hinvL := (torusThickInv_leftInverse ((norm_circlePinchMap (thetaPinchScale ρ v.1) θ.1).trans hθ)
        ((norm_circlePinchMap (phiPinchScale ρ v.1) φ.1).trans hφ)
        (normalStripMap_maps_closedD2 hα16 hρ0 hρ32 hv)).2.2
      have hinvR := (hInv_basisA q).2.2
      rw [hinvL, hinvR] at hv_eq
      have hy1_eq := congrArg (fun w : Euc2 => w 1) hv_eq
      rw [rotAngle2D_torusBaseE0] at hy1_eq
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hy1_eq
      have hpq : p = q := (G.stage.toThickened.basisA j).isEmbedding.injective (hp_eq.trans hq.symm)
      rw [← hpq, hp_y, mul_zero, Real.sin_zero] at hy1_eq
      exact fplus_normalStrip_y_ne_zero hα0 hα16 hρ0 hρ hv hy1_eq
    · rcases mem_iUnion.mp hyHB with ⟨j, hj⟩
      have hj_th : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB j) :=
        Or.inl (Or.inl (p1bStep3_p181_stageHorizSlice_subset_thickening (G.childB j).stage hj))
      have hy_bB : y ∈ Set.range (G.stage.toThickened.basisB j).map :=
        G.childB_inter_stage j ▸ ⟨hj_th, G.stage.subStage_thickening_subset hα200 hρ0 hρ32 hy1'⟩
      obtain ⟨p, hp_y, hp_eq⟩ := hStage_bdy_horiz (G.childB j).stage y hj hy_bB
      rcases hy_bB with ⟨q, hq⟩
      have htor : y ∈ (G.stage.subStage hα200 hρ0 hρ32).torusMap j '' modelPuncturedTorus4D := by
        rw [(G.stage.subStage hα200 hρ0 hρ32).thickening_eq] at hy1'
        rcases hy1' with hb' | ht'
        · exfalso
          have hb_sub : (G.stage.subStage hα200 hρ0 hρ32).baseMap ''
              (handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos) ⊆
              G.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos) := by
            rintro _ ⟨_, ⟨p', hp', rfl⟩, rfl⟩
            exact ⟨_, ⟨(p'.1, ⟨normalStripBlendMap α ρ p'.1.1 p'.2.1,
              mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα16 hρ0 hρ32
                (mem_closedBall_zero_iff.mp p'.2.2))⟩), hp',
              by simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]⟩, rfl⟩
          exact Set.disjoint_left.mp (hBasisB_disj_base j) ⟨q, hq⟩ (hb_sub hb')
        · rcases mem_iUnion.mp ht' with ⟨j', z', hz', rfl⟩
          by_cases hjj : j' = j
          · subst hjj; exact ⟨z', hz', rfl⟩
          · exfalso
            have hts_sub := torusStripMap_maps_modelPuncturedTorus4D hα16 hρ0 hρ32 ⟨z', hz', rfl⟩
            exact Set.disjoint_left.mp (G.stage.torus_pw_disjoint hjj) ⟨_, hts_sub, rfl⟩
              (G.stage.basisB_subset_bdry j ⟨q, hq⟩).1
      rcases htor with ⟨z, hz, hzeq⟩
      rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hqz, -⟩, rfl⟩
      have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      have hφ : ‖φ.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
      have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      have hts_mem : torusStripMap α ρ (torusThickMap θ.1 φ.1 v.1) ∈ modelPuncturedTorus4D :=
        torusStripMap_maps_modelPuncturedTorus4D hα16 hρ0 hρ32 ⟨_, ⟨((θ, φ), v), ⟨hqz, trivial⟩, rfl⟩, rfl⟩
      have hbb_eq : G.stage.torusMap j (torusStripMap α ρ (torusThickMap θ.1 φ.1 v.1)) =
          G.stage.torusMap j (torusBasisBMap q) := hzeq.trans (hq.symm.trans (G.stage.basisB_eq j q))
      have hzEq := G.stage.injOn_torus j hts_mem (hbasisB_mem_tor q).1 hbb_eq
      have hv_eq := congrArg torusThickInvV hzEq
      rw [torusStripMap_on_thick hθ hφ hv] at hv_eq
      have hinvL := (torusThickInv_leftInverse ((norm_circlePinchMap (thetaPinchScale ρ v.1) θ.1).trans hθ)
        ((norm_circlePinchMap (phiPinchScale ρ v.1) φ.1).trans hφ)
        (normalStripMap_maps_closedD2 hα16 hρ0 hρ32 hv)).2.2
      have hinvR := (hInv_basisB q).2.2
      rw [hinvL, hinvR] at hv_eq
      have hy1_eq := congrArg (fun w : Euc2 => w 1) hv_eq
      rw [rotAngle2D_torusAntiE0] at hy1_eq
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hy1_eq
      have hpq : p = q := (G.stage.toThickened.basisB j).isEmbedding.injective (hp_eq.trans hq.symm)
      rw [← hpq, hp_y, mul_zero, Real.sin_zero, neg_zero] at hy1_eq
      exact fplus_normalStrip_y_ne_zero hα0 hα16 hρ0 hρ hv hy1_eq
  · rcases mem_iUnion.mp hyA with ⟨j, hyAj⟩
    have hyAj_body : y ∈ SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G.childA j) hαA hρ0 hρ32).1 := hyAj
    have hyAj_th : y ∈ ((G.childA j).stage.subStage hαA200 hρ0 hρ32).toThickened.thickening := by
      rwa [hchild1_body] at hyAj_body
    have hyAj_sub : y ∈ SmoothModelGrope4D.bodyCarrier (G.childA j) :=
      (SmoothModelGrope4D.subGrope (G.childA j) hαA hρ0 hρ32).2.1 hyAj_body
    rcases hyH with (hyH1 | hyHA) | hyHB
    · have hy_bA : y ∈ Set.range (G.stage.toThickened.basisA j).map :=
        G.childA_inter_stage j ▸ ⟨hyAj_sub, p1bStep3_p181_stageHorizSlice_subset_thickening G.stage hyH1⟩
      have hy_subA : y ∈ Set.range ((G.stage.toThickened.basisA j).subDisc (hαA200.trans (by norm_num)) hρ0 hρ32).map := by
        have hEq := (SmoothModelGrope4D.subGrope (G.childA j) hαA hρ0 hρ32).2.2.2.2
        have h1 : y ∈ SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G.childA j) hαA hρ0 hρ32).1 ∩
            Set.range (G.stage.toThickened.basisA j).map := ⟨hyAj_body, hy_bA⟩
        rwa [hEq] at h1
      rcases hy_subA with ⟨q, hq⟩
      set qA := subDiscAttachingCoord (hαA200.trans (by norm_num)) hρ0 hρ32 q
      have hqA_y : (qA.1.2 : Euc2) 1 ≠ 0 := by
        simp only [qA, subDiscAttachingCoord, Matrix.cons_val_one]
        exact fplus_affine_y_ne_zero hαA0 (hαA200.trans (by norm_num)) hρ0 hρA (mem_closedBall_zero_iff.mp q.1.2.2)
      rcases hyH1 with ⟨_, ⟨p₂, ⟨hp₂, -, -⟩, rfl⟩, hEq⟩ | hyHT
      · exact Set.disjoint_left.mp (hBasisA_disj_base j) ⟨qA, hq⟩ ⟨_, ⟨p₂, hp₂, rfl⟩, hEq⟩
      · rcases mem_iUnion.mp hyHT with ⟨j', z₂, ⟨q₂, hq₂, v₂, hv₂_y, rfl⟩, hEq⟩
        by_cases hjj : j' = j
        · subst j'
          have hba := (G.stage.basisA_eq j qA).symm.trans (hq.trans hEq.symm)
          have hzEq := G.stage.injOn_torus j (hbasisA_mem_tor qA).1
            ⟨(q₂, v₂), ⟨hq₂, trivial⟩, rfl⟩ hba
          have hvEq := congrArg torusThickInvV hzEq
          rw [(hInv_basisA qA).2.2,
            (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q₂.1.2)
              (mem_sphere_zero_iff_norm.mp q₂.2.2) (mem_closedBall_zero_iff.mp v₂.2)).2.2] at hvEq
          have hy1_eq := congrArg (fun w : Euc2 => w 1) hvEq
          rw [rotAngle2D_torusBaseE0] at hy1_eq
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hv₂_y] at hy1_eq
          have hbd : |(1 / 8 : ℝ) * (qA.1.2 : Euc2) 1| ≤ 1 / 8 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
            have h1 : |(qA.1.2 : Euc2) 1| ≤ 1 :=
              (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le qA.1.2.1 1).trans (mem_closedBall_zero_iff.mp qA.1.2.2)
            linarith
          have hsin0 : (1 / 8 : ℝ) * (qA.1.2 : Euc2) 1 = 0 := by
            have hpi : (1 / 8 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
            have hIcc : (1 / 8 : ℝ) * (qA.1.2 : Euc2) 1 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
              have := abs_le.mp hbd; constructor <;> linarith
            exact Real.injOn_sin hIcc ⟨by linarith, by linarith⟩ (hy1_eq.trans Real.sin_zero.symm)
          exact hqA_y (mul_eq_zero.mp hsin0 |>.resolve_left (by norm_num))
        · exact Set.disjoint_left.mp (G.stage.torus_pw_disjoint hjj)
            ⟨_, ⟨(q₂, v₂), ⟨hq₂, trivial⟩, rfl⟩, hEq⟩ (G.stage.basisA_subset_bdry j ⟨qA, hq⟩).1
    · rcases mem_iUnion.mp hyHA with ⟨j', hj'⟩
      by_cases hjj : j = j'
      · subst hjj; exact Set.disjoint_left.mp (hA_disj j) hyAj_th hj'
      · exact Set.disjoint_left.mp (G.child_body_pw (fun h => hjj (Sum.inl.inj h)))
          hyAj_sub (Or.inl (Or.inl (p1bStep3_p181_stageHorizSlice_subset_thickening (G.childA j').stage hj')))
    · rcases mem_iUnion.mp hyHB with ⟨j', hj'⟩
      exact Set.disjoint_left.mp (G.child_body_pw (show Sum.inl j ≠ Sum.inr j' by simp))
        hyAj_sub (Or.inl (Or.inl (p1bStep3_p181_stageHorizSlice_subset_thickening (G.childB j').stage hj')))
  · rcases mem_iUnion.mp hyB with ⟨j, hyBj⟩
    have hyBj_body : y ∈ SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G.childB j) hαB hρ0 hρ32).1 := hyBj
    have hyBj_th : y ∈ ((G.childB j).stage.subStage hαB200 hρ0 hρ32).toThickened.thickening := by
      rwa [hchild1_body] at hyBj_body
    have hyBj_sub : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB j) :=
      (SmoothModelGrope4D.subGrope (G.childB j) hαB hρ0 hρ32).2.1 hyBj_body
    rcases hyH with (hyH1 | hyHA) | hyHB
    · have hy_bB : y ∈ Set.range (G.stage.toThickened.basisB j).map :=
        G.childB_inter_stage j ▸ ⟨hyBj_sub, p1bStep3_p181_stageHorizSlice_subset_thickening G.stage hyH1⟩
      have hy_subB : y ∈ Set.range ((G.stage.toThickened.basisB j).subDisc (hαB200.trans (by norm_num)) hρ0 hρ32).map := by
        have hEq := (SmoothModelGrope4D.subGrope (G.childB j) hαB hρ0 hρ32).2.2.2.2
        have h1 : y ∈ SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G.childB j) hαB hρ0 hρ32).1 ∩
            Set.range (G.stage.toThickened.basisB j).map := ⟨hyBj_body, hy_bB⟩
        rwa [hEq] at h1
      rcases hy_subB with ⟨q, hq⟩
      set qB := subDiscAttachingCoord (hαB200.trans (by norm_num)) hρ0 hρ32 q
      have hqB_y : (qB.1.2 : Euc2) 1 ≠ 0 := by
        simp only [qB, subDiscAttachingCoord, Matrix.cons_val_one]
        exact fplus_affine_y_ne_zero hαB0 (hαB200.trans (by norm_num)) hρ0 hρB (mem_closedBall_zero_iff.mp q.1.2.2)
      rcases hyH1 with ⟨_, ⟨p₂, ⟨hp₂, -, -⟩, rfl⟩, hEq⟩ | hyHT
      · exact Set.disjoint_left.mp (hBasisB_disj_base j) ⟨qB, hq⟩ ⟨_, ⟨p₂, hp₂, rfl⟩, hEq⟩
      · rcases mem_iUnion.mp hyHT with ⟨j', z₂, ⟨q₂, hq₂, v₂, hv₂_y, rfl⟩, hEq⟩
        by_cases hjj : j' = j
        · subst j'
          have hbb := (G.stage.basisB_eq j qB).symm.trans (hq.trans hEq.symm)
          have hzEq := G.stage.injOn_torus j (hbasisB_mem_tor qB).1
            ⟨(q₂, v₂), ⟨hq₂, trivial⟩, rfl⟩ hbb
          have hvEq := congrArg torusThickInvV hzEq
          rw [(hInv_basisB qB).2.2,
            (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q₂.1.2)
              (mem_sphere_zero_iff_norm.mp q₂.2.2) (mem_closedBall_zero_iff.mp v₂.2)).2.2] at hvEq
          have hy1_eq := congrArg (fun w : Euc2 => w 1) hvEq
          rw [rotAngle2D_torusAntiE0] at hy1_eq
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hv₂_y, neg_eq_zero] at hy1_eq
          have hbd : |(1 / 8 : ℝ) * (qB.1.2 : Euc2) 1| ≤ 1 / 8 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
            have h1 : |(qB.1.2 : Euc2) 1| ≤ 1 :=
              (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le qB.1.2.1 1).trans (mem_closedBall_zero_iff.mp qB.1.2.2)
            linarith
          have hsin0 : (1 / 8 : ℝ) * (qB.1.2 : Euc2) 1 = 0 := by
            have hpi : (1 / 8 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
            have hIcc : (1 / 8 : ℝ) * (qB.1.2 : Euc2) 1 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
              have := abs_le.mp hbd; constructor <;> linarith
            exact Real.injOn_sin hIcc ⟨by linarith, by linarith⟩ (hy1_eq.trans Real.sin_zero.symm)
          exact hqB_y (mul_eq_zero.mp hsin0 |>.resolve_left (by norm_num))
        · exact Set.disjoint_left.mp (G.stage.torus_pw_disjoint hjj)
            ⟨_, ⟨(q₂, v₂), ⟨hq₂, trivial⟩, rfl⟩, hEq⟩ (G.stage.basisB_subset_bdry j ⟨qB, hq⟩).1
    · rcases mem_iUnion.mp hyHA with ⟨j', hj'⟩
      exact Set.disjoint_left.mp (G.child_body_pw (show Sum.inr j ≠ Sum.inl j' by simp))
        hyBj_sub (Or.inl (Or.inl (p1bStep3_p181_stageHorizSlice_subset_thickening (G.childA j').stage hj')))
    · rcases mem_iUnion.mp hyHB with ⟨j', hj'⟩
      by_cases hjj : j = j'
      · subst hjj; exact Set.disjoint_left.mp (hB_disj j) hyBj_th hj'
      · exact Set.disjoint_left.mp (G.child_body_pw (fun h => hjj (Sum.inr.inj h)))
          hyBj_sub (Or.inl (Or.inl (p1bStep3_p181_stageHorizSlice_subset_thickening (G.childB j').stage hj')))

/-- On the boundary `Set.range b.map`, `p1bStep3_p181_grope2_horizSlice G` ONLY hits the zero-section
circle `{q : attachingRegion | (q.1.2 : Euc2) = 0}`! -/
lemma p1bStep3_p181_grope2_horizSlice_inter_bdy_zero
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2) {y : M}
    (hyH : y ∈ p1bStep3_p181_grope2_horizSlice G) (hyb : y ∈ Set.range b.map) :
    ∃ q : attachingRegion, (q.1.2 : Euc2) = 0 ∧ b.map q = y := by
  rcases hyb with ⟨q, rfl⟩
  rcases hyH with (hy1 | hyA) | hyB
  · rcases hy1 with ⟨_, ⟨p, ⟨hp, hp_y, hp_out⟩, rfl⟩, hEq⟩ | hyT
    · have hq_pb : q.1 ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos :=
        p1bStep3_p181_norm_ge_half_in_puncturedDiscBase G.stage.genus_pos
          (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
      have hpq := isEmbedding_handleToEuc4.injective
        (G.stage.injOn_base ⟨p, hp, rfl⟩ ⟨q.1, hq_pb, rfl⟩ (hEq.trans (G.stage.agrees_b q).symm))
      refine ⟨q, ?_, rfl⟩
      have h1 : 3 / 4 < ‖(p.1 : Euc2)‖ := by rw [hpq, mem_sphere_zero_iff_norm.mp q.2]; norm_num
      have hx0 : (q.1.2 : Euc2) 0 = 0 := by rw [← hpq]; exact hp_out h1
      have hy0 : (q.1.2 : Euc2) 1 = 0 := by rw [← hpq]; exact hp_y
      ext i; fin_cases i <;> assumption
    · rcases mem_iUnion.mp hyT with ⟨j, z, ⟨qt, hqt, vt, -, rfl⟩, hEq⟩
      exact False.elim (Set.disjoint_left.mp (G.stage.torus_disjoint_bdry j)
        ⟨_, ⟨(qt, vt), ⟨hqt, trivial⟩, rfl⟩, hEq⟩ (mem_range_self q))
  · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
    have hj_th : b.map q ∈ SmoothModelGrope4D.bodyCarrier (G.childA j) :=
      Or.inl (Or.inl (p1bStep3_p181_stageHorizSlice_subset_thickening (G.childA j).stage hj))
    have hy_bA : b.map q ∈ Set.range (G.stage.toThickened.basisA j).map :=
      G.childA_inter_stage j ▸ ⟨hj_th, G.stage.toThickened.bdry_subset (mem_range_self q)⟩
    exact False.elim (Set.disjoint_left.mp (G.stage.torus_disjoint_bdry j)
      (G.stage.basisA_subset_bdry j hy_bA).1 (mem_range_self q))
  · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
    have hj_th : b.map q ∈ SmoothModelGrope4D.bodyCarrier (G.childB j) :=
      Or.inl (Or.inl (p1bStep3_p181_stageHorizSlice_subset_thickening (G.childB j).stage hj))
    have hy_bB : b.map q ∈ Set.range (G.stage.toThickened.basisB j).map :=
      G.childB_inter_stage j ▸ ⟨hj_th, G.stage.toThickened.bdry_subset (mem_range_self q)⟩
    exact False.elim (Set.disjoint_left.mp (G.stage.torus_disjoint_bdry j)
      (G.stage.basisB_subset_bdry j hy_bB).1 (mem_range_self q))

end Grope2HorizSlice

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181_glue_detourCap
#print axioms Poincare4DModern.Core.p1bStep3_p181_noSites_cap_lift
#print axioms Poincare4DModern.Core.p1bStep3_p181_stage6_realNormal_nbhd_full
#print axioms Poincare4DModern.Core.p1bStep3_p181_oaiStage_subStage_disj_zeroIm
#print axioms Poincare4DModern.Core.p1bStep3_p181_grope2_subGrope_zero_subset_open
#print axioms Poincare4DModern.Core.p1bStep3_p181_grope2_subGrope_disjoint_horizSlice
