import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03C1_ExtCollarLiftAndKproj4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03A_Stage6ShiftLift4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_01_Unified3PassInterface4D
import Poincare4DModern.Core.BKKPR17_18AsymContract4D

/-!
# Pillar 1B Direct V2 Step 3A (Route B) — Part 3C2a: 4-Band Stage-6 Detour Cap Avoiding `r₆.support ∪ K_caps`
(`OAI_SwarmP1BDirect_Step3A_RouteB_03C2a_Stage6DetourCap4D`)

Constructs the Stage-6 (`d = 0`) base case of `RouteBFullCoreSpec`:
1. **`routeB_softClamp` & `routeB_detourH`**: explicit 4-band affine-in-`v` normal-plane detour
   diffeomorphism connecting `v` (at `‖u‖ ≥ r₁`) to `ρ₀ • softClamp((1/4) • v) + (0, sin α₀)`
   (at `‖u‖ ≤ r₀`) inside `ClosedD2`, never hitting `(0, 0)` whenever `v₁ ≠ 0`!
2. **`routeB_noSites_cap_lift`**: lifts any zero-sites OAI `FramedSurface` `r_cap` (such as a Stage-6
   `.first` cap `r₆.cap p` or a genus-0 Stage-6 surface) directly into an embedded `SmoothCap4D b`
   matching `Φ ∘ r_cap.attachingBoundary.chart ∘ p1bStep3_polarCollarMap ∘ TW` globally on `StandardHandle`,
   with `w.im ≠ 0` everywhere on every nonzero normal shift `C.subCap α ρ`.
3. **`RouteBFullCoreSpec` & `p1bStep3A_stage6_detourCap_coreSpec`**: for ANY Stage-6
   `r₆ : TowerStage .partiallyCapped` and closed `K_caps` avoiding `Φ '' (r₆.support \ B₆)` with
   real normal coordinate `w.im = 0` near `B₆`, produces a `SmoothCap4D b` completely avoiding `K_caps`
   (even at `v = 0`!) and whose every nonzero shift `C.subCap α ρ` (`α ≠ 0`) avoids `Φ '' r₆.support`!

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

/-! ## Section 1 — Soft Normal Clamp & 4-Band Normal-Plane Detour Collar -/

section DetourCollar

private def routeB_s01 (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a))

private lemma routeB_s01_contDiff (a b : ℝ) : ContDiff ℝ ∞ (routeB_s01 a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma routeB_s01_mem_Icc (a b t : ℝ) : 0 ≤ routeB_s01 a b t ∧ routeB_s01 a b t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma routeB_s01_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : routeB_s01 a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private lemma routeB_s01_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : routeB_s01 a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))

private def routeB_softClamp (v : Euc2) : Euc2 :=
  (1 - Real.smoothTransition ((‖v‖ ^ 2 - (3 / 8 : ℝ) ^ 2) / ((1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2))) • v

private lemma routeB_softClamp_contDiff : ContDiff ℝ ∞ routeB_softClamp := by
  unfold routeB_softClamp
  have hsq : ContDiff ℝ ∞ (fun v : Euc2 => ‖v‖ ^ 2) := by
    have : (fun v : Euc2 => ‖v‖ ^ 2) = fun v : Euc2 => (v 0) ^ 2 + (v 1) ^ 2 :=
      funext euc2_norm_sq_expand
    rw [this]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((hsq.sub contDiff_const).div_const _))).smul contDiff_id

private lemma routeB_softClamp_eq_self {v : Euc2} (hv : ‖v‖ ≤ 3 / 8) :
    routeB_softClamp v = v := by
  unfold routeB_softClamp
  have hden : (0 : ℝ) < (1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2 := by norm_num
  have hnum : ‖v‖ ^ 2 - (3 / 8 : ℝ) ^ 2 ≤ 0 := by nlinarith [norm_nonneg v]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le),
    sub_zero, one_smul]

private lemma routeB_softClamp_norm_le (v : Euc2) : ‖routeB_softClamp v‖ ≤ 1 / 2 := by
  unfold routeB_softClamp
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

private def routeB_sSh (t : ℝ) : ℝ := 1 - (3 / 4 : ℝ) * (1 - routeB_s01 (3 / 4) (7 / 8) t)
private def routeB_chiCl (t : ℝ) : ℝ := 1 - routeB_s01 (5 / 8) (3 / 4) t
private def routeB_aIn (ρ₀ t : ℝ) : ℝ := 1 - (1 - ρ₀) * (1 - routeB_s01 (3 / 8) (1 / 2) t)
private def routeB_c0 (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - routeB_s01 (1 / 2) (5 / 8) t) * routeB_s01 (1 / 8) (1 / 4) t
private def routeB_c1 (α₀ t : ℝ) : ℝ := Real.sin α₀ * (1 - routeB_s01 (1 / 4) (3 / 8) t)

private def routeB_detourV (α₀ ρ₀ t : ℝ) (v : Euc2) : Euc2 :=
  let w_cl : Euc2 := (1 - routeB_chiCl t) • (routeB_sSh t • v) +
    routeB_chiCl t • routeB_softClamp ((1 / 4 : ℝ) • v)
  routeB_aIn ρ₀ t • w_cl + WithLp.toLp 2 ![routeB_c0 t, routeB_c1 α₀ t]

private def routeB_detourH (r₀ r₁ α₀ ρ₀ : ℝ) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  let t := (‖u‖ - r₀) / (r₁ - r₀)
  euc2ProdToEuc4 (u, routeB_detourV α₀ ρ₀ t v)

private lemma routeB_detourV_contDiff (α₀ ρ₀ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Euc2 => routeB_detourV α₀ ρ₀ p.1 p.2) := by
  have hsSh : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => routeB_sSh p.1) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_const.sub
      ((routeB_s01_contDiff _ _).comp contDiff_fst)))
  have hchi : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => routeB_chiCl p.1) :=
    contDiff_const.sub ((routeB_s01_contDiff _ _).comp contDiff_fst)
  have haIn : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => routeB_aIn ρ₀ p.1) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_const.sub
      ((routeB_s01_contDiff _ _).comp contDiff_fst)))
  have hc0 : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => routeB_c0 p.1) :=
    (contDiff_const.mul (contDiff_const.sub ((routeB_s01_contDiff _ _).comp contDiff_fst))).mul
      ((routeB_s01_contDiff _ _).comp contDiff_fst)
  have hc1 : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => routeB_c1 α₀ p.1) :=
    contDiff_const.mul (contDiff_const.sub ((routeB_s01_contDiff _ _).comp contDiff_fst))
  have hwcl : ContDiff ℝ ∞ (fun p : ℝ × Euc2 =>
      (1 - routeB_chiCl p.1) • (routeB_sSh p.1 • p.2) +
      routeB_chiCl p.1 • routeB_softClamp ((1 / 4 : ℝ) • p.2)) :=
    ((contDiff_const.sub hchi).smul (hsSh.smul contDiff_snd)).add
      (hchi.smul (routeB_softClamp_contDiff.comp (contDiff_snd.const_smul (1 / 4 : ℝ))))
  have hvec : ContDiff ℝ ∞ (fun p : ℝ × Euc2 =>
      (WithLp.toLp 2 ![routeB_c0 p.1, routeB_c1 α₀ p.1] : Euc2)) := by
    have hpi : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => fun i : Fin 2 => ![routeB_c0 p.1, routeB_c1 α₀ p.1] i) := by
      refine contDiff_pi.mpr fun i => ?_; fin_cases i
      · exact hc0
      · exact hc1
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  exact (haIn.smul hwcl).add hvec

private lemma routeB_detourV_eq_affine {α₀ ρ₀ t : ℝ} {v : Euc2} (hv : ‖v‖ < 3 / 2) :
    routeB_detourV α₀ ρ₀ t v =
      (routeB_aIn ρ₀ t * routeB_sSh t) • v + WithLp.toLp 2 ![routeB_c0 t, routeB_c1 α₀ t] := by
  have hq : ‖(1 / 4 : ℝ) • v‖ ≤ 3 / 8 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  have hcl : routeB_softClamp ((1 / 4 : ℝ) • v) = (1 / 4 : ℝ) • v := routeB_softClamp_eq_self hq
  unfold routeB_detourV; rw [hcl]
  have hw : (1 - routeB_chiCl t) • (routeB_sSh t • v) + routeB_chiCl t • ((1 / 4 : ℝ) • v) =
      routeB_sSh t • v := by
    by_cases ht : 3 / 4 ≤ t
    · have h0 : routeB_chiCl t = 0 := by
        unfold routeB_chiCl; rw [routeB_s01_one (by norm_num) ht, sub_self]
      rw [h0, sub_zero, one_smul, zero_smul, add_zero]
    · push Not at ht
      have hs : routeB_sSh t = 1 / 4 := by
        unfold routeB_sSh; rw [routeB_s01_zero (by norm_num) ht.le]; ring
      rw [hs, ← add_smul]; simp
  rw [hw]; dsimp only; rw [smul_smul]

private lemma routeB_detourV_eq_id {α₀ ρ₀ t : ℝ} (ht : 7 / 8 ≤ t) (v : Euc2) :
    routeB_detourV α₀ ρ₀ t v = v := by
  have h1 : routeB_sSh t = 1 := by
    unfold routeB_sSh; rw [routeB_s01_one (by norm_num) ht]; ring
  have h2 : routeB_chiCl t = 0 := by
    unfold routeB_chiCl; rw [routeB_s01_one (by norm_num) (by linarith)]; ring
  have h3 : routeB_aIn ρ₀ t = 1 := by
    unfold routeB_aIn; rw [routeB_s01_one (by norm_num) (by linarith)]; ring
  have h4 : routeB_c0 t = 0 := by
    unfold routeB_c0; rw [routeB_s01_one (by norm_num) (by linarith)]; ring
  have h5 : routeB_c1 α₀ t = 0 := by
    unfold routeB_c1; rw [routeB_s01_one (by norm_num) (by linarith)]; ring
  unfold routeB_detourV; rw [h1, h2, h3, h4, h5]
  ext i; fin_cases i <;> simp

private lemma routeB_detourV_eq_sub {α₀ ρ₀ t : ℝ} (ht : t ≤ 1 / 8) (v : Euc2) :
    routeB_detourV α₀ ρ₀ t v =
      WithLp.toLp 2 ![ρ₀ * (routeB_softClamp ((1 / 4 : ℝ) • v)) 0,
        Real.sin α₀ + ρ₀ * (routeB_softClamp ((1 / 4 : ℝ) • v)) 1] := by
  have h2 : routeB_chiCl t = 1 := by
    unfold routeB_chiCl; rw [routeB_s01_zero (by norm_num) (by linarith)]; ring
  have h3 : routeB_aIn ρ₀ t = ρ₀ := by
    unfold routeB_aIn; rw [routeB_s01_zero (by norm_num) (by linarith)]; ring
  have h4 : routeB_c0 t = 0 := by
    unfold routeB_c0; rw [routeB_s01_zero (by norm_num) ht]; ring
  have h5 : routeB_c1 α₀ t = Real.sin α₀ := by
    unfold routeB_c1; rw [routeB_s01_zero (by norm_num) (by linarith)]; ring
  unfold routeB_detourV; rw [h2, h3, h4, h5]
  ext i; fin_cases i <;> simp [add_comm]

private lemma routeB_aTot_bounds {ρ₀ : ℝ} (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (t : ℝ) :
    ρ₀ / 4 ≤ routeB_aIn ρ₀ t * routeB_sSh t ∧ routeB_aIn ρ₀ t * routeB_sSh t ≤ 1 := by
  have hs := routeB_s01_mem_Icc (3 / 4) (7 / 8) t
  have ha := routeB_s01_mem_Icc (3 / 8) (1 / 2) t
  have hs_lo : 1 / 4 ≤ routeB_sSh t := by unfold routeB_sSh; nlinarith
  have hs_hi : routeB_sSh t ≤ 1 := by unfold routeB_sSh; nlinarith
  have ha_lo : ρ₀ ≤ routeB_aIn ρ₀ t := by unfold routeB_aIn; nlinarith
  have ha_hi : routeB_aIn ρ₀ t ≤ 1 := by unfold routeB_aIn; nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma routeB_detourV_norm_le_one {α₀ ρ₀ : ℝ}
    (hα0 : 0 < α₀) (hα200 : α₀ ≤ 1 / 200) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1)
    (t : ℝ) {v : Euc2} (hv : ‖v‖ ≤ 1) :
    ‖routeB_detourV α₀ ρ₀ t v‖ ≤ 1 := by
  rw [routeB_detourV_eq_affine (by linarith)]
  have hat := routeB_aTot_bounds hρ0 hρ1 t
  by_cases ht : 5 / 8 ≤ t
  · have hc0 : routeB_c0 t = 0 := by
      unfold routeB_c0; rw [routeB_s01_one (by norm_num) ht]; ring
    have hc1 : routeB_c1 α₀ t = 0 := by
      unfold routeB_c1; rw [routeB_s01_one (by norm_num) (by linarith)]; ring
    have hzero : (WithLp.toLp 2 ![routeB_c0 t, routeB_c1 α₀ t] : Euc2) = 0 := by
      rw [hc0, hc1]; ext i; fin_cases i <;> simp
    rw [hzero, add_zero, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg v]
  · push Not at ht
    have hs : routeB_sSh t = 1 / 4 := by
      unfold routeB_sSh; rw [routeB_s01_zero (by norm_num) (by linarith)]; ring
    have ha_hi : routeB_aIn ρ₀ t ≤ 1 := by
      unfold routeB_aIn; nlinarith [routeB_s01_mem_Icc (3 / 8) (1 / 2) t]
    have ha_lo : 0 ≤ routeB_aIn ρ₀ t := by
      unfold routeB_aIn; nlinarith [routeB_s01_mem_Icc (3 / 8) (1 / 2) t]
    have h_at : routeB_aIn ρ₀ t * routeB_sSh t ≤ 1 / 4 := by rw [hs]; nlinarith
    have hc0_bd : 0 ≤ routeB_c0 t ∧ routeB_c0 t ≤ 1 / 2 := by
      unfold routeB_c0
      have h1 := routeB_s01_mem_Icc (1 / 2) (5 / 8) t
      have h2 := routeB_s01_mem_Icc (1 / 8) (1 / 4) t
      exact ⟨by nlinarith, by nlinarith⟩
    have hsin_pos : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
    have hsin_le : Real.sin α₀ ≤ 1 / 200 := (Real.sin_le hα0.le).trans hα200
    have hc1_bd : 0 ≤ routeB_c1 α₀ t ∧ routeB_c1 α₀ t ≤ 1 / 200 := by
      unfold routeB_c1
      have h1 := routeB_s01_mem_Icc (1 / 4) (3 / 8) t
      exact ⟨by nlinarith, by nlinarith⟩
    have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
    have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
    have hsq : ‖(routeB_aIn ρ₀ t * routeB_sSh t) • v + WithLp.toLp 2 ![routeB_c0 t, routeB_c1 α₀ t]‖ ^ 2 ≤ 1 := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hx : |(routeB_aIn ρ₀ t * routeB_sSh t) * v 0 + routeB_c0 t| ≤ 3 / 4 := by
        rw [abs_le]; constructor <;> nlinarith [(abs_le.mp hv0).1, (abs_le.mp hv0).2]
      have hy : |(routeB_aIn ρ₀ t * routeB_sSh t) * v 1 + routeB_c1 α₀ t| ≤ 3 / 8 := by
        rw [abs_le]; constructor <;> nlinarith [(abs_le.mp hv1).1, (abs_le.mp hv1).2]
      have hx2 : ((routeB_aIn ρ₀ t * routeB_sSh t) * v 0 + routeB_c0 t) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((routeB_aIn ρ₀ t * routeB_sSh t) * v 0 + routeB_c0 t)]
      have hy2 : ((routeB_aIn ρ₀ t * routeB_sSh t) * v 1 + routeB_c1 α₀ t) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((routeB_aIn ρ₀ t * routeB_sSh t) * v 1 + routeB_c1 α₀ t)]
      nlinarith
    nlinarith [norm_nonneg ((routeB_aIn ρ₀ t * routeB_sSh t) • v + WithLp.toLp 2 ![routeB_c0 t, routeB_c1 α₀ t])]

private lemma routeB_detourV_ne_zero {α₀ ρ₀ : ℝ}
    (hα0 : 0 < α₀) (hα200 : α₀ ≤ 1 / 200) (hρ0 : 0 < ρ₀) (hρ_sin : ρ₀ ≤ Real.sin α₀ / 8)
    (t : ℝ) {v : Euc2} (hv : ‖v‖ ≤ 1) (hv1 : v 1 ≠ 0) :
    routeB_detourV α₀ ρ₀ t v ≠ 0 := by
  have hsin_pos : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
  have hsin_le : Real.sin α₀ ≤ 1 / 200 := (Real.sin_le hα0.le).trans hα200
  have hρ1 : ρ₀ ≤ 1 := by linarith
  rw [routeB_detourV_eq_affine (by linarith)]
  have hat := routeB_aTot_bounds hρ0 hρ1 t
  intro h0
  by_cases ht1 : 3 / 8 ≤ t
  · have hc1 : routeB_c1 α₀ t = 0 := by
      unfold routeB_c1; rw [routeB_s01_one (by norm_num) ht1]; ring
    have h1 := congrArg (fun w : Euc2 => w 1) h0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, PiLp.zero_apply, hc1, add_zero] at h1
    exact mul_ne_zero (by linarith) hv1 h1
  · push Not at ht1
    by_cases ht2 : 1 / 4 ≤ t
    · have hc0 : routeB_c0 t = 1 / 2 := by
        unfold routeB_c0
        rw [routeB_s01_zero (by norm_num) (by linarith), routeB_s01_one (by norm_num) ht2]; ring
      have hs : routeB_sSh t = 1 / 4 := by
        unfold routeB_sSh; rw [routeB_s01_zero (by norm_num) (by linarith)]; ring
      have ha_hi : routeB_aIn ρ₀ t ≤ 1 := by
        unfold routeB_aIn; nlinarith [routeB_s01_mem_Icc (3 / 8) (1 / 2) t]
      have ha_lo : 0 ≤ routeB_aIn ρ₀ t := by
        unfold routeB_aIn; nlinarith [routeB_s01_mem_Icc (3 / 8) (1 / 2) t]
      have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
      have h1 := congrArg (fun w : Euc2 => w 0) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        PiLp.zero_apply, hc0, hs] at h1
      nlinarith [(abs_le.mp hv0).1, (abs_le.mp hv0).2]
    · push Not at ht2
      have hc1 : routeB_c1 α₀ t = Real.sin α₀ := by
        unfold routeB_c1; rw [routeB_s01_zero (by norm_num) ht2.le]; ring
      have ha : routeB_aIn ρ₀ t = ρ₀ := by
        unfold routeB_aIn; rw [routeB_s01_zero (by norm_num) (by linarith)]; ring
      have hs : routeB_sSh t = 1 / 4 := by
        unfold routeB_sSh; rw [routeB_s01_zero (by norm_num) (by linarith)]; ring
      have hv1_le : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
      have h1 := congrArg (fun w : Euc2 => w 1) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, PiLp.zero_apply, hc1, ha, hs] at h1
      nlinarith [(abs_le.mp hv1_le).1, (abs_le.mp hv1_le).2]

set_option maxHeartbeats 800000 in
private lemma routeB_detourH_props {r₀ r₁ α₀ ρ₀ : ℝ}
    (hr : r₀ < r₁) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) :
    ContDiffOn ℝ ∞ (routeB_detourH r₀ r₁ α₀ ρ₀) {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} ∧
    Set.InjOn (routeB_detourH r₀ r₁ α₀ ρ₀)
      {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} ∧
    (∀ z : Euc4, 0 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).2‖ < 3 / 2 →
      Function.Bijective (fderiv ℝ (routeB_detourH r₀ r₁ α₀ ρ₀) z)) := by
  have hOpen1 : IsOpen {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
  have ht_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => (‖(euc4ToEuc2Prod z).1‖ - r₀) / (r₁ - r₀))
      {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} := by
    intro z hz
    have hne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_pos_iff.mp hz
    have hn : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z :=
      (contDiffAt_norm (𝕜 := ℝ) hne).comp z euc4FstCLM.contDiff.contDiffAt
    exact ((hn.sub contDiffAt_const).div_const _).contDiffWithinAt
  have hH_cd : ContDiffOn ℝ ∞ (routeB_detourH r₀ r₁ α₀ ρ₀) {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} := by
    refine contDiff_euc2ProdToEuc4.comp_contDiffOn ?_
    exact euc4FstCLM.contDiff.contDiffOn.prodMk
      ((routeB_detourV_contDiff α₀ ρ₀).comp_contDiffOn (ht_cd.prodMk euc4SndCLM.contDiff.contDiffOn))
  refine ⟨hH_cd, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    have hf := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
    have hs := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
    simp only [routeB_detourH, euc4ToEuc2Prod_euc2ProdToEuc4] at hf hs
    rw [hf] at hs
    rw [routeB_detourV_eq_affine hz₁.2, routeB_detourV_eq_affine hz₂.2] at hs
    have hsc := add_right_cancel hs
    have ha_pos : 0 < routeB_aIn ρ₀ ((‖(euc4ToEuc2Prod z₂).1‖ - r₀) / (r₁ - r₀)) *
        routeB_sSh ((‖(euc4ToEuc2Prod z₂).1‖ - r₀) / (r₁ - r₀)) :=
      by linarith [(routeB_aTot_bounds hρ0 hρ1 _).1]
    have hv : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 :=
      smul_right_injective Euc2 ha_pos.ne' hsc
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hf hv]
  · intro z hu hv
    -- Near `z`, `routeB_detourH` agrees with the explicit affine-in-`v` map whose inverse is `C^∞`!
    let t_of (u : Euc2) : ℝ := (‖u‖ - r₀) / (r₁ - r₀)
    let a_of (u : Euc2) : ℝ := routeB_aIn ρ₀ (t_of u) * routeB_sSh (t_of u)
    let c_of (u : Euc2) : Euc2 := WithLp.toLp 2 ![routeB_c0 (t_of u), routeB_c1 α₀ (t_of u)]
    let F_loc : Euc4 → Euc4 := fun w =>
      euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, a_of (euc4ToEuc2Prod w).1 • (euc4ToEuc2Prod w).2 + c_of (euc4ToEuc2Prod w).1)
    let G_loc : Euc4 → Euc4 := fun w =>
      euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, (a_of (euc4ToEuc2Prod w).1)⁻¹ • ((euc4ToEuc2Prod w).2 - c_of (euc4ToEuc2Prod w).1))
    have hO : IsOpen {w : Euc4 | 0 < ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).2‖ < 3 / 2} :=
      hOpen1.inter (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
    have hEq_ev : routeB_detourH r₀ r₁ α₀ ρ₀ =ᶠ[𝓝 z] F_loc := by
      filter_upwards [hO.mem_nhds ⟨hu, hv⟩] with w hw
      unfold routeB_detourH F_loc; congr 1; exact Prod.ext rfl (routeB_detourV_eq_affine hw.2)
    have ht_at : ∀ u : Euc2, 0 < ‖u‖ → ContDiffAt ℝ ∞ t_of u := fun u hu' =>
      ((contDiffAt_norm (𝕜 := ℝ) (norm_pos_iff.mp hu')).sub contDiffAt_const).div_const _
    have ha_at : ∀ u : Euc2, 0 < ‖u‖ → ContDiffAt ℝ ∞ a_of u := fun u hu' =>
      ((contDiff_const.sub (contDiff_const.mul (contDiff_const.sub (routeB_s01_contDiff _ _)))).contDiffAt.comp u (ht_at u hu')).mul
        ((contDiff_const.sub (contDiff_const.mul (contDiff_const.sub (routeB_s01_contDiff _ _)))).contDiffAt.comp u (ht_at u hu'))
    have hc_at : ∀ u : Euc2, 0 < ‖u‖ → ContDiffAt ℝ ∞ c_of u := fun u hu' => by
      have hc0_at : ContDiffAt ℝ ∞ (fun u' => routeB_c0 (t_of u')) u :=
        (((contDiff_const.mul (contDiff_const.sub (routeB_s01_contDiff _ _))).mul
          (routeB_s01_contDiff _ _)).contDiffAt.comp u (ht_at u hu'))
      have hc1_at : ContDiffAt ℝ ∞ (fun u' => routeB_c1 α₀ (t_of u')) u :=
        ((contDiff_const.mul (contDiff_const.sub (routeB_s01_contDiff _ _))).contDiffAt.comp u (ht_at u hu'))
      have hpi : ContDiffAt ℝ ∞ (fun u' => fun i : Fin 2 => ![routeB_c0 (t_of u'), routeB_c1 α₀ (t_of u')] i) u := by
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
        dsimp only [a_of]; linarith [(routeB_aTot_bounds hρ0 hρ1 _).1]
      refine contDiff_euc2ProdToEuc4.contDiffAt.comp (F_loc z) (euc4FstCLM.contDiff.contDiffAt.prodMk ?_)
      exact ((((ha_at _ huF).inv ha_ne).comp (F_loc z) euc4FstCLM.contDiff.contDiffAt)).smul
        (euc4SndCLM.contDiff.contDiffAt.sub ((hc_at _ huF).comp (F_loc z) euc4FstCLM.contDiff.contDiffAt))
    have hGF : G_loc ∘ F_loc = id := by
      funext w; dsimp only [Function.comp_apply, id_eq, G_loc, F_loc]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_right, smul_smul]
      have ha_ne : a_of (euc4ToEuc2Prod w).1 ≠ 0 := by
        dsimp only [a_of]; linarith [(routeB_aTot_bounds hρ0 hρ1 _).1]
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

end DetourCollar

/-! ## Section 2 — Zero-Sites `FramedSurface` → Globally Embedded `SmoothCap4D` -/

section NoSitesCapLift

private lemma routeB_noSites_image_eq (r : FramedSurface) (hempty : r.sites.sites = ∅) :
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
/-- Lifts ANY zero-sites OAI `FramedSurface` `r_cap` (`r_cap.sites.sites = ∅`, such as a Stage-6
`.first` cap `r₆.cap p` or a genus-0 Stage-6 surface) into a globally embedded `SmoothCap4D b`
matching `Φ ∘ r_cap.attachingBoundary.chart ∘ p1bStep3_polarCollarMap η ρ_base sgn ∘ TW` on
ALL of `StandardHandle`! -/
lemma routeB_noSites_cap_lift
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
  obtain ⟨ε_d, hεd_pos, hεd_thick⟩ :=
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
    have hρ_ed : ρ_base < ε_d / 4 :=
      hρ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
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
      have hs1 := htube_sub ⟨hOb_surf (mem_image_of_mem r_cap.sites.planeInclusion h1.2.1), h1.2.2⟩
      have hs2 := htube_sub ⟨hOb_surf (mem_image_of_mem r_cap.sites.planeInclusion h2.2.1), h2.2.2⟩
      have hcEq := hΦ_inj hs1.2 hs2.2 hEq
      have hpEq := e_r.injOn hs1.1 hs2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hcEq)
      have hz1 : (bc (handleToEuc4 p₁)).1 = (bc (handleToEuc4 p₂)).1 :=
        r_cap.sites.diffeoOn_planeInclusion.injOn (hOb_src h1.2.1) (hOb_src h2.2.1) (congrArg Prod.fst hpEq)
      have hz2 : (bc (handleToEuc4 p₁)).2 = (bc (handleToEuc4 p₂)).2 := congrArg Prod.snd hpEq
      have hbcEq : bc (handleToEuc4 p₁) = bc (handleToEuc4 p₂) := Prod.ext hz1 hz2
      have htw_le : ∀ p : StandardHandle,
          ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ ≤ 1 ∧ |(euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1| ≤ 3 / 2 :=
        fun p => ⟨by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2,
          by rw [hTW_snd]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
             have h1' : |(p.2 : Euc2) 1| ≤ 1 :=
               (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
             linarith⟩
      exact isEmbedding_handleToEuc4.injective
        (hTW_inj (hp_inj (htw_le p₁) (htw_le p₂) hbcEq))
    -- Smoothly squash `Euc4` into `U_dom` fixing a neighborhood of `StandardHandle`:
    have hH_cpt : IsCompact (handleToEuc4 '' (univ : Set StandardHandle)) := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      exact isCompact_univ.image isEmbedding_handleToEuc4.continuous
    obtain ⟨δ_u, hδu_pos, hδu_thick⟩ := hH_cpt.exists_thickening_subset_open hUdom_o hH_sub_U
    let r_sq : ℝ := min (1 / 4) (δ_u / 4)
    have hrsq_pos : 0 < r_sq := lt_min (by norm_num) (by positivity)
    have hrsq_lt : 2 * r_sq < δ_u := by have : r_sq ≤ δ_u / 4 := min_le_right _ _; linarith
    let sq2 : Euc2 → Euc2 := fun v =>
      let s := Real.smoothTransition ((‖v‖ ^ 2 - (1 + r_sq / 2) ^ 2) / ((1 + r_sq) ^ 2 - (1 + r_sq / 2) ^ 2))
      (1 - s) • v
    have hsq2_cd : ContDiff ℝ ∞ sq2 := by
      unfold sq2
      have hsq : ContDiff ℝ ∞ (fun v : Euc2 => ‖v‖ ^ 2) := by
        have : (fun v : Euc2 => ‖v‖ ^ 2) = fun v : Euc2 => (v 0) ^ 2 + (v 1) ^ 2 :=
          funext euc2_norm_sq_expand
        rw [this]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
      exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((hsq.sub contDiff_const).div_const _))).smul contDiff_id
    have hsq2_id : ∀ v : Euc2, ‖v‖ ≤ 1 + r_sq / 2 → sq2 v = v := fun v hv => by
      unfold sq2
      have hden : 0 < (1 + r_sq) ^ 2 - (1 + r_sq / 2) ^ 2 := by nlinarith
      have hnum : ‖v‖ ^ 2 - (1 + r_sq / 2) ^ 2 ≤ 0 := by nlinarith [norm_nonneg v]
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le)]
      dsimp only; rw [sub_zero, one_smul]
    have hsq2_bd : ∀ v : Euc2, ‖sq2 v‖ ≤ 1 + r_sq := fun v => by
      unfold sq2
      by_cases hv : ‖v‖ ≤ 1 + r_sq
      · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
        have h0 := Real.smoothTransition.nonneg ((‖v‖ ^ 2 - (1 + r_sq / 2) ^ 2) / ((1 + r_sq) ^ 2 - (1 + r_sq / 2) ^ 2))
        nlinarith [norm_nonneg v]
      · push Not at hv
        have hden : 0 < (1 + r_sq) ^ 2 - (1 + r_sq / 2) ^ 2 := by nlinarith
        have hge : 1 ≤ (‖v‖ ^ 2 - (1 + r_sq / 2) ^ 2) / ((1 + r_sq) ^ 2 - (1 + r_sq / 2) ^ 2) := by
          rw [one_le_div hden]; nlinarith [norm_nonneg v]
        rw [Real.smoothTransition.one_of_one_le hge]; dsimp only; rw [sub_self, zero_smul, norm_zero]; linarith
    let sq4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (sq2 (euc4ToEuc2Prod z).1, sq2 (euc4ToEuc2Prod z).2)
    have hsq4_cd : ContDiff ℝ ∞ sq4 :=
      contDiff_euc2ProdToEuc4.comp ((hsq2_cd.comp euc4FstCLM.contDiff).prodMk (hsq2_cd.comp euc4SndCLM.contDiff))
    have hsq4_in : ∀ z : Euc4, sq4 z ∈ U_dom := fun z => by
      have h1 := hsq2_bd (euc4ToEuc2Prod z).1
      have h2 := hsq2_bd (euc4ToEuc2Prod z).2
      let proj1 : Euc2 → Euc2 := fun v => if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
      have hp_norm : ∀ v : Euc2, ‖proj1 v‖ ≤ 1 := fun v => by
        dsimp only [proj1]; split_ifs with h
        · exact h
        · have hp : 0 < ‖v‖ := by linarith
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
      have hp_dist : ∀ v : Euc2, ‖v‖ ≤ 1 + r_sq → ‖v - proj1 v‖ ≤ r_sq := fun v hv => by
        dsimp only [proj1]; split_ifs with h
        · rw [sub_self, norm_zero]; exact hrsq_pos.le
        · push Not at h
          have hp : 0 < ‖v‖ := by linarith
          have hsub : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
          rw [hsub, norm_smul, Real.norm_of_nonneg (by
            have : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.le; linarith)]
          have hmul : (1 - ‖v‖⁻¹) * ‖v‖ = ‖v‖ - 1 := by field_simp [hp.ne']
          linarith
      let q : StandardHandle :=
        (⟨proj1 (sq2 (euc4ToEuc2Prod z).1), mem_closedBall_zero_iff.mpr (hp_norm _)⟩,
         ⟨proj1 (sq2 (euc4ToEuc2Prod z).2), mem_closedBall_zero_iff.mpr (hp_norm _)⟩)
      refine hδu_thick (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 q, ⟨q, mem_univ _, rfl⟩, ?_⟩)
      rw [dist_eq_norm]
      have hle := norm_euc2ProdToEuc4_sub_le (sq2 (euc4ToEuc2Prod z).1) (sq2 (euc4ToEuc2Prod z).2) q.1.1 q.2.1
      have h1' := hp_dist _ h1
      have h2' := hp_dist _ h2
      calc ‖sq4 z - handleToEuc4 q‖ ≤ ‖sq2 (euc4ToEuc2Prod z).1 - q.1.1‖ + ‖sq2 (euc4ToEuc2Prod z).2 - q.2.1‖ := hle
        _ ≤ r_sq + r_sq := add_le_add h1' h2'
        _ < δ_u := by linarith
    let extM : Euc4 → M := F_raw ∘ sq4
    have hext_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM := fun z =>
      (hF_reg (sq4 z) (hsq4_in z)).1.comp z hsq4_cd.contDiffAt.contMDiffAt
    have hext_ev : ∀ p : StandardHandle, extM =ᶠ[𝓝 (handleToEuc4 p)] F_raw := fun p => by
      let O : Set Euc4 := {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 + r_sq / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ < 1 + r_sq / 2}
      have hO : IsOpen O :=
        (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
      filter_upwards [hO.mem_nhds ⟨by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.1.2) (by linarith),
        by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by linarith)⟩] with w hw
      change F_raw (sq4 w) = F_raw w
      congr 1; unfold sq4; rw [hsq2_id _ hw.1.le, hsq2_id _ hw.2.le]; exact euc2ProdToEuc4_euc4ToEuc2Prod w
    have hfr_eq : ∀ p : StandardHandle, extM (handleToEuc4 p) = F_raw (handleToEuc4 p) :=
      fun p => (hext_ev p).self_of_nhds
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
        locally_injective := fun _ => ⟨univ, univ_mem, (fun p₁ p₂ _ _ h => hF_inj (by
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
            rw [hfr_eq p]; exact (hext_ev p).fun_comp (chartAt Euc4 (F_raw (handleToEuc4 p)))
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
        simpa [normalStripBlendMap, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one] using h1)⟩)
    have hEq' : C.disc.framing p' = Φ y := hEq.symm
    change extM (handleToEuc4 p') = Φ y at hEq'
    rw [hfr_eq p'] at hEq'
    have hy_in : y ∈ r_cap.attachingBoundary.chart '' (closedUnitDisk ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
      rwa [← routeB_noSites_image_eq r_cap hempty]
    rcases hy_in with ⟨⟨z₀, w₀⟩, ⟨hz₀, hw₀⟩, rfl⟩
    have hw0 : w₀ = 0 := hw₀; subst hw0
    have h1 := hH_sub_U ⟨p', mem_univ _, rfl⟩
    have hs1 := htube_sub ⟨hOb_surf (mem_image_of_mem r_cap.sites.planeInclusion h1.2.1), h1.2.2⟩
    have hs2 := htube_sub ⟨hOb_surf (mem_image_of_mem r_cap.sites.planeInclusion (hcl_Ob hz₀)), mem_ball_self hρtube_pos⟩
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

/-! ## Section 3 — `RouteBFullCoreSpec` & Stage-6 Detour Cap (`d = 0`) -/

section Stage6DetourCap

/-- Full-support + external-`K_caps`-avoiding core lift specification for a `d`-stage tower `T`:
every lifted grope `G` avoids `K_caps` globally (even at `β = 0`), and every nonzero normal shift
`G.subGrope α ρ` / `G.subGropeRot α ρ` (`α ≠ 0`, `ρ ≤ |sin α| / 4`) avoids `Φ '' T.support`
(including ALL Stage-6 surfaces and `.first` caps)! -/
def RouteBFullCoreSpec
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (d : ℕ) (T : Tower) (W U_box : Set complexTwoSpace)
    (Φ : complexTwoSpace → M) (K_caps : Set M) : Prop :=
  ∃ η_max : ℝ, 0 < η_max ∧ η_max ≤ 1 / 2 ∧
    ∀ {η : ℝ}, 0 < η → η < η_max →
      ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace),
        0 < ρ_max ∧
        IsCompact K_body ∧ K_body ⊆ U_box ∧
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
              b.map p = Φ (T.attachingBoundary.chart
                (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
            ∃ G : SmoothModelGrope4D b d,
              SmoothModelGrope4D.bodyCarrier G ⊆ Φ '' W ∧
              Disjoint (SmoothModelGrope4D.carrier G) K_caps ∧
              (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ y ∈ SmoothModelGrope4D.capsCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ y ∈ SmoothModelGrope4D.openCapsCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ {α ρ : ℝ} (hα0 : 0 < |α|) (hα : |α| ≤ gropeShiftBound d)
                (hρs0 : 0 < ρ) (hρs : ρ ≤ |Real.sin α| / 4),
                have hρ32 : ρ ≤ 1 / 32 :=
                  fplus_rho_le_32 ((hα.trans (gropeShiftBound_le_200 d)).trans (by norm_num)) hρs
                Disjoint (G.subGrope hα hρs0 hρ32).1.carrier (Φ '' T.support))

set_option maxHeartbeats 1200000 in
/-- Helper: `SmoothModelSurfaceStage4D.subStage` of a `p1bStep3_oaiStage_to_smoothModelSurface`
stage avoids the entire `{w.im = 0, ‖w‖ < ρ_tube}` slice of `r.chart`! -/
private lemma routeB_oaiStage_subStage_disj_zeroIm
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
        x.1 ∈ r.sites.surface ∧ ‖x.2‖ < ρ_tube ∧ x.2.im = 0})) := by
  have hα16 : |α| ≤ 1 / 16 := hα.trans (by norm_num)
  have hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
  have hρ_rad : ρ_base < (1 - η / 2) / 2 := by linarith
  have hsgn_ne : sgn ≠ 0 := by intro h0; rw [h0, abs_zero] at hsgn; norm_num at hsgn
  have hlam0 : 0 < 2 * Real.pi * (ρ_base / 8) := by positivity
  have hρtor0 : 0 < ρ_base / 8 := by positivity
  rw [Set.disjoint_left]
  rintro y hyS ⟨_, ⟨⟨s, w⟩, ⟨hs, hw_lt, hw_im⟩, rfl⟩, rfl⟩
  have hsw_src := htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr hw_lt⟩
  rw [(S.subStage hα hρs0 hρ32).thickening_eq] at hyS
  rcases hyS with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hyT
  · set v_sh : ClosedD2 := ⟨normalStripBlendMap α ρ_s p.1.1 p.2.1,
      mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32 (mem_closedBall_zero_iff.mp p.2.2))⟩
    have hEq' : S.baseMap (handleToEuc4 (p.1, v_sh)) = Φ (r.chart (s, w)) := hEq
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
        have h1 := hbd.1; rw [hTW_norm] at h1
        simpa [pc, handleToEuc4] using h1.trans (mem_closedBall_zero_iff.mp u'.2)), ?_⟩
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
    have hpc_src := htube_sub ⟨hsurf_sub (r.sites.plane_mem_surface hpc1_pd),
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
    have hpin_src := htube_sub ⟨hsurf_sub (r.sites.torus_mem_surface (e j0).2 _ htw1),
      mem_ball_zero_iff.mpr htw2_lt⟩
    have hcEq := hΦ_inj hpin_src.2 hsw_src.2 hEq
    have hpEq := e_r.injOn hpin_src.1 hsw_src.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hcEq)
    have him0 : tw.2.im = 0 := by rw [congrArg Prod.snd hpEq]; exact hw_im
    rw [htw2_eq, hv_eq] at him0
    have hy_ne := fplus_normalStrip_y_ne_zero hα0 hα16 hρs0 hρs hv
    simp only [p1bStep3_normalSign, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at him0
    exact mul_ne_zero hsgn_ne (mul_ne_zero hρtor0.ne' hy_ne) him0

private lemma routeB_norm_ge_half_in_puncturedDiscBase {g : ℕ} (hg : 1 ≤ g)
    {p : StandardHandle} (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖) :
    p ∈ puncturedDiscBase g hg := fun j => by
  by_contra hlt; push Not at hlt
  have := punctureBall_norm_lt_quarter hg j hlt.le
  linarith

set_option maxHeartbeats 1600000 in
/-- Standalone 4-band detour collar gluer: connects `C_sh : SmoothCap4D (b.subDisc α₀ ρ₀)` on
`‖u‖ ≤ r₀` smoothly to `b` via `S.baseMap ∘ routeB_detourH r₀ r₁ α₀ ρ₀` on `r_lo ≤ ‖u‖ ≤ 1`. -/
private lemma routeB_glue_detourCap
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
  -- Open neighborhood of `{r_lo ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}` inside `S.baseOpenDom`:
  let K_ann : Set Euc4 :=
    {z : Euc4 | r_lo ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKann_sub : K_ann ⊆ S.baseOpenDom := by
    intro z hz
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.2.1⟩,
       ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩)
    have hp_pb : p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
      routeB_norm_ge_half_in_puncturedDiscBase S.genus_pos (by change (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1])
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
  -- Smooth squashes `sq_u` (on `r_lo < ‖u‖`) and `sq_v` (on `Euc2`):
  let sq_u : Euc2 → Euc2 := fun u =>
    let r := ‖u‖
    let s := routeB_s01 (1 + ε_s / 2) (1 + ε_s) r
    (((1 - s) * r + s * (1 + ε_s)) / r) • u
  let sq_v : Euc2 → Euc2 := fun v =>
    (1 - Real.smoothTransition ((‖v‖ ^ 2 - (1 + ε_s / 2) ^ 2) / ((1 + ε_s) ^ 2 - (1 + ε_s / 2) ^ 2))) • v
  have hsqu_cd : ContDiffOn ℝ ∞ sq_u {u : Euc2 | r_lo < ‖u‖} := by
    intro u hu
    have hu' : r_lo < ‖u‖ := hu
    have hne : u ≠ 0 := norm_pos_iff.mp (by linarith)
    have hn : ContDiffAt ℝ ∞ (fun w : Euc2 => ‖w‖) u := contDiffAt_norm (𝕜 := ℝ) hne
    have hs : ContDiffAt ℝ ∞ (fun w : Euc2 => routeB_s01 (1 + ε_s / 2) (1 + ε_s) ‖w‖) u :=
      (routeB_s01_contDiff _ _).contDiffAt.comp u hn
    have hsc : ContDiffAt ℝ ∞ (fun w : Euc2 =>
        ((1 - routeB_s01 (1 + ε_s / 2) (1 + ε_s) ‖w‖) * ‖w‖ +
          routeB_s01 (1 + ε_s / 2) (1 + ε_s) ‖w‖ * (1 + ε_s)) / ‖w‖) u :=
      (((contDiffAt_const.sub hs).mul hn).add (hs.mul contDiffAt_const)).div hn (norm_ne_zero_iff.mpr hne)
    exact (hsc.smul contDiffAt_id).contDiffWithinAt
  have hsqu_id : ∀ u : Euc2, r_lo < ‖u‖ → ‖u‖ ≤ 1 + ε_s / 2 → sq_u u = u := fun u hu1 hu2 => by
    have hpos : 0 < ‖u‖ := by linarith
    have hs0 : routeB_s01 (1 + ε_s / 2) (1 + ε_s) ‖u‖ = 0 := routeB_s01_zero (by linarith) hu2
    dsimp only [sq_u]; rw [hs0]; simp [div_self hpos.ne']
  have hsqu_bd : ∀ u : Euc2, r_lo < ‖u‖ → r_lo < ‖sq_u u‖ ∧ ‖sq_u u‖ ≤ 1 + ε_s := fun u hu => by
    have hpos : 0 < ‖u‖ := by linarith
    set s := routeB_s01 (1 + ε_s / 2) (1 + ε_s) ‖u‖
    have hs : 0 ≤ s ∧ s ≤ 1 := routeB_s01_mem_Icc (1 + ε_s / 2) (1 + ε_s) ‖u‖
    have hnum_pos : 0 < (1 - s) * ‖u‖ + s * (1 + ε_s) := by nlinarith
    have hnorm : ‖sq_u u‖ = (1 - s) * ‖u‖ + s * (1 + ε_s) := by
      dsimp only [sq_u]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hnum_pos.le hpos.le), div_mul_cancel₀ _ hpos.ne']
    rw [hnorm]; constructor
    · nlinarith [hs.1, hs.2, hu, hrlo_lt, hεs_pos]
    · by_cases hle : ‖u‖ ≤ 1 + ε_s
      · nlinarith
      · push Not at hle
        have hs1 : s = 1 := routeB_s01_one (by linarith) hle.le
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
      ‖routeB_detourV α₀ ρ₀ t w‖ ≤ 1 + ε_s := by
    intro t w hw
    have hw_lt : ‖w‖ < 3 / 2 := by linarith
    rw [routeB_detourV_eq_affine hw_lt]
    have hat := routeB_aTot_bounds hρ₀0 hρ₀1 t
    by_cases ht : 5 / 8 ≤ t
    · have hc0 : routeB_c0 t = 0 := by unfold routeB_c0; rw [routeB_s01_one (by norm_num) ht]; ring
      have hc1 : routeB_c1 α₀ t = 0 := by unfold routeB_c1; rw [routeB_s01_one (by norm_num) (by linarith)]; ring
      have hz : (WithLp.toLp 2 ![routeB_c0 t, routeB_c1 α₀ t] : Euc2) = 0 := by
        rw [hc0, hc1]; ext i; fin_cases i <;> simp
      rw [hz, add_zero, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg w]
    · push Not at ht
      have hs : routeB_sSh t = 1 / 4 := by unfold routeB_sSh; rw [routeB_s01_zero (by norm_num) (by linarith)]; ring
      have ha_hi : routeB_aIn ρ₀ t ≤ 1 := by unfold routeB_aIn; nlinarith [routeB_s01_mem_Icc (3 / 8) (1 / 2) t]
      have ha_lo : 0 ≤ routeB_aIn ρ₀ t := by unfold routeB_aIn; nlinarith [routeB_s01_mem_Icc (3 / 8) (1 / 2) t]
      have h_at : routeB_aIn ρ₀ t * routeB_sSh t ≤ 1 / 4 := by rw [hs]; nlinarith
      have hsin_pos : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi hα₀0 (by linarith [Real.two_le_pi])
      have hsin_le : Real.sin α₀ ≤ 1 / 200 := (Real.sin_le hα₀0.le).trans hα₀200
      have hc0_le : 0 ≤ routeB_c0 t ∧ routeB_c0 t ≤ 1 / 2 := by
        unfold routeB_c0
        exact ⟨by nlinarith [routeB_s01_mem_Icc (1 / 2) (5 / 8) t, routeB_s01_mem_Icc (1 / 8) (1 / 4) t],
          by nlinarith [routeB_s01_mem_Icc (1 / 2) (5 / 8) t, routeB_s01_mem_Icc (1 / 8) (1 / 4) t]⟩
      have hc1_le : 0 ≤ routeB_c1 α₀ t ∧ routeB_c1 α₀ t ≤ 1 / 200 := by
        unfold routeB_c1
        exact ⟨by nlinarith [routeB_s01_mem_Icc (1 / 4) (3 / 8) t],
          by nlinarith [routeB_s01_mem_Icc (1 / 4) (3 / 8) t]⟩
      have hc_norm : ‖(WithLp.toLp 2 ![routeB_c0 t, routeB_c1 α₀ t] : Euc2)‖ ≤ 5 / 8 := by
        have hsq : ‖(WithLp.toLp 2 ![routeB_c0 t, routeB_c1 α₀ t] : Euc2)‖ ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by
          rw [euc2_norm_sq_expand]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
        nlinarith [norm_nonneg (WithLp.toLp 2 ![routeB_c0 t, routeB_c1 α₀ t] : Euc2)]
      calc ‖(routeB_aIn ρ₀ t * routeB_sSh t) • w + WithLp.toLp 2 ![routeB_c0 t, routeB_c1 α₀ t]‖
          ≤ ‖(routeB_aIn ρ₀ t * routeB_sSh t) • w‖ + ‖(WithLp.toLp 2 ![routeB_c0 t, routeB_c1 α₀ t] : Euc2)‖ :=
            norm_add_le _ _
        _ = (routeB_aIn ρ₀ t * routeB_sSh t) * ‖w‖ + ‖(WithLp.toLp 2 ![routeB_c0 t, routeB_c1 α₀ t] : Euc2)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        _ ≤ (1 / 4) * (1 + ε_s) + 5 / 8 := by nlinarith [norm_nonneg w]
        _ ≤ 1 + ε_s := by linarith
  -- Define inner and outer charts and paste on `r_mid`:
  let F_in : Euc4 → M := fun z =>
    C_sh.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, routeB_softClamp ((1 / 4 : ℝ) • sq_v (euc4ToEuc2Prod z).2)))
  let G_out : Euc4 → Euc4 := fun z =>
    routeB_detourH r₀ r₁ α₀ ρ₀ (euc2ProdToEuc4 (sq_u (euc4ToEuc2Prod z).1, sq_v (euc4ToEuc2Prod z).2))
  let F_out : Euc4 → M := S.baseMap ∘ G_out
  let extM : Euc4 → M := fun z => if ‖(euc4ToEuc2Prod z).1‖ < r_mid then F_in z else F_out z
  -- Overlap agreement on `r_lo < ‖u‖ < r₀ + (r₁ - r₀) / 8`:
  have hOverlap : ∀ z : Euc4, r_lo < ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ < r₀ + (r₁ - r₀) / 8 → F_in z = F_out z := by
    intro z hlo hhi
    set u := (euc4ToEuc2Prod z).1
    set v := (euc4ToEuc2Prod z).2
    have hu_lt1 : ‖u‖ < 1 := by linarith
    have hsqu : sq_u u = u := hsqu_id u hlo (by linarith)
    set w := routeB_softClamp ((1 / 4 : ℝ) • sq_v v)
    have hw_le1 : ‖w‖ ≤ 1 := (routeB_softClamp_norm_le _).trans (by norm_num)
    let p_in : StandardHandle :=
      (⟨u, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨w, mem_closedBall_zero_iff.mpr hw_le1⟩)
    have hFin : F_in z = C_sh.disc.framing p_in := C_sh.disc.extMap_eq p_in
    rw [hFin, hCsh_col p_in (by change r_col ≤ ‖u‖; linarith)]
    have hSub_eq : (S.subStage hα₀abs hρ₀0 hρ₀32).baseMap (handleToEuc4 p_in) =
        S.baseMap (euc2ProdToEuc4 (u, normalStripBlendMap α₀ ρ₀ u w)) := rfl
    rw [hSub_eq, normalStripBlendMap_eq_affine (by linarith)]
    dsimp only [F_out, Function.comp_apply, G_out]
    rw [hsqu]
    unfold routeB_detourH
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    have ht_le : (‖u‖ - r₀) / (r₁ - r₀) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [routeB_detourV_eq_sub ht_le (sq_v v)]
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
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, routeB_softClamp ((1 / 4 : ℝ) • sq_v (euc4ToEuc2Prod z).2))) :=
      contDiff_euc2ProdToEuc4.comp (euc4FstCLM.contDiff.prodMk
        (routeB_softClamp_contDiff.comp ((hsqv_cd.comp euc4SndCLM.contDiff).const_smul (1 / 4 : ℝ))))
    exact C_sh.disc.contMDiff_extMap.comp hmap.contMDiff
  have hGout_in : ∀ z : Euc4, r_lo < ‖(euc4ToEuc2Prod z).1‖ → G_out z ∈ S.baseOpenDom := fun z hz => by
    have hsu := hsqu_bd (euc4ToEuc2Prod z).1 hz
    have hsv := hsqv_bd (euc4ToEuc2Prod z).2
    dsimp only [G_out, routeB_detourH]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact hAnn_dom _ _ hsu.1.le hsu.2 (hDetour_norm_sq _ _ hsv)
  have hGout_cd : ContDiffOn ℝ ∞ G_out {z : Euc4 | r_lo < ‖(euc4ToEuc2Prod z).1‖} := by
    have hinner : ContDiffOn ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4 (sq_u (euc4ToEuc2Prod z).1, sq_v (euc4ToEuc2Prod z).2))
        {z : Euc4 | r_lo < ‖(euc4ToEuc2Prod z).1‖} :=
      contDiff_euc2ProdToEuc4.comp_contDiffOn
        ((hsqu_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz).prodMk
          (hsqv_cd.comp euc4SndCLM.contDiff).contDiffOn)
    exact (routeB_detourH_props hr0_r1 hρ₀0 hρ₀1).1.comp hinner fun z hz => by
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
  -- Framing formulas on `StandardHandle`:
  have hfr_in_eq : ∀ p : StandardHandle, ‖(p.1 : Euc2)‖ < r_mid →
      extM (handleToEuc4 p) = C_sh.disc.framing (p.1, ⟨(1 / 4 : ℝ) • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩) := fun p hp => by
    have h1 : extM (handleToEuc4 p) = F_in (handleToEuc4 p) := (hext_ev_in _ (by simpa [handleToEuc4] using lt_trans hp hrmid_lt)).self_of_nhds
    rw [h1]; dsimp only [F_in]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hsqv_id p.2.1 (by linarith [mem_closedBall_zero_iff.mp p.2.2]),
      routeB_softClamp_eq_self (by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [mem_closedBall_zero_iff.mp p.2.2])]
    exact C_sh.disc.extMap_eq (p.1, ⟨(1 / 4 : ℝ) • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  have hfr_out_eq : ∀ p : StandardHandle, r_lo < ‖(p.1 : Euc2)‖ →
      extM (handleToEuc4 p) = S.baseMap (routeB_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p)) := fun p hp => by
    have h1 : extM (handleToEuc4 p) = F_out (handleToEuc4 p) := (hext_ev_out _ (by simpa [handleToEuc4] using hp)).self_of_nhds
    rw [h1]; dsimp only [F_out, Function.comp_apply, G_out]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hsqu_id p.1.1 hp (by linarith [mem_closedBall_zero_iff.mp p.1.2]),
      hsqv_id p.2.1 (by linarith [mem_closedBall_zero_iff.mp p.2.2])]
  let frC : C(StandardHandle, M) :=
    ⟨fun p => extM (handleToEuc4 p), hext_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  have hDetour_handle : ∀ p : StandardHandle, r_lo < ‖(p.1 : Euc2)‖ →
      ∃ q : StandardHandle, q.1 = p.1 ∧
        q.2.1 = routeB_detourV α₀ ρ₀ ((‖(p.1 : Euc2)‖ - r₀) / (r₁ - r₀)) p.2.1 ∧
        handleToEuc4 q = routeB_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p) ∧
        q ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun p hp => by
    let q : StandardHandle :=
      (p.1, ⟨routeB_detourV α₀ ρ₀ ((‖(p.1 : Euc2)‖ - r₀) / (r₁ - r₀)) p.2.1,
        mem_closedBall_zero_iff.mpr (routeB_detourV_norm_le_one hα₀0 hα₀200 hρ₀0 hρ₀1 _
          (mem_closedBall_zero_iff.mp p.2.2))⟩)
    exact ⟨q, rfl, rfl, by simp [q, handleToEuc4, routeB_detourH, euc4ToEuc2Prod_euc2ProdToEuc4],
      routeB_norm_ge_half_in_puncturedDiscBase S.genus_pos (by change (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖; linarith)⟩
  let disc : CInfFramedDisc b :=
    { framing := frC
      agrees_boundary := fun q => by
        have hq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        change extM (handleToEuc4 q.1) = b.map q
        rw [hfr_out_eq q.1 (by linarith)]
        have ht1 : 7 / 8 ≤ (‖(q.1.1 : Euc2)‖ - r₀) / (r₁ - r₀) := by
          rw [hq1, le_div_iff₀ (by linarith)]; linarith
        have hEqH : routeB_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 q.1) = handleToEuc4 q.1 := by
          unfold routeB_detourH; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [routeB_detourV_eq_id ht1]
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
          have h1 : x₁.1 = x₂.1 := congrArg Prod.fst hgEq
          have h2 : (1 / 4 : ℝ) • x₁.2.1 = (1 / 4 : ℝ) • x₂.2.1 := congrArg (fun a : StandardHandle => a.2.1) hgEq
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
          have hHinj := (routeB_detourH_props hr0_r1 hρ₀0 hρ₀1).2.1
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
            rw [hsqv_id _ hw2.2.le, routeB_softClamp_eq_self (by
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
          have hev_H : extM =ᶠ[𝓝 (handleToEuc4 p)] (S.baseMap ∘ routeB_detourH r₀ r₁ α₀ ρ₀) := by
            filter_upwards [hext_ev_out (handleToEuc4 p) (by simpa [handleToEuc4] using hp_lo),
              hO.mem_nhds ⟨by simpa [handleToEuc4] using hp_lo,
                by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.1.2) (by linarith),
                by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by linarith)⟩] with w hw1 hw2
            rw [hw1]; dsimp only [F_out, Function.comp_apply, G_out]
            rw [hsqu_id _ hw2.1 hw2.2.1.le, hsqv_id _ hw2.2.2.le, euc2ProdToEuc4_euc4ToEuc2Prod]
          have hHp_dom : routeB_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p) ∈ S.baseOpenDom := by
            obtain ⟨q, _, _, hqH, hqpb⟩ := hDetour_handle p hp_lo
            rw [← hqH]; exact S.base_subset_dom ⟨q, hqpb, rfl⟩
          have hev_ch : (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) =ᶠ[𝓝 (handleToEuc4 p)]
              ((chartAt Euc4 (S.baseMap (routeB_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p))) ∘ S.baseMap) ∘
                routeB_detourH r₀ r₁ α₀ ρ₀) := by
            have hval : extM (handleToEuc4 p) = S.baseMap (routeB_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p)) :=
              hev_H.self_of_nhds
            rw [hval]; exact hev_H.fun_comp (chartAt Euc4 _)
          change Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p))
          rw [hev_ch.fderiv_eq]
          have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
              (chartAt Euc4 (S.baseMap (routeB_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p))))
              (S.baseMap (routeB_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p))) :=
            (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := _)).contMDiffAt
              ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))
          have hd1 : DifferentiableAt ℝ
              (chartAt Euc4 (S.baseMap (routeB_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p))) ∘ S.baseMap)
              (routeB_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p)) :=
            ((hch_at.comp _ (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hHp_dom))).mdifferentiableAt (by simp)).differentiableAt
          have hOpenPos : IsOpen {w : Euc4 | 0 < ‖(euc4ToEuc2Prod w).1‖} :=
            isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
          have hd2 : DifferentiableAt ℝ (routeB_detourH r₀ r₁ α₀ ρ₀) (handleToEuc4 p) :=
            ((routeB_detourH_props hr0_r1 hρ₀0 hρ₀1).1.contDiffAt
              (hOpenPos.mem_nhds (by simpa [handleToEuc4] using lt_trans (by linarith : (0 : ℝ) < r_lo) hp_lo))).differentiableAt (by simp)
          rw [fderiv_comp (handleToEuc4 p) hd1 hd2]
          exact (S.bij_fderiv_baseMap _ hHp_dom).comp
            ((routeB_detourH_props hr0_r1 hρ₀0 hρ₀1).2.2 (handleToEuc4 p)
              (by simpa [handleToEuc4] using lt_trans (by linarith : (0 : ℝ) < r_lo) hp_lo)
              (by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by norm_num)))
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
        replace hEq := hEq.symm
        change extM (handleToEuc4 p) = b.map q at hEq
        by_cases hlt : ‖(p.1 : Euc2)‖ < r_mid
        · rw [hfr_in_eq p hlt] at hEq
          exact Set.disjoint_left.mp hCsh_open_b ⟨_, hp, rfl⟩ ⟨q, hEq.symm⟩
        · push Not at hlt
          rw [hfr_out_eq p (by linarith), ← S.agrees_b q] at hEq
          obtain ⟨q', hq'1, _, hq'H, hq'pb⟩ := hDetour_handle p (by linarith)
          rw [← hq'H] at hEq
          have hqb_pb : q.1 ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
            routeB_norm_ge_half_in_puncturedDiscBase S.genus_pos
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
    let hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
    rintro y ⟨p, rfl⟩
    set v_s : ClosedD2 := ⟨WithLp.toLp 2 ![ρ_s * p.2.1 0, Real.sin α + ρ_s * p.2.1 1],
      mem_closedBall_zero_iff.mpr (by
        have h1 := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32 (u := torusBaseE0)
          (mem_closedBall_zero_iff.mp p.2.2)
        simpa [normalStripBlendMap, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one] using h1)⟩
    have hv1_ne : v_s.1 1 ≠ 0 := by
      simp only [v_s, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact fplus_affine_y_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
    change extM (handleToEuc4 (p.1, v_s)) ∈ _
    by_cases hlt : ‖(p.1 : Euc2)‖ < r_mid
    · left; rw [hfr_in_eq (p.1, v_s) hlt]; exact mem_range_self _
    · push Not at hlt; right
      obtain ⟨q, hq1, hq2, hqH, _⟩ := hDetour_handle (p.1, v_s) (by linarith)
      refine ⟨q, by rw [hq1]; linarith, ?_, (hfr_out_eq (p.1, v_s) (by linarith)).trans (congrArg S.baseMap hqH.symm)⟩
      rw [hq2]
      exact routeB_detourV_ne_zero hα₀0 hα₀200 hρ₀0 hρ₀sin _ (mem_closedBall_zero_iff.mp v_s.2) hv1_ne

set_option maxHeartbeats 2800000 in
/-- **Stage-6 4-Band Detour Cap (`p1bStep3A_stage6_detourCap_coreSpec`, `d = 0`)**:
For ANY Stage-6 `r₆ : TowerStage .partiallyCapped`, `h₆` (with `∀ o, (h₆ o).support ⊆ r₆.support`),
open `U_box ⊆ W` containing `r₆.interiorSupport` and disjoint from `r₆.surface.attachingBoundary.support`,
and closed `K_caps` avoiding `Φ '' (r₆.support \ B₆)` with `w.im = 0` near `B₆`, produces
`RouteBFullCoreSpec (K := K) 0 (Tower.attach r₆ h₆) W U_box Φ K_caps`! -/
theorem p1bStep3A_stage6_detourCap_coreSpec
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped) (h₆ : r₆.Outlet → Tower)
    (hh₆_sub : ∀ o : r₆.Outlet, (h₆ o).support ⊆ r₆.support)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_int : r₆.interiorSupport ⊆ U_box)
    (hUbox_disj : Disjoint U_box r₆.surface.attachingBoundary.support)
    {K_caps : Set M} (hK_cl : IsClosed K_caps)
    (hK_rest : Disjoint (Φ '' (r₆.support \ ⋃ o : r₆.Outlet, (r₆.outletCircle o).support)) K_caps)
    (hK_real : ∀ (o : r₆.Outlet) (ρ : ℝ), 0 < ρ →
      ∃ V_o : Set complexTwoSpace, IsOpen V_o ∧
        (r₆.outletCircle o).support ⊆ V_o ∧
        ∀ y ∈ V_o, Φ y ∈ K_caps →
          ∃ s ∈ r₆.surface.sites.surface, ∃ t : ℝ,
            |t| < ρ ∧ y = r₆.surface.chart (s, (t : ℂ))) :
    RouteBFullCoreSpec (K := K) 0 (Tower.attach r₆ h₆) W U_box Φ K_caps := by
  classical
  have hT_supp_eq : (Tower.attach r₆ h₆).support = r₆.support := by
    apply Subset.antisymm
    · exact union_subset Subset.rfl (iUnion_subset hh₆_sub)
    · exact Tower.stage h₆
  let B₆ : Set complexTwoSpace := ⋃ o : r₆.Outlet, (r₆.outletCircle o).support
  have hr₆_surf_W : r₆.surface.image ⊆ W := (subset_union_left : r₆.surface.image ⊆ r₆.support).trans hr₆_W
  have hTubeOpen : ∀ (r_f : FramedSurface) (K_sf : Set r_f.sites.ambientSurface)
      (O_tgt : Set complexTwoSpace),
      r_f.image ⊆ W → IsCompact K_sf → K_sf ⊆ r_f.sites.surface → IsOpen O_tgt →
      r_f.chart '' (K_sf ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ O_tgt →
      ∃ ρ : ℝ, 0 < ρ ∧ r_f.chart '' (K_sf ×ˢ closedBall (0 : ℂ) ρ) ⊆ O_tgt := by
    intro r_f K_sf O_tgt hrfW hKc hKs hOo hSub
    obtain ⟨e_f, U_sf, _, _, ρ_f, _, _, he_f, hUsf_o, hsf_sub, hρf0, htf, _, _, _, _, _, _, _, _⟩ :=
      p1bStep3_oai_stage_openTube r_f hWo hrfW
    let S_o : Set (r_f.sites.ambientSurface × ℂ) :=
      (U_sf ×ˢ ball (0 : ℂ) ρ_f) ∩ e_f ⁻¹' O_tgt
    have hSo_o : IsOpen S_o :=
      (e_f.continuousOn.mono (htf.trans inter_subset_left)).isOpen_inter_preimage
        (hUsf_o.prod isOpen_ball) hOo
    have hSo_sub : K_sf ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆ S_o := by
      rintro ⟨s, w⟩ ⟨hs, hw⟩; have hw0 : w = 0 := hw; subst hw0
      refine ⟨⟨hsf_sub (hKs hs), mem_ball_self hρf0⟩, ?_⟩
      rw [mem_preimage, congrFun he_f]; exact hSub ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩
    obtain ⟨_, V_n, _, hVn_o, hK_U, h0_V, hUV⟩ :=
      generalized_tube_lemma hKc isCompact_singleton hSo_o hSo_sub
    obtain ⟨ρ₁, hρ₁0, hρ₁_sub⟩ := Metric.isOpen_iff.mp hVn_o (0 : ℂ) (h0_V rfl)
    refine ⟨ρ₁ / 2, half_pos hρ₁0, ?_⟩
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hmem : (s, w) ∈ S_o := hUV ⟨hK_U hs, hρ₁_sub (mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw]))⟩
    rw [← congrFun he_f]; exact hmem.2
  by_cases hne : r₆.surface.sites.sites.Nonempty
  · obtain ⟨η_s, hηs0, hηs_half, hηs_sites⟩ := p1bStep3_sites_exists_eta r₆.surface.sites
    refine ⟨η_s, hηs0, hηs_half.le, fun {η} hη0 hη_lt => ?_⟩
    have hη1 : η < 1 / 2 := hη_lt.trans hηs_half
    have hη_sites : ∀ p ∈ r₆.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
      fun p hp => by linarith [hηs_sites p hp]
    let _instF : Fintype r₆.surface.sites.sites := r₆.surface.sites.finite.fintype
    let _instO : Fintype r₆.Outlet := Fintype.ofFinite r₆.Outlet
    obtain ⟨ρ_surf, ρ_tube, hρsurf_pos, hρtube_pos, hSurf⟩ :=
      p1bStep3_oaiStage_to_smoothModelSurface r₆.surface hne hWo hΦ_cd hΦ_bij hΦ_inj hr₆_surf_W hW_K
        hη0 hη1 hη_sites
    obtain ⟨e_r, U_surf, _, _, ρ_tube0, _, _, he_eq, _, hsurf_sub, hρtube0_pos, htube0_sub,
      _, _, _, _, _, _, _, _⟩ := p1bStep3_oai_stage_openTube r₆.surface hWo hr₆_surf_W
    -- Real-normal neighborhoods `V_o` around `B₆`:
    choose V_o hVo_o hBout_Vo hVo_real using fun o : r₆.Outlet => hK_real o ρ_tube0 hρtube0_pos
    let V_B : Set complexTwoSpace := ⋃ o : r₆.Outlet, V_o o
    have hVB_o : IsOpen V_B := isOpen_iUnion hVo_o
    have hB₆_VB : B₆ ⊆ V_B := iUnion_mono hBout_Vo
    let W_noK : Set complexTwoSpace := W ∩ Φ ⁻¹' K_capsᶜ
    have hWnoK_o : IsOpen W_noK := hΦ_cd.continuousOn.isOpen_inter_preimage hWo hK_cl.isOpen_compl
    have hSurf_real_open : r₆.surface.image ⊆ V_B ∪ W_noK := fun y hy => by
      by_cases hv : y ∈ V_B
      · exact Or.inl hv
      · refine Or.inr ⟨hr₆_surf_W hy, fun hK => ?_⟩
        exact Set.disjoint_left.mp hK_rest ⟨y, ⟨Or.inl hy, fun hB => hv (hB₆_VB hB)⟩, rfl⟩ hK
    have hatt_WnoK : r₆.surface.attachingBoundary.support ⊆ W_noK := fun y hy =>
      ⟨hr₆_surf_W (r₆.surface.attachingBoundary_subset_image hy), fun hK =>
        Set.disjoint_left.mp hK_rest ⟨y, ⟨Or.inl (r₆.surface.attachingBoundary_subset_image hy), fun hB => by
          rcases mem_iUnion.mp hB with ⟨o, ho⟩
          exact (r₆.surface.outgoingBoundary_subset_interior o.1 ho).2 hy⟩, rfl⟩ hK⟩
    -- Compact inner core `K_s` of `r₆.surface` inside `U_box`:
    obtain ⟨hKs_cpt, hKs_sub, hKs_disj_att⟩ :=
      p1bStep3_oai_surface_innerCore_compact r₆.surface hη0 hη1 hη_sites
    let K_s : Set r₆.surface.sites.ambientSurface :=
      r₆.surface.sites.planeInclusion '' (r₆.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ r₆.surface.sites.sites, r₆.surface.sites.torusInclusion p '' puncturedTorus
    have hKs_img_U : r₆.surface.chart '' (K_s ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ U_box := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact hUbox_int (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩, fun ha =>
        Set.disjoint_left.mp hKs_disj_att ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩ ha⟩)
    -- `.first` caps `r₆.cap p`:
    have hCap_U : ∀ p : r₆.surface.sites.sites, (r₆.cap p.1).image ⊆ U_box := fun p =>
      (r₆.caps rfl p.2).trans hUbox_int
    have hCap_W : ∀ p : r₆.surface.sites.sites, (r₆.cap p.1).image ⊆ W := fun p =>
      (hCap_U p).trans hUbox_W
    have hCap_WnoK : ∀ p : r₆.surface.sites.sites, (r₆.cap p.1).image ⊆ W_noK := fun p y hy => by
      refine ⟨hCap_W p hy, fun hK => ?_⟩
      refine Set.disjoint_left.mp hK_rest ⟨y, ⟨r₆.nostrict (r₆.caps rfl p.2 hy), fun hB => ?_⟩, rfl⟩ hK
      rcases mem_iUnion.mp hB with ⟨o, ho⟩
      have hho_surf : y ∈ r₆.surface.image := (r₆.surface.outgoingBoundary_subset_interior o.1 ho).1
      by_cases hcb : y ∈ (r₆.cap p.1).attachingBoundary.support
      · rw [(r₆.boundaryMatches rfl p).framedCircle_image_eq] at hcb
        have hpne : (p, TorusFactor.first) ≠ o.1 := fun h => by
          have := congrArg Prod.snd h; rw [o.2] at this; exact TorusFactor.noConfusion this
        exact Set.disjoint_left.mp (r₆.surface.outgoingBoundary_disjoint hpne) hcb ho
      · exact Set.disjoint_left.mp (r₆.disjointFromSurface rfl p.1 p.2) hho_surf ⟨hy, hcb⟩
    -- Boundary germ parameters for `.first` caps:
    obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
    choose δ_g hδg_pos hδg_eq using fun p : r₆.surface.sites.sites =>
      p1bStep3_sameBoundaryGerm_polar_eq (r₆.boundaryMatches rfl p)
    choose δ_z hδz_pos _ hδz_eq using fun p : r₆.surface.sites.sites =>
      fplus_sameBoundaryGerm_zero_eq (r₆.boundaryMatches rfl p)
    let S_eta : Finset ℝ :=
      {1 / 4, ρ_tube0 / 2, ρ_tube / 2} ∪
        (Finset.univ.image fun p : r₆.surface.sites.sites => min (δ_g p / 2) (δ_z p / 2))
    have hSeta_ne : S_eta.Nonempty := Finset.union_nonempty.mpr (Or.inl (Finset.insert_nonempty _ _))
    let η_cap : ℝ := S_eta.min' hSeta_ne
    have hηcap0 : 0 < η_cap := by
      dsimp only [η_cap]; rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_insert.mp hx1 with rfl | hx1'; · norm_num
        rcases Finset.mem_insert.mp hx1' with rfl | hx1''; · positivity
        rw [Finset.mem_singleton.mp hx1'']; positivity
      · rcases Finset.mem_image.mp hx2 with ⟨p, -, rfl⟩; exact lt_min (by positivity) (by positivity)
    have hηcap_half : η_cap < 1 / 2 := by
      have : η_cap ≤ 1 / 4 := Finset.min'_le S_eta _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      linarith
    have hηcap_t0 : η_cap ≤ ρ_tube0 / 2 :=
      Finset.min'_le S_eta _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hηcap_t : η_cap ≤ ρ_tube / 2 :=
      Finset.min'_le S_eta _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    have hηcap_dg : ∀ p : r₆.surface.sites.sites, η_cap < δ_g p := fun p => by
      have h1 : η_cap ≤ min (δ_g p / 2) (δ_z p / 2) :=
        Finset.min'_le S_eta _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩))
      linarith [h1.trans (min_le_left _ _), hδg_pos p]
    have hηcap_dz : ∀ p : r₆.surface.sites.sites, η_cap < δ_z p := fun p => by
      have h1 : η_cap ≤ min (δ_g p / 2) (δ_z p / 2) :=
        Finset.min'_le S_eta _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩))
      linarith [h1.trans (min_le_right _ _), hδz_pos p]
    -- Lift specs for each `.first` cap `r₆.cap p`:
    choose ρ_cap _ hρcap_pos _ _ hCapLift using fun p : r₆.surface.sites.sites =>
      routeB_noSites_cap_lift (K := K) (r₆.cap p.1) (r₆.capsHaveNoSites rfl p.1 p.2)
        hWo hΦ_cd hΦ_bij hΦ_inj (hCap_W p) hW_K hηcap0 hηcap_half
    -- Compact inner part `K_cap_in p` of each `.first` cap (`‖z‖ ≤ 1 - η_cap / 16`):
    let K_cap_in (p : r₆.surface.sites.sites) : Set complexTwoSpace :=
      (r₆.cap p.1).attachingBoundary.chart '' (closedBall (0 : ℂ) (1 - η_cap / 16) ×ˢ ({(0 : ℂ)} : Set ℂ))
    have hKcapIn_sub_int : ∀ p, K_cap_in p ⊆ (r₆.cap p.1).interiorImage := fun p => by
      rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hns := surface_of_no_sites (r₆.capsHaveNoSites rfl p.1 p.2)
      have hz_lt1 : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
      have hz_pd : z ∈ (r₆.cap p.1).sites.puncturedDisk := hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr hz_lt1.le
      refine ⟨⟨(r₆.cap p.1).sites.planeInclusion z, (r₆.cap p.1).sites.plane_mem_surface hz_pd, rfl⟩, ?_⟩
      rintro ⟨⟨u, v⟩, huv, hEq⟩
      obtain ⟨hu1, hv0⟩ := attachingCircle_iff.mp huv; subst hv0
      have hu_pd : u ∈ (r₆.cap p.1).sites.puncturedDisk := hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr hu1.le
      have hpl := (r₆.cap p.1).embeddingOn_parametrization.injOn
        ((r₆.cap p.1).sites.plane_mem_surface hu_pd) ((r₆.cap p.1).sites.plane_mem_surface hz_pd) hEq
      have hzu := (r₆.cap p.1).sites.diffeoOn_planeInclusion.injOn
        ((r₆.cap p.1).sites.puncturedDisk_subset_chart hu_pd)
        ((r₆.cap p.1).sites.puncturedDisk_subset_chart hz_pd) hpl
      rw [← hzu] at hz_lt1; linarith
    have hKcapIn_cpt : ∀ p, IsCompact (K_cap_in p) := fun p => by
      have hns := surface_of_no_sites (r₆.capsHaveNoSites rfl p.1 p.2)
      have hsub : closedBall (0 : ℂ) (1 - η_cap / 16) ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆ zeroSlice (r₆.cap p.1).sites.puncturedDisk := by
        rintro ⟨z, w⟩ ⟨hz, hw⟩
        exact ⟨hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith)), hw⟩
      have hcd : ContinuousOn (r₆.cap p.1).attachingBoundary.chart (zeroSlice (r₆.cap p.1).sites.puncturedDisk) :=
        ((r₆.cap p.1).sites.thickenedBase_diffeoOn.join (r₆.cap p.1).diffeoOn (r₆.cap p.1).sites.thickenedBase_maps).cont
      exact ((isCompact_closedBall (0 : ℂ) (1 - η_cap / 16)).prod isCompact_singleton).image_of_continuousOn
        (hcd.mono hsub)
    -- Open room `U_in_6` with `K_body := closure U_in_6 ⊆ U_box`:
    let K_core0 : Set complexTwoSpace :=
      r₆.surface.chart '' (K_s ×ˢ ({(0 : ℂ)} : Set ℂ)) ∪ ⋃ p : r₆.surface.sites.sites, (r₆.cap p.1).image
    have hKcore0_cpt : IsCompact K_core0 :=
      ((hKs_cpt.prod isCompact_singleton).image_of_continuousOn
        (r₆.surface.diffeoOn.cont.mono fun x hx => ⟨hKs_sub hx.1, hx.2⟩)).union
        (isCompact_iUnion fun p => (r₆.cap p.1).isCompact_image)
    obtain ⟨U_in_6, hUin6_o, hKcore0_Uin, hUin6_cl_cpt, hUin6_cl_sub⟩ :=
      p1bStep3_compact_sub_open_closure hKcore0_cpt hUbox_o (union_subset hKs_img_U (iUnion_subset hCap_U))
    let K_body : Set complexTwoSpace := closure U_in_6
    -- Margin 1: `r₆.surface` tube on `K_s` stays in `U_in_6`:
    obtain ⟨ρ_KsU, hρKsU0, hKsU_sub⟩ := hTubeOpen r₆.surface K_s U_in_6 hr₆_surf_W hKs_cpt hKs_sub hUin6_o
      (subset_union_left.trans hKcore0_Uin)
    -- Margin 2: `r₆.surface` tube on `r₆.surface.sites.surface` stays in `(V_B ∪ W_noK) \ ⋃ p, K_cap_in p`:
    let O_surf_clean : Set complexTwoSpace := (V_B ∪ W_noK) ∩ (⋃ p : r₆.surface.sites.sites, K_cap_in p)ᶜ
    have hOsurf_o : IsOpen O_surf_clean :=
      (hVB_o.union hWnoK_o).inter (isCompact_iUnion hKcapIn_cpt).isClosed.isOpen_compl
    have hOsurf_sub : r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ O_surf_clean := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have him : r₆.surface.chart (s, 0) ∈ r₆.surface.image := ⟨s, hs, rfl⟩
      refine ⟨hSurf_real_open him, fun hmem => ?_⟩
      rcases mem_iUnion.mp hmem with ⟨p, hp⟩
      exact Set.disjoint_left.mp (r₆.disjointFromSurface rfl p.1 p.2) him (hKcapIn_sub_int p hp)
    obtain ⟨ρ_surfCl, hρsurfCl0, hSurfCl_sub⟩ := hTubeOpen r₆.surface r₆.surface.sites.surface O_surf_clean
      hr₆_surf_W r₆.surface.sites.isCompact_surface Subset.rfl hOsurf_o hOsurf_sub
    -- Margin 3: `r₆.surface` outer collar around `attachingBoundary.support` stays in `W_noK`:
    obtain ⟨δ_att, hδatt_pos, hδatt_sub⟩ :=
      p1bStep3_polarCollar_mem_open_of_support_sub (g := r₆.surface.attachingBoundary) hWnoK_o hatt_WnoK
    -- Margin 4: each `.first` cap `r₆.cap p` tube stays in `U_in_6 ∩ W_noK \ ⋃ q ≠ p, (r₆.cap q).image`,
    -- AND its `‖z‖ ≤ 1 - η_cap / 8` inner tube avoids `r₆.surface.image` AND stays disjoint from `r₆.surface` tube!
    have hCapMargin : ∀ p : r₆.surface.sites.sites,
        ∃ ρ_m : ℝ, 0 < ρ_m ∧
          (r₆.cap p.1).chart '' ((r₆.cap p.1).sites.surface ×ˢ closedBall (0 : ℂ) ρ_m) ⊆
            U_in_6 ∩ W_noK ∩ (⋃ q : {q : r₆.surface.sites.sites // q ≠ p}, (r₆.cap q.1.1).image)ᶜ ∧
          Disjoint
            ((r₆.cap p.1).attachingBoundary.chart '' (closedBall (0 : ℂ) (1 - η_cap / 8) ×ˢ closedBall (0 : ℂ) ρ_m))
            (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) ρ_m)) := by
      intro p
      let O_c : Set complexTwoSpace :=
        U_in_6 ∩ W_noK ∩ (⋃ q : {q : r₆.surface.sites.sites // q ≠ p}, (r₆.cap q.1.1).image)ᶜ
      have hOc_o : IsOpen O_c :=
        (hUin6_o.inter hWnoK_o).inter (isCompact_iUnion fun q => (r₆.cap q.1.1).isCompact_image).isClosed.isOpen_compl
      have hOc_sub : (r₆.cap p.1).chart '' ((r₆.cap p.1).sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ O_c := by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        have him : (r₆.cap p.1).chart (s, 0) ∈ (r₆.cap p.1).image := ⟨s, hs, rfl⟩
        refine ⟨⟨hKcore0_Uin (Or.inr (mem_iUnion.mpr ⟨p, him⟩)), hCap_WnoK p him⟩, fun hq => ?_⟩
        rcases mem_iUnion.mp hq with ⟨⟨q, hne_q⟩, hqim⟩
        by_cases hpb : (r₆.cap p.1).chart (s, 0) ∈ (r₆.cap p.1).attachingBoundary.support
        · have hps : (r₆.cap p.1).chart (s, 0) ∈ r₆.surface.image := (r₆.caps_attach rfl p.2 hpb).1
          by_cases hqb : (r₆.cap p.1).chart (s, 0) ∈ (r₆.cap q.1).attachingBoundary.support
          · rw [(r₆.boundaryMatches rfl p).framedCircle_image_eq] at hpb
            rw [(r₆.boundaryMatches rfl q).framedCircle_image_eq] at hqb
            exact Set.disjoint_left.mp
              (r₆.surface.outgoingBoundary_disjoint (show (p, TorusFactor.first) ≠ (q, TorusFactor.first) from
                fun h => hne_q (congrArg Prod.fst h).symm)) hpb hqb
          · exact Set.disjoint_left.mp (r₆.disjointFromSurface rfl q.1 q.2) hps ⟨hqim, hqb⟩
        · by_cases hqb : (r₆.cap p.1).chart (s, 0) ∈ (r₆.cap q.1).attachingBoundary.support
          · exact Set.disjoint_left.mp (r₆.disjointFromSurface rfl p.1 p.2) (r₆.caps_attach rfl q.2 hqb).1 ⟨him, hpb⟩
          · exact Set.disjoint_left.mp (r₆.disjointCaps rfl p.2 q.2 (fun h => hne_q (Subtype.ext h.symm)))
              ⟨him, hpb⟩ ⟨hqim, hqb⟩
      obtain ⟨ρ₁, hρ₁0, hρ₁_sub⟩ := hTubeOpen (r₆.cap p.1) (r₆.cap p.1).sites.surface O_c
        (hCap_W p) (r₆.cap p.1).sites.isCompact_surface Subset.rfl hOc_o hOc_sub
      -- Separate compact inner part `‖z‖ ≤ 1 - η_cap / 8` from `r₆.surface.image` by disjoint open sets `O_in, O_s`:
      have hns := surface_of_no_sites (r₆.capsHaveNoSites rfl p.1 p.2)
      let K_p8 : Set (r₆.cap p.1).sites.ambientSurface :=
        (r₆.cap p.1).sites.planeInclusion '' closedBall (0 : ℂ) (1 - η_cap / 8)
      have hKp8_sub_s : K_p8 ⊆ (r₆.cap p.1).sites.surface := by
        rintro _ ⟨z, hz, rfl⟩
        exact (r₆.cap p.1).sites.plane_mem_surface (hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith)))
      have hKp8_cpt : IsCompact K_p8 :=
        (isCompact_closedBall (0 : ℂ) (1 - η_cap / 8)).image_of_continuousOn
          ((r₆.cap p.1).sites.diffeoOn_planeInclusion.cont.mono fun z hz =>
            (r₆.cap p.1).sites.puncturedDisk_subset_chart (hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith))))
      let K_p8_img : Set complexTwoSpace := (r₆.cap p.1).chart '' (K_p8 ×ˢ ({(0 : ℂ)} : Set ℂ))
      have hKp8_img_sub : K_p8_img ⊆ K_cap_in p := by
        rintro _ ⟨⟨_, w⟩, ⟨⟨z, hz, rfl⟩, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        exact ⟨(z, 0), ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith)), rfl⟩, rfl⟩
      have hKp8_img_cpt : IsCompact K_p8_img :=
        (hKp8_cpt.prod isCompact_singleton).image_of_continuousOn
          ((r₆.cap p.1).diffeoOn.cont.mono fun x hx => ⟨hKp8_sub_s hx.1, hx.2⟩)
      have hDisj_ps : Disjoint K_p8_img r₆.surface.image :=
        (r₆.disjointFromSurface rfl p.1 p.2).symm.mono_left (hKp8_img_sub.trans (hKcapIn_sub_int p))
      obtain ⟨O_in, O_s, hOin_o, hOs_o, hKp8_Oin, hSurf_Os, hDisj_O⟩ :=
        separated_by_open_of_isCompact hKp8_img_cpt r₆.surface.isCompact_image hDisj_ps
      obtain ⟨ρ₂, hρ₂0, hρ₂_sub⟩ := hTubeOpen (r₆.cap p.1) K_p8 O_in (hCap_W p) hKp8_cpt hKp8_sub_s hOin_o hKp8_Oin
      obtain ⟨ρ₃, hρ₃0, hρ₃_sub⟩ := hTubeOpen r₆.surface r₆.surface.sites.surface O_s
        hr₆_surf_W r₆.surface.sites.isCompact_surface Subset.rfl hOs_o
        (by rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0; exact hSurf_Os ⟨s, hs, rfl⟩)
      let ρ_m : ℝ := min ρ₁ (min ρ₂ ρ₃)
      refine ⟨ρ_m, lt_min hρ₁0 (lt_min hρ₂0 hρ₃0), ?_, ?_⟩
      · exact (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (min_le_left _ _)))).trans hρ₁_sub
      · refine hDisj_O.mono ?_ ((image_mono (Set.prod_mono Subset.rfl
          (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _))))).trans hρ₃_sub)
        rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
        exact hρ₂_sub ⟨((r₆.cap p.1).sites.planeInclusion z, w),
          ⟨⟨z, hz, rfl⟩, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩, rfl⟩
    choose ρ_cm hρcm_pos hCapM_sub hCapM_disj using hCapMargin
    -- Combine all upper bounds on `ρ_base` into a single `ρ_max > 0`:
    let S_rho : Finset ℝ :=
      {ρ_surf, ρ_tube / 4, ρ_tube0 / 4, η / 4, ρ_KsU / 4, ρ_surfCl / 4, δ_att / 2,
        δ_pt / 2, 1 / (2 * Real.pi), (1 - η_cap / 8) * 2} ∪
      (Finset.univ.image fun p : r₆.surface.sites.sites => min (4 * ρ_cap p) (min (4 * δ_g p) (ρ_cm p / 4)))
    have hSrho_ne : S_rho.Nonempty := Finset.union_nonempty.mpr (Or.inl (Finset.insert_nonempty _ _))
    let ρ_max : ℝ := S_rho.min' hSrho_ne
    have hρmax_pos : 0 < ρ_max := by
      dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hρsurf_pos | positivity | linarith
      · rcases Finset.mem_image.mp hx2 with ⟨p, -, rfl⟩
        exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hρ_le : ∀ x ∈ S_rho, ρ_max ≤ x := fun x hx => Finset.min'_le S_rho x hx
    refine ⟨ρ_max, K_body, hρmax_pos, hUin6_cl_cpt, hUin6_cl_sub, ?_⟩
    intro ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn hsgn hb_eq
    have hρ_surf : ρ_base < ρ_surf := hρ_lt.trans_le (hρ_le _ (by simp [S_rho]))
    have hρ_t : 4 * ρ_base < ρ_tube := by have := hρ_lt.trans_le (hρ_le _ (by simp [S_rho])); linarith
    have hρ_t0 : 4 * ρ_base < ρ_tube0 := by have := hρ_lt.trans_le (hρ_le _ (by simp [S_rho])); linarith
    have hρ_eta : 4 * ρ_base < η := by have := hρ_lt.trans_le (hρ_le _ (by simp [S_rho])); linarith
    have hρ_KsU : 4 * ρ_base < ρ_KsU := by have := hρ_lt.trans_le (hρ_le _ (by simp [S_rho])); linarith
    have hρ_sCl : 4 * ρ_base < ρ_surfCl := by have := hρ_lt.trans_le (hρ_le _ (by simp [S_rho])); linarith
    have hρ_datt : 2 * ρ_base < δ_att := by have := hρ_lt.trans_le (hρ_le _ (by simp [S_rho])); linarith
    have hρ_dpt : 2 * ρ_base < δ_pt := by have := hρ_lt.trans_le (hρ_le _ (by simp [S_rho])); linarith
    have hρ_pi : ρ_base < 1 / (2 * Real.pi) := hρ_lt.trans_le (hρ_le _ (by simp [S_rho]))
    have hρ_rad_cap : ρ_base / 8 < (1 - η_cap / 8) / 2 := by
      have := hρ_lt.trans_le (hρ_le _ (by simp [S_rho])); linarith
    have hρ_p : ∀ p : r₆.surface.sites.sites, ρ_base / 8 < ρ_cap p ∧ ρ_base / 8 < δ_g p ∧ 2 * ρ_base < ρ_cm p := fun p => by
      have hm := hρ_lt.trans_le (hρ_le _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)))
      have h1 : ρ_base < 4 * ρ_cap p := hm.trans_le (min_le_left _ _)
      have h2 : ρ_base < 4 * δ_g p := hm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h3 : ρ_base < ρ_cm p / 4 := hm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact ⟨by linarith, by linarith, by linarith⟩
    -- Build Stage-6 surface `S₆`:
    obtain ⟨e, S₆, hG, hS₆_W, hS₆_tube, hS₆_split, _, hS₆_tor_norm, hS₆_bdy, hS₆_tor, ⟨η_col, hηcol0, hηcol_le, hS₆_col⟩, hS₆_base⟩ :=
      hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
    let ρ_tor : ℝ := ρ_base / 8
    let lam_tor : ℝ := 2 * Real.pi * ρ_tor
    have hρtor0 : 0 < ρ_tor := by positivity
    have hlam0 : 0 < lam_tor := by positivity
    have hlam1 : lam_tor ≤ 1 := by
      dsimp only [lam_tor, ρ_tor]
      have h1 : 2 * Real.pi * (ρ_base / 8) < 2 * Real.pi * (1 / (2 * Real.pi) / 8) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      have h2 : 2 * Real.pi * (1 / (2 * Real.pi) / 8) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
      linarith
    -- Build twist `TW_c` for the `.first` caps:
    obtain ⟨hH_cd, hH_deriv, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
    let TW_c : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_cap (p1bStep3_pinchBridgeLift lam_tor)
    obtain ⟨hTWc_cd, hTWc_bij, hTWc_inj, hTWc_norm, hTWc_snd, hTWc_id⟩ :=
      p1bStep3_collarTwistEuc4_props hηcap0 hηcap_half hH_cd hH_deriv hH_per
    -- Lift each `.first` cap `r₆.cap (e j).1` to `C_A j : SmoothCap4D (S₆.toThickened.basisA j)`:
    have hCA_each : ∀ j : Fin S₆.toThickened.genus,
        let j0 : Fin (Fintype.card r₆.surface.sites.sites) := j.cast hG
        ∃ C_j : SmoothCap4D (S₆.toThickened.basisA j),
          Set.range C_j.disc.framing ⊆
            Φ '' ((r₆.cap (e j0).1).chart '' ((r₆.cap (e j0).1).sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_tor))) ∧
          (∀ p : StandardHandle,
            C_j.disc.framing p = Φ ((r₆.cap (e j0).1).attachingBoundary.chart
              (p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p))))) ∧
          Disjoint (C_j.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S₆.toThickened.thickening ∧
          (∀ {α ρ_s : ℝ} (_hα0 : 0 < |α|) (hα16 : |α| ≤ 1 / 16)
            (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin α| / 4),
            let hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
            Disjoint (Set.range (C_j.subCap hα16 hρs0 hρ32).disc.framing) (Φ '' r₆.support ∪ K_caps)) := by
      intro j j0
      have hj_eq : j = j0.cast hG.symm := by ext; rfl
      have hbA_eq : ∀ p : attachingRegion,
          (S₆.toThickened.basisA j).map p =
            Φ ((r₆.cap (e j0).1).attachingBoundary.chart
              (p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p.1)))) := fun p => by
        rw [hj_eq, (hS₆_bdy j0 η_cap hηcap0 p).1]
        have htw_s : TW_c (handleToEuc4 p.1) =
            euc2ProdToEuc4 ((unitCircleEquivBoundaryS1_A9 (p1bStep3_pinchBridgeCircle lam_tor
              (unitCircleEquivBoundaryS1_A9.symm ⟨p.1.1.1, p.2⟩))).1, p.1.2.1) := by
          dsimp only [TW_c]
          exact p1bStep3_collarTwistEuc4_at_sphere hηcap0 hηcap_half hH_per p
        rw [htw_s]
        have hgm := hδg_eq (e j0) hηcap0 (hηcap_dg (e j0)) hρtor0 (hρ_p (e j0)).2.1 hsgn
          hTWc_norm hTWc_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
        rw [htw_s] at hgm
        exact congrArg Φ hgm.symm
      obtain ⟨C_j, _, _, hCj_tube, hCj_fr, hCj_avoid_self⟩ :=
        hCapLift (e j0) ρ_tor hρtor0 (hρ_p (e j0)).1 hTWc_cd hTWc_bij hTWc_inj hTWc_norm hTWc_snd hTWc_id hsgn hbA_eq
      have hCj_disj_S₆ : Disjoint (C_j.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          S₆.toThickened.thickening := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hyS
        have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        rw [hCj_fr p] at hyS
        by_cases hge : 1 - η_cap / 8 ≤ ‖(p.1 : Euc2)‖
        · set w_pol := p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p))
          have hgm := hδg_eq (e j0) hηcap0 (hηcap_dg (e j0)) hρtor0 (hρ_p (e j0)).2.1 hsgn
            hTWc_norm hTWc_snd p hge
          set u_t := (euc4ToEuc2Prod (TW_c (handleToEuc4 p))).1
          set v_t := (euc4ToEuc2Prod (TW_c (handleToEuc4 p))).2
          have hu_lo : 1 - η_cap / 8 ≤ ‖u_t‖ := by dsimp [u_t]; rw [hTWc_norm]; simpa [handleToEuc4] using hge
          have hu_le : ‖u_t‖ ≤ 1 := by dsimp [u_t]; rw [hTWc_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
          have hv0 : |v_t 0| ≤ 3 / 2 := by
            dsimp [v_t]; rw [hTWc_snd]
            have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
            simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
          have hv1 : |v_t 1| ≤ 3 / 2 := by
            dsimp [v_t]; rw [hTWc_snd]
            have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
            simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
          have hw_eq : w_pol = p1bStep3_polarCollarMap η_cap ρ_tor sgn (euc2ProdToEuc4 (u_t, v_t)) := by
            simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
          have hout := p1bStep3_polarCollarMap_outlet_props hηcap0 (by linarith) hρtor0 hsgn
            hρ_rad_cap hu_lo hu_le hv0 hv1 .first
          have hgt_tor : ρ_tor < ‖(TorusFactor.first.outletCoordinates w_pol).2‖ := by
            rw [hw_eq]
            exact p1bStep3_polarCollarMap_exit_norm_gt hηcap0 (by linarith) hρtor0 hsgn
              hρ_rad_cap hu_lo (by dsimp [u_t]; rw [hTWc_norm]; simpa [handleToEuc4] using hplt) hv1 .first
          have ht_pt : (TorusFactor.first.outletCoordinates w_pol).1 ∈ puncturedTorus := by
            rw [hw_eq]; exact hδpt .first _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith))
          have hw_lt_tube : ‖(TorusFactor.first.outletCoordinates w_pol).2‖ < ρ_tube := by
            rw [hw_eq]; linarith [hout.2.2.1, hηcap_t, hρ_t]
          rw [hgm] at hyS
          have hle_tor := hS₆_tor_norm j0 _ _ ht_pt hyS hw_lt_tube
          linarith
        · push Not at hge
          have hbd := p1bStep3_polarCollarMap_handle_bounds hηcap0 hηcap_half hρtor0 hsgn (by linarith)
            (u := (euc4ToEuc2Prod (TW_c (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW_c (handleToEuc4 p))).2)
            (by rw [hTWc_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
            (by rw [hTWc_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
          rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
          have hpc1_le : ‖(p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p))).1‖ ≤ 1 - η_cap / 8 := by
            have h1 := hbd.1; rw [hTWc_norm] at h1; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1; linarith
          rcases hS₆_tube hyS with ⟨z_s, hz_s, hEq⟩
          have hz1_W : (r₆.cap (e j0).1).attachingBoundary.chart
              (p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p))) ∈ W := by
            rcases hCj_tube (hCj_fr p ▸ mem_range_self p) with ⟨z', hz', hE'⟩
            have hcm := (hCapM_sub (e j0)) ((image_mono (Set.prod_mono Subset.rfl
              (closedBall_subset_closedBall (by dsimp [ρ_tor]; linarith [(hρ_p (e j0)).2.2])))) hz')
            have hW' : z' ∈ W := hcm.1.2.1
            have hW1 : (r₆.cap (e j0).1).attachingBoundary.chart
                (p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p))) ∈ W := by
              -- Direct from `hCapLift` tube containment:
              have hsub1 : (r₆.cap (e j0).1).attachingBoundary.chart
                  (p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p))) ∈
                  (r₆.cap (e j0).1).chart '' ((r₆.cap (e j0).1).sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_tor)) := by
                have hns := surface_of_no_sites (r₆.capsHaveNoSites rfl (e j0).1 (e j0).2)
                exact ⟨((r₆.cap (e j0).1).sites.planeInclusion _, _),
                  ⟨(r₆.cap (e j0).1).sites.plane_mem_surface (hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr (by linarith)),
                   mem_closedBall_zero_iff.mpr hbd.2.1⟩, rfl⟩
              exact ((hCapM_sub (e j0)) ((image_mono (Set.prod_mono Subset.rfl
                (closedBall_subset_closedBall (by dsimp [ρ_tor]; linarith [(hρ_p (e j0)).2.2])))) hsub1)).1.2.1
            exact hW1
          have hz2_W : z_s ∈ W := by
            rcases hz_s with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
            exact (htube0_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw, hρ_t0])⟩).2
          have hEqz := hΦ_inj hz1_W hz2_W hEq.symm
          have hm1 : (r₆.cap (e j0).1).attachingBoundary.chart
              (p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p))) ∈
              (r₆.cap (e j0).1).attachingBoundary.chart '' (closedBall (0 : ℂ) (1 - η_cap / 8) ×ˢ closedBall (0 : ℂ) (ρ_cm (e j0))) :=
            ⟨_, ⟨mem_closedBall_zero_iff.mpr hpc1_le,
              mem_closedBall_zero_iff.mpr (by linarith [hbd.2.1, (hρ_p (e j0)).2.2])⟩, rfl⟩
          have hm2 : z_s ∈ r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (ρ_cm (e j0))) :=
            (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (hρ_p (e j0)).2.2.le))) hz_s
          exact Set.disjoint_left.mp (hCapM_disj (e j0)) hm1 (hEqz ▸ hm2)
      refine ⟨C_j, hCj_tube, hCj_fr, hCj_disj_S₆, ?_⟩
      intro α ρ_s hα0 hα16 hρs0 hρs
      let hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
      rw [Set.disjoint_left]; rintro y hyC hyBad
      have hyC_tube : y ∈ Φ '' ((r₆.cap (e j0).1).chart '' ((r₆.cap (e j0).1).sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_tor))) :=
        hCj_tube ((C_j.subCap_range_subset hα16 hρs0 hρ32) hyC)
      rcases hyC_tube with ⟨z_c, hz_c, rfl⟩
      have hzc_M := hCapM_sub (e j0) ((image_mono (Set.prod_mono Subset.rfl
        (closedBall_subset_closedBall (by dsimp [ρ_tor]; linarith [(hρ_p (e j0)).2.2])))) hz_c)
      rcases hyBad with ⟨z_b, hz_b, hEq_b⟩ | hK_y
      · have hz_eq : z_c = z_b := hΦ_inj hzc_M.1.2.1 (hr₆_W hz_b) hEq_b.symm
        subst hz_eq
        rcases hz_b with hSurf | ⟨_, hCaps⟩
        · -- `z_c ∈ r₆.surface.image`: split `p` at `1 - η_cap / 8`!
          rcases hyC with ⟨p, hpeq⟩
          set p' : StandardHandle := (p.1, ⟨WithLp.toLp 2 ![ρ_s * p.2.1 0, Real.sin α + ρ_s * p.2.1 1],
            mem_closedBall_zero_iff.mpr (by
              have h1 := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32 (u := torusBaseE0)
                (mem_closedBall_zero_iff.mp p.2.2)
              simpa [normalStripBlendMap, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one] using h1)⟩)
          change C_j.disc.framing p' = Φ z_c at hpeq
          rw [hCj_fr p'] at hpeq
          set w_pol := p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p'))
          have hw_bd := p1bStep3_polarCollarMap_handle_bounds hηcap0 hηcap_half hρtor0 hsgn (by linarith)
            (u := (euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).1) (v := (euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).2)
            (by rw [hTWc_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p'.1.2)
            (by rw [hTWc_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p'.2.2)
          rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hw_bd
          have hzc_eq : (r₆.cap (e j0).1).attachingBoundary.chart w_pol = z_c := by
            have hns := surface_of_no_sites (r₆.capsHaveNoSites rfl (e j0).1 (e j0).2)
            have hw_W : (r₆.cap (e j0).1).attachingBoundary.chart w_pol ∈ W := by
              have hsub : (r₆.cap (e j0).1).attachingBoundary.chart w_pol ∈
                  (r₆.cap (e j0).1).chart '' ((r₆.cap (e j0).1).sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_tor)) :=
                ⟨((r₆.cap (e j0).1).sites.planeInclusion w_pol.1, w_pol.2),
                  ⟨(r₆.cap (e j0).1).sites.plane_mem_surface (hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr
                    (by have := hw_bd.1; rw [hTWc_norm] at this; simpa [w_pol, handleToEuc4] using this.trans (mem_closedBall_zero_iff.mp p'.1.2))),
                   mem_closedBall_zero_iff.mpr hw_bd.2.1⟩, rfl⟩
              exact ((hCapM_sub (e j0)) ((image_mono (Set.prod_mono Subset.rfl
                (closedBall_subset_closedBall (by dsimp [ρ_tor]; linarith [(hρ_p (e j0)).2.2])))) hsub)).1.2.1
            exact hΦ_inj hw_W hzc_M.1.2.1 hpeq
          by_cases hge : 1 - η_cap / 8 ≤ ‖(p'.1 : Euc2)‖
          · have hgm := hδg_eq (e j0) hηcap0 (hηcap_dg (e j0)) hρtor0 (hρ_p (e j0)).2.1 hsgn
              hTWc_norm hTWc_snd p' hge
            rw [hgm] at hzc_eq
            rcases hSurf with ⟨s_0, hs_0, hEq_s⟩
            have hw_lt : ‖(TorusFactor.first.outletCoordinates w_pol).2‖ < ρ_tube0 := by
              set u_t := (euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).1
              set v_t := (euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).2
              have hu_lo : 1 - η_cap / 8 ≤ ‖u_t‖ := by dsimp [u_t]; rw [hTWc_norm]; simpa [handleToEuc4] using hge
              have hu_le : ‖u_t‖ ≤ 1 := by dsimp [u_t]; rw [hTWc_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p'.1.2
              have hv0 : |v_t 0| ≤ 3 / 2 := by
                dsimp [v_t]; rw [hTWc_snd]
                have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p'.2.1 0).trans (mem_closedBall_zero_iff.mp p'.2.2)
                simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
              have hv1 : |v_t 1| ≤ 3 / 2 := by
                dsimp [v_t]; rw [hTWc_snd]
                have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p'.2.1 1).trans (mem_closedBall_zero_iff.mp p'.2.2)
                simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
              have hout := p1bStep3_polarCollarMap_outlet_props hηcap0 (by linarith) hρtor0 hsgn
                hρ_rad_cap hu_lo hu_le hv0 hv1 .first
              have hweq : w_pol = p1bStep3_polarCollarMap η_cap ρ_tor sgn (euc2ProdToEuc4 (u_t, v_t)) := by
                simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
              rw [hweq]; linarith [hout.2.2.1, hηcap_t0, hρ_t0]
            have ht_pt : (TorusFactor.first.outletCoordinates w_pol).1 ∈ puncturedTorus := by
              set u_t := (euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).1
              set v_t := (euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).2
              have hu_lo : 1 - η_cap / 8 ≤ ‖u_t‖ := by dsimp [u_t]; rw [hTWc_norm]; simpa [handleToEuc4] using hge
              have hu_le : ‖u_t‖ ≤ 1 := by dsimp [u_t]; rw [hTWc_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p'.1.2
              have hv0 : |v_t 0| ≤ 3 / 2 := by
                dsimp [v_t]; rw [hTWc_snd]
                have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p'.2.1 0).trans (mem_closedBall_zero_iff.mp p'.2.2)
                simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
              have hv1 : |v_t 1| ≤ 3 / 2 := by
                dsimp [v_t]; rw [hTWc_snd]
                have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p'.2.1 1).trans (mem_closedBall_zero_iff.mp p'.2.2)
                simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
              have hout := p1bStep3_polarCollarMap_outlet_props hηcap0 (by linarith) hρtor0 hsgn
                hρ_rad_cap hu_lo hu_le hv0 hv1 .first
              have hweq : w_pol = p1bStep3_polarCollarMap η_cap ρ_tor sgn (euc2ProdToEuc4 (u_t, v_t)) := by
                simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
              rw [hweq]; exact hδpt .first _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith))
            have hs1 := htube0_sub ⟨hsurf_sub (r₆.surface.sites.torus_mem_surface (e j0).2 _ ht_pt), mem_ball_zero_iff.mpr hw_lt⟩
            have hs2 := htube0_sub ⟨hsurf_sub hs_0, mem_ball_self hρtube0_pos⟩
            have hpEq := e_r.injOn hs1.1 hs2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hzc_eq.trans hEq_s.symm)
            have hw2_0 : (TorusFactor.first.outletCoordinates w_pol).2 = 0 := congrArg Prod.snd hpEq
            have him0 : w_pol.2.im = 0 := by
              have := congrArg Complex.im hw2_0
              simpa [TorusFactor.outletCoordinates, toComplex] using this
            have hv1_ne : (euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).2 1 ≠ 0 := by
              rw [hTWc_snd]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p', Matrix.cons_val_one, Matrix.cons_val_zero]
              exact fplus_affine_y_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
            have hv1_bd : |(euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).2 1| ≤ 1 := by
              rw [hTWc_snd]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
              exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p'.2.1 1).trans (mem_closedBall_zero_iff.mp p'.2.2)
            exact fplus_polarCollarMap_im_ne_zero hρtor0 hsgn hv1_bd hv1_ne him0
          · push Not at hge
            have hpc1_le : ‖w_pol.1‖ ≤ 1 - η_cap / 8 := by
              have h1 := hw_bd.1; rw [hTWc_norm] at h1; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1; linarith
            have hm1 : z_c ∈ (r₆.cap (e j0).1).attachingBoundary.chart ''
                (closedBall (0 : ℂ) (1 - η_cap / 8) ×ˢ closedBall (0 : ℂ) (ρ_cm (e j0))) :=
              ⟨w_pol, ⟨mem_closedBall_zero_iff.mpr hpc1_le,
                mem_closedBall_zero_iff.mpr (by linarith [hw_bd.2.1, (hρ_p (e j0)).2.2])⟩, hzc_eq⟩
            have hm2 : z_c ∈ r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (ρ_cm (e j0))) := by
              rcases hSurf with ⟨s, hs, rfl⟩
              exact ⟨(s, 0), ⟨hs, mem_closedBall_self (hρcm_pos (e j0)).le⟩, rfl⟩
            exact Set.disjoint_left.mp (hCapM_disj (e j0)) hm1 hm2
        · rcases hCaps with ⟨q, hq, hqim⟩
          by_cases hqp : (⟨q, hq⟩ : r₆.surface.sites.sites) = e j0
          · rw [congrArg Subtype.val hqp] at hqim
            exact Set.disjoint_left.mp (hCj_avoid_self hα0 hα16 hρs0 hρs) hyC ⟨z_c, hqim.1, rfl⟩
          · exact hzc_M.2 (mem_iUnion.mpr ⟨⟨⟨q, hq⟩, hqp⟩, hqim.1⟩)
      · exact hzc_M.1.2.2 hK_y
    choose C_A hCA_tube hCA_fr hCA_disj hCA_avoid using hCA_each
    -- Pick fixed `α₀ = 1/400, ρ₀ = sin α₀ / 16` and build `S₆_sh`, `C_A_sh` avoiding `Φ '' r₆.support ∪ K_caps`!
    let α₀ : ℝ := 1 / 400
    have hα₀0 : 0 < α₀ := by norm_num
    have hα₀200 : α₀ ≤ 1 / 200 := by norm_num
    have hα₀abs : |α₀| ≤ 1 / 200 := by rw [abs_of_pos hα₀0]; exact hα₀200
    have hα₀16 : |α₀| ≤ 1 / 16 := hα₀abs.trans (by norm_num)
    have hsinα₀_pos : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi hα₀0 (by linarith [Real.two_le_pi])
    let ρ₀ : ℝ := Real.sin α₀ / 16
    have hρ₀0 : 0 < ρ₀ := by positivity
    have hρ₀sin : ρ₀ ≤ Real.sin α₀ / 8 := by dsimp [ρ₀]; linarith
    have hρ₀4 : ρ₀ ≤ |Real.sin α₀| / 4 := by rw [abs_of_pos hsinα₀_pos]; dsimp [ρ₀]; linarith
    have hρ₀32 : ρ₀ ≤ 1 / 32 := fplus_rho_le_32 hα₀16 hρ₀4
    let S₆_sh := S₆.subStage hα₀abs hρ₀0 hρ₀32
    have hαA_abs : |Real.arcsin (8 * α₀)| ≤ 1 / 16 := by
      have h1 := abs_arcsin_eight_le_gropeShiftBound (h := 0) (by rw [abs_of_pos hα₀0]; change (1 / 400 : ℝ) ≤ 1 / 200; norm_num)
      exact h1.trans (by change (1 / 200 : ℝ) ≤ 1 / 16; norm_num)
    have hαA_0 : 0 < |Real.arcsin (8 * α₀)| := by
      have h8 : 0 < 8 * α₀ := by positivity
      have h81 : 8 * α₀ ≤ 1 := by dsimp [α₀]; norm_num
      have hpos : 0 < Real.arcsin (8 * α₀) := Real.arcsin_pos.mpr h8
      rw [abs_of_pos hpos]; exact hpos
    have hρ₀_A : ρ₀ ≤ |Real.sin (Real.arcsin (8 * α₀))| / 4 := by
      rw [Real.sin_arcsin (by dsimp [α₀]; norm_num) (by dsimp [α₀]; norm_num),
        abs_of_pos (by dsimp [α₀]; norm_num : (0 : ℝ) < 8 * α₀)]
      have hsin_le : Real.sin α₀ ≤ α₀ := Real.sin_le hα₀0.le
      dsimp only [ρ₀]; linarith
    let C_A_sh : ∀ j : Fin S₆_sh.toThickened.genus, SmoothCap4D (S₆_sh.toThickened.basisA j) :=
      fun j => (C_A j).subCap hαA_abs hρ₀0 hρ₀32
    have hS₆sh_disj_bad : Disjoint S₆_sh.toThickened.thickening (Φ '' r₆.support ∪ K_caps) := by
      have hdisj_zero := routeB_oaiStage_subStage_disj_zeroIm r₆.surface hΦ_inj he_eq hsurf_sub htube0_sub
        hη0 hη1 hρ0 hsgn (by linarith) (by linarith) hTW_norm hTW_snd hTW_id hη_sites hlam1 e S₆ hG
        hS₆_tor hS₆_base (by rwa [abs_of_pos hα₀0]) hα₀abs hρ₀0 hρ₀4
      rw [Set.disjoint_left]; rintro y hyS hyBad
      have hy_t : y ∈ Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) :=
        hS₆_tube (S₆.subStage_thickening_subset hα₀abs hρ₀0 hρ₀32 hyS)
      rcases hy_t with ⟨z_s, hz_s, rfl⟩
      have hzs_clean : z_s ∈ O_surf_clean := hSurfCl_sub ((image_mono (Set.prod_mono Subset.rfl
        (closedBall_subset_closedBall (by linarith)))) hz_s)
      have hzs_W : z_s ∈ W := by
        rcases hz_s with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube0_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      rcases hyBad with ⟨z_b, hz_b, hEq_b⟩ | hK_y
      · have hzeq : z_s = z_b := hΦ_inj hzs_W (hr₆_W hz_b) hEq_b.symm
        subst hzeq
        rcases hz_b with hSurf | ⟨_, hCaps⟩
        · rcases hSurf with ⟨s, hs, rfl⟩
          exact Set.disjoint_left.mp hdisj_zero hyS
            ⟨_, ⟨(s, 0), ⟨hs, by simp [hρtube0_pos], rfl⟩, rfl⟩, rfl⟩
        · rcases hCaps with ⟨p, hp, hpim⟩
          have hpin : z_s ∈ (r₆.cap p).attachingBoundary.chart '' (closedUnitDisk ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
            rw [← routeB_noSites_image_eq (r₆.cap p) (r₆.capsHaveNoSites rfl p hp)]
            exact hpim.1
          rcases hpin with ⟨⟨z₀, w₀⟩, ⟨hz₀, hw₀⟩, rfl⟩
          have hw0 : w₀ = 0 := hw₀; subst hw0
          by_cases hlt : ‖z₀‖ ≤ 1 - η_cap / 16
          · exact hzs_clean.2 (mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨(z₀, 0), ⟨mem_closedBall_zero_iff.mpr hlt, rfl⟩, rfl⟩⟩)
          · push Not at hlt
            have hge_dz : 1 - δ_z ⟨p, hp⟩ ≤ ‖z₀‖ := by linarith [hηcap_dz ⟨p, hp⟩]
            have hEq_g := hδz_eq ⟨p, hp⟩ z₀ hge_dz (mem_closedUnitDisk_iff.mp hz₀)
            rw [hEq_g] at hyS
            change Φ (r₆.surface.chart (r₆.surface.sites.outletChart p .first 1 (z₀, 0))) ∈ _ at hyS
            rw [fplus_outletChart_zero_eq] at hyS
            have h1mz : ‖toComplex (TorusFactor.first.signedDistance (1 - ‖z₀‖)) 0‖ < ρ_tube0 := by
              rw [fplus_signedDistance_norm (mem_closedUnitDisk_iff.mp hz₀)]; linarith [hηcap_t0]
            exact Set.disjoint_left.mp hdisj_zero hyS
              ⟨_, ⟨(_, toComplex (TorusFactor.first.signedDistance (1 - ‖z₀‖)) 0),
                ⟨r₆.surface.sites.torus_mem_surface hp _ (axes_subset_puncturedTorus (coordinateCircle_axes _ _)),
                 h1mz, by simp [toComplex]⟩, rfl⟩, rfl⟩
      · rcases hzs_clean.1 with hVB | hWnoK
        · rcases mem_iUnion.mp hVB with ⟨o, ho⟩
          obtain ⟨s, hs, t, ht_lt, hEq_t⟩ := hVo_real o z_s ho hK_y
          rw [hEq_t] at hyS
          exact Set.disjoint_left.mp hdisj_zero hyS
            ⟨_, ⟨(s, (t : ℂ)), ⟨hs, by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht_lt, by simp⟩, rfl⟩, rfl⟩
        · exact hWnoK.2 hK_y
    have hCAsh_disj_bad : ∀ j : Fin S₆_sh.toThickened.genus,
        Disjoint (Set.range (C_A_sh j).disc.framing) (Φ '' r₆.support ∪ K_caps) :=
      fun j => hCA_avoid j hαA_0 hαA_abs hρ₀0 hρ₀_A
    have hCAsh_disj_S₆sh : ∀ j : Fin S₆_sh.toThickened.genus,
        Disjoint ((C_A_sh j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          S₆_sh.toThickened.thickening := fun j =>
      (hCA_disj j).mono (image_mono (by
        intro p hp; exact hp)) (S₆.subStage_thickening_subset hα₀abs hρ₀0 hρ₀32) |> fun _ => by
      refine (hCA_disj j).mono ?_ (S₆.subStage_thickening_subset hα₀abs hρ₀0 hρ₀32)
      rintro _ ⟨p, hp, rfl⟩; exact ⟨_, hp, rfl⟩
    -- Open room `V_amb` inside `Φ '' U_in_6` avoiding `Φ '' r₆.support ∪ K_caps ∪ Set.range b.map`:
    have hb_cpt : IsCompact (Set.range b.map) := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
        ((isClosed_sphere (0 : Euc2) 1).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
      exact isCompact_range b.isEmbedding.continuous
    have hr₆_cpt_M : IsCompact (Φ '' r₆.support) :=
      r₆.isCompact_support.image_of_continuousOn (hΦ_cd.continuousOn.mono hr₆_W)
    let V_amb : Set M := (Φ '' U_in_6) \ (Φ '' r₆.support ∪ K_caps ∪ Set.range b.map)
    have hVamb_o : IsOpen V_amb :=
      (p1bStep3_open_image_of_contMDiff_bij hWo hΦ_cd hΦ_bij hUin6_o (hUin6_cl_sub.trans hUbox_W |>.trans' subset_closure)).sdiff
        ((hr₆_cpt_M.isClosed.union hK_cl).union hb_cpt.isClosed)
    have hVamb_K : Disjoint V_amb K := hW_K.mono_left (diff_subset.trans (image_mono (subset_closure.trans (hUin6_cl_sub.trans hUbox_W))))
    have hVamb_tor : ∀ j : Fin S₆_sh.toThickened.genus, S₆_sh.torusMap j '' modelPuncturedTorus4D ⊆ V_amb := by
      intro j y hy
      have hyS : y ∈ S₆_sh.toThickened.thickening := by rw [S₆_sh.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩)
      have hyBad : y ∉ Φ '' r₆.support ∪ K_caps := Set.disjoint_left.mp hS₆sh_disj_bad hyS
      have hyB : y ∉ Set.range b.map := by
        rcases hy with ⟨z, hz, rfl⟩
        have hz' : torusStripMap α₀ ρ₀ z ∈ modelPuncturedTorus4D :=
          torusStripMap_maps_modelPuncturedTorus4D hα₀16 hρ₀0 hρ₀32 ⟨z, hz, rfl⟩
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy S₆ j) ⟨_, hz', rfl⟩
      have hyU : y ∈ Φ '' U_in_6 := by
        rcases hy with ⟨z, hz, rfl⟩
        let j0 : Fin (Fintype.card r₆.surface.sites.sites) := j.cast hG
        have hj_eq : j = j0.cast hG.symm := by ext; rfl
        have hz' : torusStripMap α₀ ρ₀ z ∈ modelPuncturedTorus4D :=
          torusStripMap_maps_modelPuncturedTorus4D hα₀16 hρ₀0 hρ₀32 ⟨z, hz, rfl⟩
        rcases hz' with ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hq', -⟩, hEq_st⟩
        have hθ' : ‖θ'.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ'.2
        have hφ' : ‖φ'.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ'.2
        have hv' : ‖v'.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v'.2
        change S₆.torusMap j (torusStripMap α₀ ρ₀ z) ∈ _
        rw [← hEq_st, hj_eq, hS₆_tor j0]
        set tw := p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor sgn (torusThickMap θ'.1 φ'.1 v'.1)
        have htw1 : tw.1 ∈ puncturedTorus :=
          p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq' v'
        have htw2_le : ‖tw.2‖ ≤ ρ_tor := by
          have htw2_eq : tw.2 = p1bStep3_normalSign sgn (ρ_tor • euc2ToComplex_A9 v'.1) := by
            dsimp only [tw, p1bStep3_oaiTorusPinchedMapSigned]
            rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hθ' hφ' hv']
          rw [htw2_eq]
          have hns : ‖p1bStep3_normalSign sgn (ρ_tor • euc2ToComplex_A9 v'.1)‖ = ‖ρ_tor • euc2ToComplex_A9 v'.1‖ := by
            have hsq : ‖p1bStep3_normalSign sgn (ρ_tor • euc2ToComplex_A9 v'.1)‖ ^ 2 =
                ‖ρ_tor • euc2ToComplex_A9 v'.1‖ ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
                Complex.normSq_apply, Complex.normSq_apply]
              have hs2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
              simp only [p1bStep3_normalSign]
              have : (sgn * (ρ_tor • euc2ToComplex_A9 v'.1).im) *
                  (sgn * (ρ_tor • euc2ToComplex_A9 v'.1).im) =
                  (ρ_tor • euc2ToComplex_A9 v'.1).im * (ρ_tor • euc2ToComplex_A9 v'.1).im := by
                linear_combination (ρ_tor • euc2ToComplex_A9 v'.1).im ^ 2 * hs2
              linarith
            nlinarith [norm_nonneg (p1bStep3_normalSign sgn (ρ_tor • euc2ToComplex_A9 v'.1)),
              norm_nonneg (ρ_tor • euc2ToComplex_A9 v'.1)]
          rw [hns, norm_smul, Real.norm_of_nonneg hρtor0.le, LinearIsometryEquiv.norm_map]
          nlinarith
        refine ⟨_, hKsU_sub ⟨(r₆.surface.sites.torusInclusion (e j0).1 tw.1, tw.2),
          ⟨Or.inr (mem_biUnion (e j0).2 ⟨tw.1, htw1, rfl⟩),
           mem_closedBall_zero_iff.mpr (by dsimp [ρ_tor] at htw2_le; linarith)⟩, rfl⟩, rfl⟩
      exact ⟨hyU, fun h => h.elim hyBad hyB⟩
    -- Contract `(S₆_sh, C_A_sh)` via `asymmetricContractSurfaceStageA`:
    obtain ⟨C_sh, r_col, hrcol_lt, hCsh_col, hCsh_rng, hCsh_open⟩ :=
      asymmetricContractSurfaceStageA S₆_sh C_A_sh hCAsh_disj_S₆sh V_amb hVamb_o hVamb_tor hVamb_K
    have hCsh_disj_bad : Disjoint (Set.range C_sh.disc.framing) (Φ '' r₆.support ∪ K_caps) :=
      Disjoint.mono_left hCsh_rng
        (Disjoint.union_left (Disjoint.union_left hS₆sh_disj_bad (disjoint_iUnion_left.mpr hCAsh_disj_bad))
          (Set.disjoint_left.mpr fun _ hV hB => hV.2 (Or.inl hB)))
    have hCsh_open_b : Disjoint (C_sh.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b.map) := by
      refine Disjoint.mono_left hCsh_open (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_)
      · rw [Set.disjoint_left]; rintro y ⟨hyS, hynBsh⟩ ⟨q, rfl⟩
        rw [S₆_sh.thickening_eq] at hyS
        rcases hyS with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hyT
        · change S₆.baseMap (handleToEuc4 (p.1, ⟨normalStripBlendMap α₀ ρ₀ p.1.1 p.2.1, _⟩)) = b.map q at hEq
          rw [← S₆.agrees_b q] at hEq
          have hqb_pb : q.1 ∈ puncturedDiscBase S₆.toThickened.genus S₆.genus_pos :=
            routeB_norm_ge_half_in_puncturedDiscBase S₆.genus_pos (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
          have hInj := isEmbedding_handleToEuc4.injective (S₆.injOn_base ⟨_, hp, rfl⟩ ⟨q.1, hqb_pb, rfl⟩ hEq)
          have hp1 : ‖(p.1 : Euc2)‖ = 1 := by
            have := congrArg Prod.fst hInj; rw [this]; exact mem_sphere_zero_iff_norm.mp q.2
          exact hynBsh ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hEq⟩
        · rcases mem_iUnion.mp hyT with ⟨j, z, hz, hEq⟩
          have hz' := torusStripMap_maps_modelPuncturedTorus4D hα₀16 hρ₀0 hρ₀32 ⟨z, hz, rfl⟩
          exact Set.disjoint_left.mp (torusMap_disjoint_bdy S₆ j) ⟨_, hz', hEq⟩ (mem_range_self q)
      · exact disjoint_iUnion_left.mpr fun j =>
          (hCA_disj j).mono (by rintro _ ⟨p, hp, rfl⟩; exact ⟨_, hp, rfl⟩) S₆.toThickened.bdry_subset
      · exact Set.disjoint_left.mpr fun _ hV hB => hV.2 (Or.inr hB)
    -- Glue 4-band detour collar onto `C_sh`:
    let r_lo : ℝ := max (max r_col (3 / 4)) (max (1 - η_col / 2) (max (1 - η / 8) (1 - δ_att / 2)))
    have hrlo_col : r_col ≤ r_lo := (le_max_left _ _).trans (le_max_left _ _)
    have hrlo_34 : 3 / 4 ≤ r_lo := (le_max_right _ _).trans (le_max_left _ _)
    have hrlo_lt : r_lo < 1 := max_lt (max_lt hrcol_lt (by norm_num))
      (max_lt (by linarith) (max_lt (by linarith) (by linarith)))
    have hrlo_ecol : 1 - η_col ≤ r_lo := le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
    have hrlo_eta8 : 1 - η / 8 ≤ r_lo := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hrlo_datt : 1 - δ_att / 2 ≤ r_lo := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    obtain ⟨C_out, hCout_rng, hCout_open, hCout_sub⟩ :=
      routeB_glue_detourCap S₆ hα₀0 hα₀200 hρ₀0 hρ₀sin hα₀abs hα₀16 hρ₀32 C_sh hrcol_lt hCsh_col
        hrlo_col hrlo_34 hrlo_lt hCsh_open_b
    -- Helper: `C_sh` splits into `Φ '' K_body` or the outer collar `1 - η / 8 ≤ ‖p.1‖`:
    have hCsh_split : ∀ y ∈ Set.range C_sh.disc.framing,
        y ∈ Φ '' K_body ∨
        ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          y = Φ (r₆.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p)))) := by
      intro y hy
      rcases hCsh_rng hy with (hyS | hyCA) | hyV
      · rcases hS₆_split y (S₆.subStage_thickening_subset hα₀abs hρ₀0 hρ₀32 hyS) with hyIn | hyCol
        · left
          rcases hyIn with ⟨z, hz, rfl⟩
          exact ⟨z, subset_closure (hKsU_sub ((image_mono (Set.prod_mono Subset.rfl
            (closedBall_subset_closedBall (by linarith)))) hz)), rfl⟩
        · exact Or.inr hyCol
      · left; rcases mem_iUnion.mp hyCA with ⟨j, hj⟩
        rcases hCA_tube j hj with ⟨z, hz, rfl⟩
        exact ⟨z, subset_closure ((hCapM_sub (e (j.cast hG))) ((image_mono (Set.prod_mono Subset.rfl
          (closedBall_subset_closedBall (by dsimp [ρ_tor]; linarith [(hρ_p (e (j.cast hG))).2.2])))) hz)).1.1, rfl⟩
      · left; rcases hyV.1 with ⟨z, hz, rfl⟩; exact ⟨z, subset_closure hz, rfl⟩
    have hCsh_open_split : ∀ y ∈ C_sh.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2},
        y ∈ Φ '' K_body ∨
        ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
          y = Φ (r₆.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p)))) := by
      intro y hy
      rcases hCsh_split y (by rcases hy with ⟨p, _, rfl⟩; exact mem_range_self p) with hyK | ⟨p, hge, hEq⟩
      · exact Or.inl hyK
      · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
        · exact Or.inr ⟨p, hge, hlt, hEq⟩
        · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
          exact False.elim (Set.disjoint_left.mp hCsh_open_b hy
            ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (hb_eq ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩).trans hEq.symm⟩)
    -- Verify all 6 properties of `RouteBFullCoreSpec` for `G := C_out` (`d = 0`):
    refine ⟨C_out, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `bodyCarrier C_out = Set.range b.map ⊆ Φ '' W`:
      rintro _ ⟨q, rfl⟩; exact hS₆_W (S₆.toThickened.bdry_subset (mem_range_self q))
    · -- `Disjoint (carrier C_out) K_caps`:
      rw [Set.disjoint_left]; rintro y hyC hK
      have hy_fr : y ∈ Set.range C_out.disc.framing := by
        rcases hyC with ⟨q, rfl⟩ | hyR
        · rw [← C_out.disc.agrees_boundary q]; exact mem_range_self q.1
        · exact hyR
      rcases hy_fr with ⟨p, rfl⟩
      rcases hCout_rng p with hCsh | ⟨q, hqlo, _, hqEq⟩
      · exact Set.disjoint_left.mp hCsh_disj_bad hCsh (Or.inr hK)
      · rw [hqEq, hS₆_col q (hrlo_ecol.trans hqlo)] at hK
        have hmem := hδatt_sub hη0 hη1 hρ0 (by linarith) hsgn hTW_norm hTW_snd q
          (by linarith [hrlo_datt, hqlo])
        exact hmem.2 hK
    · -- `bodyCarrier C_out` split:
      rintro _ ⟨q, rfl⟩
      exact Or.inr ⟨q.1, by rw [mem_sphere_zero_iff_norm.mp q.2]; linarith, hb_eq q⟩
    · -- `capsCarrier C_out` split:
      rintro _ ⟨p, rfl⟩
      rcases hCout_rng p with hCsh | ⟨q, hqlo, _, hqEq⟩
      · exact hCsh_split _ hCsh
      · exact Or.inr ⟨q, hrlo_eta8.trans hqlo, hqEq.trans (hS₆_col q (hrlo_ecol.trans hqlo))⟩
    · -- `openCapsCarrier C_out` split:
      rintro _ ⟨p, hp, rfl⟩
      rcases hCout_open p (mem_ball_zero_iff.mp hp) with hCsh | ⟨q, hqlo, hqlt, hqEq⟩
      · exact hCsh_open_split _ hCsh
      · exact Or.inr ⟨q, hrlo_eta8.trans hqlo, hqlt, hqEq.trans (hS₆_col q (hrlo_ecol.trans hqlo))⟩
    · -- `Disjoint (C_out.subGrope α ρ).1.carrier (Φ '' (Tower.attach r₆ h₆).support)`:
      intro α ρ_s hα0 hα hρs0 hρs
      have hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)
      let hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
      rw [hT_supp_eq, Set.disjoint_left]; rintro y hyG hyr₆
      have hy_fr : y ∈ Set.range (C_out.subCap hα16 hρs0 hρ32).disc.framing := by
        rcases hyG with ⟨q, rfl⟩ | hyR
        · rw [← (C_out.subCap hα16 hρs0 hρ32).disc.agrees_boundary q]; exact mem_range_self q.1
        · exact hyR
      rcases hCout_sub hα0 hα16 hρs0 hρs y hy_fr with hCsh | ⟨q, hqlo, hq2_ne, hqEq⟩
      · exact Set.disjoint_left.mp hCsh_disj_bad hCsh (Or.inl hyr₆)
      · rw [hqEq, hS₆_col q (hrlo_ecol.trans hqlo)] at hyr₆
        rcases hyr₆ with ⟨z_b, hz_b, hEq_b⟩
        set pc := p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 q))
        have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 hη1 hρ0 hsgn (by linarith)
          (u := (euc4ToEuc2Prod (TW (handleToEuc4 q))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 q))).2)
          (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2)
          (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.2.2)
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
        have hgt_outer : 1 - η / 2 < ‖(euc4ToEuc2Prod (TW (handleToEuc4 q))).1‖ := by
          rw [hTW_norm]; simpa [handleToEuc4] using (by linarith [hrlo_eta8, hqlo] : 1 - η / 2 < ‖(q.1 : Euc2)‖)
        have hpc1_norm : 1 - η < ‖pc.1‖ := by
          dsimp only [pc]; rw [p1bStep3_polarCollarMap_eq_outer hgt_outer]
          have hch := p1bStep3_collarChi_mem_Icc η ‖(euc4ToEuc2Prod (TW (handleToEuc4 q))).1‖
          have hcos := Real.cos_le_one ((euc4ToEuc2Prod (TW (handleToEuc4 q))).2 1 / 8)
          have h1 : p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW (handleToEuc4 q))).1‖ *
              Real.cos ((euc4ToEuc2Prod (TW (handleToEuc4 q))).2 1 / 8) ≤ 1 := by nlinarith [hch.1, hch.2, hcos]
          have hpos_r : 0 < ‖(euc4ToEuc2Prod (TW (handleToEuc4 q))).1‖ -
              ρ_base * p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW (handleToEuc4 q))).1‖ *
                Real.cos ((euc4ToEuc2Prod (TW (handleToEuc4 q))).2 1 / 8) := by nlinarith
          dsimp only [p1bStep3_radNorm2D]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos_r.le (by linarith)),
            LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)]
          nlinarith
        have hpc1_pd : pc.1 ∈ r₆.surface.sites.puncturedDisk := by
          refine ⟨mem_closedUnitDisk_iff.mpr (by
            have h1 := hbd.1; rw [hTW_norm] at h1
            simpa [pc, handleToEuc4] using h1.trans (mem_closedBall_zero_iff.mp q.1.2)), ?_⟩
          intro hmem; rcases mem_iUnion₂.mp hmem with ⟨p, hp, hpin⟩
          rw [ScaledDisk.mem_image_iff, mem_ball_zero_iff] at hpin
          have hinv : p.inverse.parametrize pc.1 = (p.radius⁻¹ : ℝ) • (pc.1 - p.center) := by
            change (-p.radius⁻¹) • p.center + p.radius⁻¹ • pc.1 = _; rw [neg_smul, smul_sub]; abel
          rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le)] at hpin
          have hdist : ‖pc.1 - p.center‖ < p.radius := by
            have := mul_lt_mul_of_pos_left hpin p.radius_pos
            rwa [← mul_assoc, mul_inv_cancel₀ p.radius_pos.ne', one_mul, mul_one] at this
          have htri : ‖pc.1‖ ≤ ‖pc.1 - p.center‖ + ‖p.center‖ := by
            have := norm_add_le (pc.1 - p.center) p.center; simpa using this
          linarith [hη_sites p hp, p.radius_pos]
        have hpc_src := htube0_sub ⟨hsurf_sub (r₆.surface.sites.plane_mem_surface hpc1_pd),
          mem_ball_zero_iff.mpr (by linarith [hbd.2.1, hρ_t0])⟩
        have hz_eq : z_b = r₆.surface.attachingBoundary.chart pc := hΦ_inj (hr₆_W hz_b) hpc_src.2 hEq_b
        have hpc2_ne : pc.2 ≠ 0 := fplus_polarCollarMap_snd_ne_zero hρ0 hsgn
          (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.2.2)
          (by rw [hTW_snd]; simpa [handleToEuc4] using hq2_ne)
        rcases hz_b with hSurf | ⟨_, hCaps⟩
        · rcases hSurf with ⟨s, hs, hEqs⟩
          have hs2 := htube0_sub ⟨hsurf_sub hs, mem_ball_self hρtube0_pos⟩
          have hpEq := e_r.injOn hpc_src.1 hs2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hz_eq.symm.trans hEqs.symm)
          exact hpc2_ne (congrArg Prod.snd hpEq)
        · rcases hCaps with ⟨p, hp, hpim⟩
          have hpc_cl : r₆.surface.attachingBoundary.chart pc ∈ O_surf_clean :=
            hSurfCl_sub ⟨(r₆.surface.sites.planeInclusion pc.1, pc.2),
              ⟨r₆.surface.sites.plane_mem_surface hpc1_pd, mem_closedBall_zero_iff.mpr (by linarith [hbd.2.1, hρ_sCl])⟩, rfl⟩
          have hpin : z_b ∈ (r₆.cap p).attachingBoundary.chart '' (closedUnitDisk ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
            rw [← routeB_noSites_image_eq (r₆.cap p) (r₆.capsHaveNoSites rfl p hp)]
            exact hpim.1
          rcases hpin with ⟨⟨z₀, w₀⟩, ⟨hz₀, hw₀⟩, hEqz0⟩
          have hw0 : w₀ = 0 := hw₀; subst hw0
          by_cases hlt : ‖z₀‖ ≤ 1 - η_cap / 16
          · exact hpc_cl.2 (mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨(z₀, 0), ⟨mem_closedBall_zero_iff.mpr hlt, rfl⟩, hEqz0.trans hz_eq⟩⟩)
          · push Not at hlt
            have hEq_g := hδz_eq ⟨p, hp⟩ z₀ (by linarith [hηcap_dz ⟨p, hp⟩]) (mem_closedUnitDisk_iff.mp hz₀)
            rw [hEq_g] at hEqz0
            change r₆.surface.chart (r₆.surface.sites.outletChart p .first 1 (z₀, 0)) = z_b at hEqz0
            rw [fplus_outletChart_zero_eq] at hEqz0
            have h1mz : ‖toComplex (TorusFactor.first.signedDistance (1 - ‖z₀‖)) 0‖ < ρ_tube0 := by
              rw [fplus_signedDistance_norm (mem_closedUnitDisk_iff.mp hz₀)]; linarith [hηcap_t0]
            have hs2 := htube0_sub ⟨hsurf_sub (r₆.surface.sites.torus_mem_surface hp _
              (axes_subset_puncturedTorus (coordinateCircle_axes _ _))), mem_ball_zero_iff.mpr h1mz⟩
            have hpEq := e_r.injOn hpc_src.1 hs2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hz_eq.symm.trans hEqz0.symm)
            exact fplus_planeInclusion_ne_coordinateCircle hp hpc1_pd .first (radialDirection z₀) (congrArg Prod.fst hpEq)
  · -- Empty Stage-6 sites: `r₆.surface.sites.sites = ∅`, so `B₆ = ∅` and `r₆.support = r₆.surface.image`!
    have hempty : r₆.surface.sites.sites = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hOutlet_empty : ∀ o : r₆.Outlet, False := fun o => (r₆.surface.no_ports hempty).false o.1
    have hSupp_eq : r₆.support = r₆.surface.image := by
      ext y; constructor
      · rintro (h | ⟨_, p, hp, _⟩)
        · exact h
        · rw [hempty] at hp; exact hp.elim
      · exact Or.inl
    have hK_disj_r₆ : Disjoint (Φ '' r₆.surface.image) K_caps :=
      hK_rest.mono_left (image_mono fun (y : complexTwoSpace) (hy : y ∈ r₆.surface.image) =>
        ⟨Or.inl hy, fun hB => by rcases mem_iUnion.mp hB with ⟨o, _⟩; exact hOutlet_empty o⟩)
    let W_noK : Set complexTwoSpace := W ∩ Φ ⁻¹' K_capsᶜ
    have hWnoK_o : IsOpen W_noK := hΦ_cd.continuousOn.isOpen_inter_preimage hWo hK_cl.isOpen_compl
    have hr₆_WnoK : r₆.surface.image ⊆ W_noK := fun y hy =>
      ⟨hr₆_surf_W hy, fun hK => Set.disjoint_left.mp hK_disj_r₆ ⟨y, hy, rfl⟩ hK⟩
    refine ⟨1 / 2, by norm_num, le_rfl, fun {η} hη0 hη1 => ?_⟩
    obtain ⟨ρ_cap, _, hρcap_pos, _, _, hCapLift⟩ :=
      routeB_noSites_cap_lift (K := K) r₆.surface hempty hWnoK_o
        (hΦ_cd.mono inter_subset_left) (fun y hy => hΦ_bij y hy.1) (hΦ_inj.mono inter_subset_left)
        hr₆_WnoK (hW_K.mono_left (image_mono inter_subset_left)) hη0 hη1
    have hns := surface_of_no_sites hempty
    let K_s0 : Set r₆.surface.sites.ambientSurface :=
      r₆.surface.sites.planeInclusion '' closedBall (0 : ℂ) (1 - η / 8)
    have hKs0_sub : K_s0 ⊆ r₆.surface.sites.surface := by
      rintro _ ⟨z, hz, rfl⟩
      exact r₆.surface.sites.plane_mem_surface (hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith)))
    have hKs0_cpt : IsCompact K_s0 :=
      (isCompact_closedBall (0 : ℂ) (1 - η / 8)).image_of_continuousOn
        (r₆.surface.sites.diffeoOn_planeInclusion.cont.mono fun z hz =>
          r₆.surface.sites.puncturedDisk_subset_chart (hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith))))
    have hKs0_U : r₆.surface.chart '' (K_s0 ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ U_box := by
      rintro _ ⟨⟨_, w⟩, ⟨⟨z, hz, rfl⟩, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hz_lt1 : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
      have hz_pd : z ∈ r₆.surface.sites.puncturedDisk := hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr hz_lt1.le
      refine hUbox_int (Or.inl ⟨⟨r₆.surface.sites.planeInclusion z, r₆.surface.sites.plane_mem_surface hz_pd, rfl⟩, ?_⟩)
      rintro ⟨⟨u, v⟩, huv, hEq⟩
      obtain ⟨hu1, hv0⟩ := attachingCircle_iff.mp huv; subst hv0
      have hu_pd : u ∈ r₆.surface.sites.puncturedDisk := hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr hu1.le
      have hpl := r₆.surface.embeddingOn_parametrization.injOn
        (r₆.surface.sites.plane_mem_surface hu_pd) (r₆.surface.sites.plane_mem_surface hz_pd) hEq
      have hzu := r₆.surface.sites.diffeoOn_planeInclusion.injOn
        (r₆.surface.sites.puncturedDisk_subset_chart hu_pd) (r₆.surface.sites.puncturedDisk_subset_chart hz_pd) hpl
      rw [← hzu] at hz_lt1; linarith
    obtain ⟨ρ_KsU, hρKsU0, hKsU_sub⟩ := hTubeOpen r₆.surface K_s0 U_box hr₆_surf_W hKs0_cpt hKs0_sub hUbox_o hKs0_U
    obtain ⟨e_f, U_sf, _, _, ρ_f, _, _, he_f, _, hsf_sub, hρf0, htf, _, _, _, _, _, _, _, _⟩ :=
      p1bStep3_oai_stage_openTube r₆.surface hWo hr₆_surf_W
    let ρ_body : ℝ := min (ρ_KsU / 2) (ρ_f / 2)
    have hρbody0 : 0 < ρ_body := lt_min (half_pos hρKsU0) (half_pos hρf0)
    let K_body : Set complexTwoSpace := r₆.surface.chart '' (K_s0 ×ˢ closedBall (0 : ℂ) ρ_body)
    have hKbody_cpt : IsCompact K_body := by
      have hcont : ContinuousOn r₆.surface.chart (K_s0 ×ˢ closedBall (0 : ℂ) ρ_body) := by
        rw [← he_f]
        refine e_f.continuousOn.mono fun x hx => (htf ⟨hsf_sub (hKs0_sub hx.1), mem_ball_zero_iff.mpr ?_⟩).1
        have hle : ρ_body ≤ ρ_f / 2 := min_le_right _ _
        linarith [mem_closedBall_zero_iff.mp hx.2]
      exact (hKs0_cpt.prod (isCompact_closedBall (0 : ℂ) ρ_body)).image_of_continuousOn hcont
    have hKbody_U : K_body ⊆ U_box :=
      (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall ((min_le_left _ _).trans (by linarith))))).trans hKsU_sub
    let ρ_max : ℝ := min ρ_cap (min (ρ_body / 4) ((1 - η / 2) / 4))
    have hρmax_pos : 0 < ρ_max := lt_min hρcap_pos (lt_min (by positivity) (by linarith))
    refine ⟨ρ_max, K_body, hρmax_pos, hKbody_cpt, hKbody_U, ?_⟩
    intro ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn hsgn hb_eq
    have hρ_cap' : ρ_base < ρ_cap := hρ_lt.trans_le (min_le_left _ _)
    have hρ_bdy' : 2 * ρ_base ≤ ρ_body := by
      have : ρ_base < ρ_body / 4 := hρ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hρ_rad' : ρ_base < (1 - η / 2) / 2 := by
      have : ρ_base < (1 - η / 2) / 4 := hρ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    obtain ⟨C, _, hC_WnoK, _, hC_fr, hC_avoid⟩ :=
      hCapLift ρ_base hρ0 hρ_cap' hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
    have hC_split : ∀ p : StandardHandle,
        C.disc.framing p ∈ Φ '' K_body ∨
        ∃ q : StandardHandle, 1 - η / 8 ≤ ‖(q.1 : Euc2)‖ ∧ q.1 = p.1 ∧
          C.disc.framing p = Φ (r₆.surface.attachingBoundary.chart
            (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 q)))) := by
      intro p
      by_cases hge : 1 - η / 8 ≤ ‖(p.1 : Euc2)‖
      · exact Or.inr ⟨p, hge, rfl, hC_fr p⟩
      · left
        push Not at hge
        rw [hC_fr p]
        set pc := p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))
        have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad'
          (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
          (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
          (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
        have hpc1_le : ‖pc.1‖ ≤ 1 - η / 8 := by
          have h1 := hbd.1; rw [hTW_norm] at h1
          simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1; linarith
        refine ⟨r₆.surface.attachingBoundary.chart pc, ⟨(r₆.surface.sites.planeInclusion pc.1, pc.2),
          ⟨⟨pc.1, mem_closedBall_zero_iff.mpr hpc1_le, rfl⟩,
           mem_closedBall_zero_iff.mpr (hbd.2.1.trans hρ_bdy')⟩, rfl⟩, rfl⟩
    refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩
      rw [← C.disc.agrees_boundary q]
      exact (image_mono inter_subset_left) (hC_WnoK (mem_range_self q.1))
    · rw [Set.disjoint_left]; rintro y hyC hK
      have hy_fr : y ∈ Set.range C.disc.framing := by
        rcases hyC with ⟨q, rfl⟩ | hyR
        · rw [← C.disc.agrees_boundary q]; exact mem_range_self q.1
        · exact hyR
      rcases hC_WnoK hy_fr with ⟨z, hz, rfl⟩
      exact hz.2 hK
    · rintro _ ⟨q, rfl⟩
      exact Or.inr ⟨q.1, by rw [mem_sphere_zero_iff_norm.mp q.2]; linarith, hb_eq q⟩
    · rintro _ ⟨p, rfl⟩
      rcases hC_split p with hK | ⟨q, hge, _, hEq⟩
      · exact Or.inl hK
      · exact Or.inr ⟨q, hge, hEq⟩
    · rintro _ ⟨p, hp, rfl⟩
      rcases hC_split p with hK | ⟨q, hge, hq1, hEq⟩
      · exact Or.inl hK
      · exact Or.inr ⟨q, hge, by rw [hq1]; exact mem_ball_zero_iff.mp hp, hEq⟩
    · intro α ρ_s hα0 hα hρs0 hρs
      have hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)
      let hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
      rw [hT_supp_eq, hSupp_eq]
      refine (hC_avoid hα0 hα16 hρs0 hρs).mono_left ?_
      rintro y (⟨q, rfl⟩ | hyR)
      · rw [← (C.subCap hα16 hρs0 hρ32).disc.agrees_boundary q]; exact mem_range_self q.1
      · exact hyR

end Stage6DetourCap

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3A_stage6_detourCap_coreSpec

