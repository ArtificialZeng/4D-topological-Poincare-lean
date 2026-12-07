import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_01A_CoreAvoidLift4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_01_Unified3PassInterface4D

/-!
# Pillar 1B Direct V2 Step 3A — Unified Engine Part 1A: 4-Band Detour Cap Gluer & Zero-Sites Lift
(`OAI_SwarmP1BDirect_Step3_UniEng_01A_DetourAndNoSites4D`)

Provides the core Stage-6 building blocks for `UniEngFullCoreSpec`:
1. **`UniEngFullCoreSpec`**: full-support (`T.support`) + external-`K_caps`-avoiding core lift
   specification for any `d`-stage OAI tower `T` (`G.carrier` avoids `K_caps` globally, and every
   nonzero shift `G.subGrope α ρ` avoids `Φ '' T.support`).
2. **`uniEng_glue_detourCap`**: glues any contracted shifted cap `C_sh : SmoothCap4D (S.subStage α₀ ρ₀).b`
   onto `S.baseMap` via an explicit 4-band affine-in-`v` normal-plane detour collar avoiding `v = 0`
   whenever `v₁ ≠ 0`.
3. **`uniEng_noSites_cap_lift`**: lifts any zero-sites `FramedSurface` `r_cap` (Stage-6 `.first` cap
   `r₆.cap p` or genus-0 Stage-6 surface) to a globally framing-injective `SmoothCap4D b` whose every
   nonzero shift `C.subCap α ρ` avoids `Φ '' r_cap.image`.
4. **`uniEng_oaiStage_subStage_disj_zeroIm`**: proves `S.subStage α ρ` avoids the entire
   `{w.im = 0, ‖w‖ < ρ_tube}` slice of `r.chart`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — `UniEngFullCoreSpec` Definition -/

section FullCoreSpecDef

/-- Full-support + external-`K_caps`-avoiding core lift specification for a `d`-stage OAI tower `T`:
every lifted grope `G` avoids `K_caps` globally (even at `α = 0`), and every nonzero normal shift
`G.subGrope α ρ` (`α ≠ 0`, `ρ ≤ |sin α| / 4`) avoids ALL of `Φ '' T.support` (including Stage-6
surfaces and embedded `.first` caps)! -/
def UniEngFullCoreSpec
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

end FullCoreSpecDef

/-! ## Section 2 — 4-Band Normal-Plane Detour Collar & Gluing Lemma -/

section DetourCollarAndGlue

private def ue_s01 (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a))

private lemma ue_s01_contDiff (a b : ℝ) : ContDiff ℝ ∞ (ue_s01 a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma ue_s01_mem_Icc (a b t : ℝ) : 0 ≤ ue_s01 a b t ∧ ue_s01 a b t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma ue_s01_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : ue_s01 a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private lemma ue_s01_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : ue_s01 a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))

private def ue_softClamp (v : Euc2) : Euc2 :=
  (1 - Real.smoothTransition ((‖v‖ ^ 2 - (3 / 8 : ℝ) ^ 2) / ((1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2))) • v

private lemma ue_softClamp_contDiff : ContDiff ℝ ∞ ue_softClamp := by
  unfold ue_softClamp
  have hsq : ContDiff ℝ ∞ (fun v : Euc2 => ‖v‖ ^ 2) := by
    have : (fun v : Euc2 => ‖v‖ ^ 2) = fun v : Euc2 => (v 0) ^ 2 + (v 1) ^ 2 :=
      funext euc2_norm_sq_expand
    rw [this]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((hsq.sub contDiff_const).div_const _))).smul contDiff_id

private lemma ue_softClamp_eq_self {v : Euc2} (hv : ‖v‖ ≤ 3 / 8) : ue_softClamp v = v := by
  unfold ue_softClamp
  have hden : (0 : ℝ) < (1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2 := by norm_num
  have hnum : ‖v‖ ^ 2 - (3 / 8 : ℝ) ^ 2 ≤ 0 := by nlinarith [norm_nonneg v]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le),
    sub_zero, one_smul]

private lemma ue_softClamp_norm_le (v : Euc2) : ‖ue_softClamp v‖ ≤ 1 / 2 := by
  unfold ue_softClamp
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

private def ue_sSh (t : ℝ) : ℝ := 1 - (3 / 4 : ℝ) * (1 - ue_s01 (3 / 4) (7 / 8) t)
private def ue_chiCl (t : ℝ) : ℝ := 1 - ue_s01 (5 / 8) (3 / 4) t
private def ue_aIn (ρ₀ t : ℝ) : ℝ := 1 - (1 - ρ₀) * (1 - ue_s01 (3 / 8) (1 / 2) t)
private def ue_c0 (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - ue_s01 (1 / 2) (5 / 8) t) * ue_s01 (1 / 8) (1 / 4) t
private def ue_c1 (α₀ t : ℝ) : ℝ := Real.sin α₀ * (1 - ue_s01 (1 / 4) (3 / 8) t)

private def ue_detourV (α₀ ρ₀ t : ℝ) (v : Euc2) : Euc2 :=
  let w_cl : Euc2 := (1 - ue_chiCl t) • (ue_sSh t • v) +
    ue_chiCl t • ue_softClamp ((1 / 4 : ℝ) • v)
  ue_aIn ρ₀ t • w_cl + WithLp.toLp 2 ![ue_c0 t, ue_c1 α₀ t]

private def ue_detourH (r₀ r₁ α₀ ρ₀ : ℝ) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  let t := (‖u‖ - r₀) / (r₁ - r₀)
  euc2ProdToEuc4 (u, ue_detourV α₀ ρ₀ t v)

private lemma ue_detourV_contDiff (α₀ ρ₀ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Euc2 => ue_detourV α₀ ρ₀ p.1 p.2) := by
  have hsSh : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => ue_sSh p.1) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_const.sub
      ((ue_s01_contDiff _ _).comp contDiff_fst)))
  have hchi : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => ue_chiCl p.1) :=
    contDiff_const.sub ((ue_s01_contDiff _ _).comp contDiff_fst)
  have haIn : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => ue_aIn ρ₀ p.1) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_const.sub
      ((ue_s01_contDiff _ _).comp contDiff_fst)))
  have hc0 : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => ue_c0 p.1) :=
    (contDiff_const.mul (contDiff_const.sub ((ue_s01_contDiff _ _).comp contDiff_fst))).mul
      ((ue_s01_contDiff _ _).comp contDiff_fst)
  have hc1 : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => ue_c1 α₀ p.1) :=
    contDiff_const.mul (contDiff_const.sub ((ue_s01_contDiff _ _).comp contDiff_fst))
  have hwcl : ContDiff ℝ ∞ (fun p : ℝ × Euc2 =>
      (1 - ue_chiCl p.1) • (ue_sSh p.1 • p.2) +
      ue_chiCl p.1 • ue_softClamp ((1 / 4 : ℝ) • p.2)) :=
    ((contDiff_const.sub hchi).smul (hsSh.smul contDiff_snd)).add
      (hchi.smul (ue_softClamp_contDiff.comp (contDiff_snd.const_smul (1 / 4 : ℝ))))
  have hvec : ContDiff ℝ ∞ (fun p : ℝ × Euc2 =>
      (WithLp.toLp 2 ![ue_c0 p.1, ue_c1 α₀ p.1] : Euc2)) := by
    have hpi : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => fun i : Fin 2 => ![ue_c0 p.1, ue_c1 α₀ p.1] i) := by
      refine contDiff_pi.mpr fun i => ?_; fin_cases i
      · exact hc0
      · exact hc1
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  exact (haIn.smul hwcl).add hvec

private lemma ue_detourV_eq_affine {α₀ ρ₀ t : ℝ} {v : Euc2} (hv : ‖v‖ < 3 / 2) :
    ue_detourV α₀ ρ₀ t v =
      (ue_aIn ρ₀ t * ue_sSh t) • v + WithLp.toLp 2 ![ue_c0 t, ue_c1 α₀ t] := by
  have hq : ‖(1 / 4 : ℝ) • v‖ ≤ 3 / 8 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  have hcl : ue_softClamp ((1 / 4 : ℝ) • v) = (1 / 4 : ℝ) • v := ue_softClamp_eq_self hq
  unfold ue_detourV; rw [hcl]
  have hw : (1 - ue_chiCl t) • (ue_sSh t • v) + ue_chiCl t • ((1 / 4 : ℝ) • v) =
      ue_sSh t • v := by
    by_cases ht : 3 / 4 ≤ t
    · have h0 : ue_chiCl t = 0 := by
        unfold ue_chiCl; rw [ue_s01_one (by norm_num) ht, sub_self]
      rw [h0, sub_zero, one_smul, zero_smul, add_zero]
    · push Not at ht
      have hs : ue_sSh t = 1 / 4 := by
        unfold ue_sSh; rw [ue_s01_zero (by norm_num) ht.le]; ring
      rw [hs, ← add_smul]; simp
  dsimp only; rw [hw, smul_smul]

private lemma ue_detourV_eq_id {α₀ ρ₀ t : ℝ} (ht : 7 / 8 ≤ t) (v : Euc2) :
    ue_detourV α₀ ρ₀ t v = v := by
  have h1 : ue_sSh t = 1 := by unfold ue_sSh; rw [ue_s01_one (by norm_num) ht]; ring
  have h2 : ue_chiCl t = 0 := by unfold ue_chiCl; rw [ue_s01_one (by norm_num) (by linarith)]; ring
  have h3 : ue_aIn ρ₀ t = 1 := by unfold ue_aIn; rw [ue_s01_one (by norm_num) (by linarith)]; ring
  have h4 : ue_c0 t = 0 := by unfold ue_c0; rw [ue_s01_one (by norm_num) (by linarith)]; ring
  have h5 : ue_c1 α₀ t = 0 := by unfold ue_c1; rw [ue_s01_one (by norm_num) (by linarith)]; ring
  unfold ue_detourV; rw [h1, h2, h3, h4, h5]
  ext i; fin_cases i <;> simp

private lemma ue_detourV_eq_sub {α₀ ρ₀ t : ℝ} (ht : t ≤ 1 / 8) (v : Euc2) :
    ue_detourV α₀ ρ₀ t v =
      WithLp.toLp 2 ![ρ₀ * (ue_softClamp ((1 / 4 : ℝ) • v)) 0,
        Real.sin α₀ + ρ₀ * (ue_softClamp ((1 / 4 : ℝ) • v)) 1] := by
  have h2 : ue_chiCl t = 1 := by unfold ue_chiCl; rw [ue_s01_zero (by norm_num) (by linarith)]; ring
  have h3 : ue_aIn ρ₀ t = ρ₀ := by unfold ue_aIn; rw [ue_s01_zero (by norm_num) (by linarith)]; ring
  have h4 : ue_c0 t = 0 := by unfold ue_c0; rw [ue_s01_zero (by norm_num) ht]; ring
  have h5 : ue_c1 α₀ t = Real.sin α₀ := by unfold ue_c1; rw [ue_s01_zero (by norm_num) (by linarith)]; ring
  unfold ue_detourV; rw [h2, h3, h4, h5]
  ext i; fin_cases i <;> simp [add_comm]

private lemma ue_aTot_bounds {ρ₀ : ℝ} (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (t : ℝ) :
    ρ₀ / 4 ≤ ue_aIn ρ₀ t * ue_sSh t ∧ ue_aIn ρ₀ t * ue_sSh t ≤ 1 := by
  have hs := ue_s01_mem_Icc (3 / 4) (7 / 8) t
  have ha := ue_s01_mem_Icc (3 / 8) (1 / 2) t
  have hs_lo : 1 / 4 ≤ ue_sSh t := by unfold ue_sSh; nlinarith
  have hs_hi : ue_sSh t ≤ 1 := by unfold ue_sSh; nlinarith
  have ha_lo : ρ₀ ≤ ue_aIn ρ₀ t := by unfold ue_aIn; nlinarith
  have ha_hi : ue_aIn ρ₀ t ≤ 1 := by unfold ue_aIn; nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma ue_detourV_norm_le_one {α₀ ρ₀ : ℝ}
    (hα0 : 0 < α₀) (hα200 : α₀ ≤ 1 / 200) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1)
    (t : ℝ) {v : Euc2} (hv : ‖v‖ ≤ 1) :
    ‖ue_detourV α₀ ρ₀ t v‖ ≤ 1 := by
  rw [ue_detourV_eq_affine (by linarith)]
  have hat := ue_aTot_bounds hρ0 hρ1 t
  by_cases ht : 5 / 8 ≤ t
  · have hc0 : ue_c0 t = 0 := by unfold ue_c0; rw [ue_s01_one (by norm_num) ht]; ring
    have hc1 : ue_c1 α₀ t = 0 := by unfold ue_c1; rw [ue_s01_one (by norm_num) (by linarith)]; ring
    have hzero : (WithLp.toLp 2 ![ue_c0 t, ue_c1 α₀ t] : Euc2) = 0 := by
      rw [hc0, hc1]; ext i; fin_cases i <;> simp
    rw [hzero, add_zero, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg v]
  · push Not at ht
    have hs : ue_sSh t = 1 / 4 := by unfold ue_sSh; rw [ue_s01_zero (by norm_num) (by linarith)]; ring
    have ha_hi : ue_aIn ρ₀ t ≤ 1 := by unfold ue_aIn; nlinarith [ue_s01_mem_Icc (3 / 8) (1 / 2) t]
    have ha_lo : 0 ≤ ue_aIn ρ₀ t := by unfold ue_aIn; nlinarith [ue_s01_mem_Icc (3 / 8) (1 / 2) t]
    have h_at : ue_aIn ρ₀ t * ue_sSh t ≤ 1 / 4 := by rw [hs]; nlinarith
    have hc0_bd : 0 ≤ ue_c0 t ∧ ue_c0 t ≤ 1 / 2 := by
      unfold ue_c0
      have h1 := ue_s01_mem_Icc (1 / 2) (5 / 8) t
      have h2 := ue_s01_mem_Icc (1 / 8) (1 / 4) t
      exact ⟨by nlinarith, by nlinarith⟩
    have hsin_pos : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
    have hsin_le : Real.sin α₀ ≤ 1 / 200 := (Real.sin_le hα0.le).trans hα200
    have hc1_bd : 0 ≤ ue_c1 α₀ t ∧ ue_c1 α₀ t ≤ 1 / 200 := by
      unfold ue_c1
      have h1 := ue_s01_mem_Icc (1 / 4) (3 / 8) t
      exact ⟨by nlinarith, by nlinarith⟩
    have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
    have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
    have hsq : ‖(ue_aIn ρ₀ t * ue_sSh t) • v + WithLp.toLp 2 ![ue_c0 t, ue_c1 α₀ t]‖ ^ 2 ≤ 1 := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hx : |(ue_aIn ρ₀ t * ue_sSh t) * v 0 + ue_c0 t| ≤ 3 / 4 := by
        rw [abs_le]; constructor <;> nlinarith [(abs_le.mp hv0).1, (abs_le.mp hv0).2]
      have hy : |(ue_aIn ρ₀ t * ue_sSh t) * v 1 + ue_c1 α₀ t| ≤ 3 / 8 := by
        rw [abs_le]; constructor <;> nlinarith [(abs_le.mp hv1).1, (abs_le.mp hv1).2]
      have hx2 : ((ue_aIn ρ₀ t * ue_sSh t) * v 0 + ue_c0 t) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((ue_aIn ρ₀ t * ue_sSh t) * v 0 + ue_c0 t)]
      have hy2 : ((ue_aIn ρ₀ t * ue_sSh t) * v 1 + ue_c1 α₀ t) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((ue_aIn ρ₀ t * ue_sSh t) * v 1 + ue_c1 α₀ t)]
      nlinarith
    nlinarith [norm_nonneg ((ue_aIn ρ₀ t * ue_sSh t) • v + WithLp.toLp 2 ![ue_c0 t, ue_c1 α₀ t])]

private lemma ue_detourV_norm_le_near {α₀ ρ₀ ε : ℝ}
    (hα0 : 0 < α₀) (hα200 : α₀ ≤ 1 / 200) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (t : ℝ) {v : Euc2} (hv : ‖v‖ ≤ 1 + ε) :
    ‖ue_detourV α₀ ρ₀ t v‖ ≤ 1 + ε := by
  rw [ue_detourV_eq_affine (by linarith)]
  have hat := ue_aTot_bounds hρ0 hρ1 t
  by_cases ht : 5 / 8 ≤ t
  · have hc0 : ue_c0 t = 0 := by unfold ue_c0; rw [ue_s01_one (by norm_num) ht]; ring
    have hc1 : ue_c1 α₀ t = 0 := by unfold ue_c1; rw [ue_s01_one (by norm_num) (by linarith)]; ring
    have hzero : (WithLp.toLp 2 ![ue_c0 t, ue_c1 α₀ t] : Euc2) = 0 := by
      rw [hc0, hc1]; ext i; fin_cases i <;> simp
    rw [hzero, add_zero, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg v]
  · push Not at ht
    have hs : ue_sSh t = 1 / 4 := by unfold ue_sSh; rw [ue_s01_zero (by norm_num) (by linarith)]; ring
    have ha_hi : ue_aIn ρ₀ t ≤ 1 := by unfold ue_aIn; nlinarith [ue_s01_mem_Icc (3 / 8) (1 / 2) t]
    have ha_lo : 0 ≤ ue_aIn ρ₀ t := by unfold ue_aIn; nlinarith [ue_s01_mem_Icc (3 / 8) (1 / 2) t]
    have h_at : ue_aIn ρ₀ t * ue_sSh t ≤ 1 / 4 := by rw [hs]; nlinarith
    have hc0_bd : 0 ≤ ue_c0 t ∧ ue_c0 t ≤ 1 / 2 := by
      unfold ue_c0
      have h1 := ue_s01_mem_Icc (1 / 2) (5 / 8) t
      have h2 := ue_s01_mem_Icc (1 / 8) (1 / 4) t
      exact ⟨by nlinarith, by nlinarith⟩
    have hsin_pos : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
    have hsin_le : Real.sin α₀ ≤ 1 / 200 := (Real.sin_le hα0.le).trans hα200
    have hc1_bd : 0 ≤ ue_c1 α₀ t ∧ ue_c1 α₀ t ≤ 1 / 200 := by
      unfold ue_c1
      have h1 := ue_s01_mem_Icc (1 / 4) (3 / 8) t
      exact ⟨by nlinarith, by nlinarith⟩
    have hv0 : |v 0| ≤ 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans (by linarith)
    have hv1 : |v 1| ≤ 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans (by linarith)
    have hsq : ‖(ue_aIn ρ₀ t * ue_sSh t) • v + WithLp.toLp 2 ![ue_c0 t, ue_c1 α₀ t]‖ ^ 2 ≤ 1 := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hx : |(ue_aIn ρ₀ t * ue_sSh t) * v 0 + ue_c0 t| ≤ 7 / 8 := by
        rw [abs_le]; constructor <;> nlinarith [(abs_le.mp hv0).1, (abs_le.mp hv0).2]
      have hy : |(ue_aIn ρ₀ t * ue_sSh t) * v 1 + ue_c1 α₀ t| ≤ 3 / 8 := by
        rw [abs_le]; constructor <;> nlinarith [(abs_le.mp hv1).1, (abs_le.mp hv1).2]
      have hx2 : ((ue_aIn ρ₀ t * ue_sSh t) * v 0 + ue_c0 t) ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((ue_aIn ρ₀ t * ue_sSh t) * v 0 + ue_c0 t)]
      have hy2 : ((ue_aIn ρ₀ t * ue_sSh t) * v 1 + ue_c1 α₀ t) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((ue_aIn ρ₀ t * ue_sSh t) * v 1 + ue_c1 α₀ t)]
      nlinarith
    have hle1 : ‖(ue_aIn ρ₀ t * ue_sSh t) • v + WithLp.toLp 2 ![ue_c0 t, ue_c1 α₀ t]‖ ≤ 1 := by
      nlinarith [norm_nonneg ((ue_aIn ρ₀ t * ue_sSh t) • v + WithLp.toLp 2 ![ue_c0 t, ue_c1 α₀ t])]
    linarith

private lemma ue_detourV_ne_zero {α₀ ρ₀ : ℝ}
    (hα0 : 0 < α₀) (hα200 : α₀ ≤ 1 / 200) (hρ0 : 0 < ρ₀) (hρ_sin : ρ₀ ≤ Real.sin α₀ / 8)
    (t : ℝ) {v : Euc2} (hv : ‖v‖ ≤ 1) (hv1 : v 1 ≠ 0) :
    ue_detourV α₀ ρ₀ t v ≠ 0 := by
  have hsin_pos : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
  have hsin_le : Real.sin α₀ ≤ 1 / 200 := (Real.sin_le hα0.le).trans hα200
  have hρ1 : ρ₀ ≤ 1 := by linarith
  rw [ue_detourV_eq_affine (by linarith)]
  have hat := ue_aTot_bounds hρ0 hρ1 t
  intro h0
  by_cases ht1 : 3 / 8 ≤ t
  · have hc1 : ue_c1 α₀ t = 0 := by unfold ue_c1; rw [ue_s01_one (by norm_num) ht1]; ring
    have h1 := congrArg (fun w : Euc2 => w 1) h0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
      PiLp.zero_apply, hc1, add_zero] at h1
    exact mul_ne_zero (by linarith) hv1 h1
  · push Not at ht1
    by_cases ht2 : 1 / 4 ≤ t
    · have hc0 : ue_c0 t = 1 / 2 := by
        unfold ue_c0
        rw [ue_s01_zero (by norm_num) (by linarith), ue_s01_one (by norm_num) ht2]; ring
      have hs : ue_sSh t = 1 / 4 := by unfold ue_sSh; rw [ue_s01_zero (by norm_num) (by linarith)]; ring
      have ha_hi : ue_aIn ρ₀ t ≤ 1 := by unfold ue_aIn; nlinarith [ue_s01_mem_Icc (3 / 8) (1 / 2) t]
      have ha_lo : 0 ≤ ue_aIn ρ₀ t := by unfold ue_aIn; nlinarith [ue_s01_mem_Icc (3 / 8) (1 / 2) t]
      have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
      have h1 := congrArg (fun w : Euc2 => w 0) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        PiLp.zero_apply, hc0, hs] at h1
      nlinarith [(abs_le.mp hv0).1, (abs_le.mp hv0).2]
    · push Not at ht2
      have hc1 : ue_c1 α₀ t = Real.sin α₀ := by unfold ue_c1; rw [ue_s01_zero (by norm_num) ht2.le]; ring
      have ha : ue_aIn ρ₀ t = ρ₀ := by unfold ue_aIn; rw [ue_s01_zero (by norm_num) (by linarith)]; ring
      have hs : ue_sSh t = 1 / 4 := by unfold ue_sSh; rw [ue_s01_zero (by norm_num) (by linarith)]; ring
      have hv1_le : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
      have h1 := congrArg (fun w : Euc2 => w 1) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
        PiLp.zero_apply, hc1, ha, hs] at h1
      nlinarith [(abs_le.mp hv1_le).1, (abs_le.mp hv1_le).2]

private lemma ue_aIn_contDiff (ρ₀ : ℝ) : ContDiff ℝ ∞ (ue_aIn ρ₀) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_const.sub (ue_s01_contDiff _ _)))

private lemma ue_sSh_contDiff : ContDiff ℝ ∞ ue_sSh :=
  contDiff_const.sub (contDiff_const.mul (contDiff_const.sub (ue_s01_contDiff _ _)))

private lemma ue_c0_contDiff : ContDiff ℝ ∞ ue_c0 :=
  (contDiff_const.mul (contDiff_const.sub (ue_s01_contDiff _ _))).mul (ue_s01_contDiff _ _)

private lemma ue_c1_contDiff (α₀ : ℝ) : ContDiff ℝ ∞ (ue_c1 α₀) :=
  contDiff_const.mul (contDiff_const.sub (ue_s01_contDiff _ _))

private lemma ue_detourH_contDiffOn {r₀ r₁ α₀ ρ₀ : ℝ} :
    ContDiffOn ℝ ∞ (ue_detourH r₀ r₁ α₀ ρ₀) {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} := by
  have ht_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => (‖euc4FstCLM z‖ - r₀) / (r₁ - r₀))
      {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} := fun z hz =>
    ((((contDiffAt_norm (𝕜 := ℝ) (norm_pos_iff.mp hz)).comp z euc4FstCLM.contDiff.contDiffAt).sub
      contDiffAt_const).div_const _).contDiffWithinAt
  have hEq : ue_detourH r₀ r₁ α₀ ρ₀ =
      euc2ProdToEuc4 ∘ fun z : Euc4 =>
        (euc4FstCLM z, (fun p : ℝ × Euc2 => ue_detourV α₀ ρ₀ p.1 p.2)
          ((‖euc4FstCLM z‖ - r₀) / (r₁ - r₀), euc4SndCLM z)) := by
    funext z; rfl
  rw [hEq]
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn (euc4FstCLM.contDiff.contDiffOn.prodMk
    ((ue_detourV_contDiff α₀ ρ₀).comp_contDiffOn (ht_cd.prodMk euc4SndCLM.contDiff.contDiffOn)))

private lemma ue_detourH_injOn {r₀ r₁ α₀ ρ₀ : ℝ} (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) :
    Set.InjOn (ue_detourH r₀ r₁ α₀ ρ₀)
      {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have hf := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
  have hs := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
  simp only [ue_detourH, euc4ToEuc2Prod_euc2ProdToEuc4] at hf hs
  rw [hf, ue_detourV_eq_affine hz₁.2, ue_detourV_eq_affine hz₂.2] at hs
  have hsc := add_right_cancel hs
  have ha_pos : 0 < ue_aIn ρ₀ ((‖(euc4ToEuc2Prod z₂).1‖ - r₀) / (r₁ - r₀)) *
      ue_sSh ((‖(euc4ToEuc2Prod z₂).1‖ - r₀) / (r₁ - r₀)) :=
    by linarith [(ue_aTot_bounds hρ0 hρ1 ((‖(euc4ToEuc2Prod z₂).1‖ - r₀) / (r₁ - r₀))).1]
  have hv : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 :=
    smul_right_injective Euc2 ha_pos.ne' hsc
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hf hv]

private lemma ue_detourH_bij_fderiv {r₀ r₁ α₀ ρ₀ : ℝ} (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1)
    {z : Euc4} (hu : 0 < ‖(euc4ToEuc2Prod z).1‖) (hv : ‖(euc4ToEuc2Prod z).2‖ < 3 / 2) :
    Function.Bijective (fderiv ℝ (ue_detourH r₀ r₁ α₀ ρ₀) z) := by
  have hOpen1 : IsOpen {w : Euc4 | 0 < ‖(euc4ToEuc2Prod w).1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
  let t_of (u : Euc2) : ℝ := (‖u‖ - r₀) / (r₁ - r₀)
  let a_of (u : Euc2) : ℝ := ue_aIn ρ₀ (t_of u) * ue_sSh (t_of u)
  let c_of (u : Euc2) : Euc2 :=
    ue_c0 (t_of u) • WithLp.toLp 2 ![(1 : ℝ), 0] + ue_c1 α₀ (t_of u) • WithLp.toLp 2 ![(0 : ℝ), 1]
  have hc_of_eq : ∀ u : Euc2, c_of u = WithLp.toLp 2 ![ue_c0 (t_of u), ue_c1 α₀ (t_of u)] := fun u => by
    ext i; fin_cases i <;> simp [c_of]
  let F_loc : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 (euc4FstCLM w, a_of (euc4FstCLM w) • euc4SndCLM w + c_of (euc4FstCLM w))
  let G_loc : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 (euc4FstCLM w, (a_of (euc4FstCLM w))⁻¹ • (euc4SndCLM w - c_of (euc4FstCLM w)))
  have hO : IsOpen {w : Euc4 | 0 < ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).2‖ < 3 / 2} :=
    hOpen1.inter (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
  have hEq_ev : ue_detourH r₀ r₁ α₀ ρ₀ =ᶠ[𝓝 z] F_loc := by
    filter_upwards [hO.mem_nhds ⟨hu, hv⟩] with w hw
    unfold ue_detourH F_loc; dsimp only
    congr 1; refine Prod.ext rfl ?_
    rw [ue_detourV_eq_affine hw.2, hc_of_eq]; rfl
  have ht_at : ∀ u : Euc2, 0 < ‖u‖ → ContDiffAt ℝ ∞ t_of u := fun u hu' =>
    ((contDiffAt_norm (𝕜 := ℝ) (norm_pos_iff.mp hu')).sub contDiffAt_const).div_const _
  have ha_at : ∀ u : Euc2, 0 < ‖u‖ → ContDiffAt ℝ ∞ a_of u := fun u hu' =>
    ((ue_aIn_contDiff ρ₀).contDiffAt.comp u (ht_at u hu')).mul
      (ue_sSh_contDiff.contDiffAt.comp u (ht_at u hu'))
  have hc_at : ∀ u : Euc2, 0 < ‖u‖ → ContDiffAt ℝ ∞ c_of u := fun u hu' =>
    ((ue_c0_contDiff.contDiffAt.comp u (ht_at u hu')).smul contDiffAt_const).add
      (((ue_c1_contDiff α₀).contDiffAt.comp u (ht_at u hu')).smul contDiffAt_const)
  have hF_cd : ContDiffAt ℝ ∞ F_loc z := by
    have h1 := (ha_at _ hu).comp z euc4FstCLM.contDiff.contDiffAt
    have h2 := (hc_at _ hu).comp z euc4FstCLM.contDiff.contDiffAt
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp z
      (euc4FstCLM.contDiff.contDiffAt.prodMk ((h1.smul euc4SndCLM.contDiff.contDiffAt).add h2))
  have hFz_u : (euc4ToEuc2Prod (F_loc z)).1 = (euc4ToEuc2Prod z).1 := by
    dsimp only [F_loc]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  have hG_cd : ContDiffAt ℝ ∞ G_loc (F_loc z) := by
    have huF : 0 < ‖(euc4ToEuc2Prod (F_loc z)).1‖ := by rwa [hFz_u]
    have ha_ne : a_of (euc4ToEuc2Prod (F_loc z)).1 ≠ 0 := by
      dsimp only [a_of]; linarith [(ue_aTot_bounds hρ0 hρ1 (t_of (euc4ToEuc2Prod (F_loc z)).1)).1]
    have h1 := ((ha_at _ huF).inv ha_ne).comp (F_loc z) euc4FstCLM.contDiff.contDiffAt
    have h2 := (hc_at _ huF).comp (F_loc z) euc4FstCLM.contDiff.contDiffAt
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp (F_loc z)
      (euc4FstCLM.contDiff.contDiffAt.prodMk (h1.smul (euc4SndCLM.contDiff.contDiffAt.sub h2)))
  have hGF : G_loc ∘ F_loc = id := by
    funext w; dsimp only [Function.comp_apply, id_eq, G_loc, F_loc]
    have hfst : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM w, a_of (euc4FstCLM w) • euc4SndCLM w + c_of (euc4FstCLM w))) =
        euc4FstCLM w := by change (euc4ToEuc2Prod _).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM w, a_of (euc4FstCLM w) • euc4SndCLM w + c_of (euc4FstCLM w))) =
        a_of (euc4FstCLM w) • euc4SndCLM w + c_of (euc4FstCLM w) := by
      change (euc4ToEuc2Prod _).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hfst, hsnd, add_sub_cancel_right, smul_smul]
    have ha_ne : a_of (euc4FstCLM w) ≠ 0 := by dsimp only [a_of]; linarith [(ue_aTot_bounds hρ0 hρ1 (t_of (euc4FstCLM w))).1]
    rw [inv_mul_cancel₀ ha_ne, one_smul]; exact euc2ProdToEuc4_euc4ToEuc2Prod w
  have hFG : F_loc ∘ G_loc = id := by
    funext w; dsimp only [Function.comp_apply, id_eq, G_loc, F_loc]
    have hfst : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM w, (a_of (euc4FstCLM w))⁻¹ • (euc4SndCLM w - c_of (euc4FstCLM w)))) =
        euc4FstCLM w := by change (euc4ToEuc2Prod _).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM w, (a_of (euc4FstCLM w))⁻¹ • (euc4SndCLM w - c_of (euc4FstCLM w)))) =
        (a_of (euc4FstCLM w))⁻¹ • (euc4SndCLM w - c_of (euc4FstCLM w)) := by
      change (euc4ToEuc2Prod _).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hfst, hsnd, smul_smul]
    have ha_ne : a_of (euc4FstCLM w) ≠ 0 := by dsimp only [a_of]; linarith [(ue_aTot_bounds hρ0 hρ1 (t_of (euc4FstCLM w))).1]
    rw [mul_inv_cancel₀ ha_ne, one_smul, sub_add_cancel]; exact euc2ProdToEuc4_euc4ToEuc2Prod w
  rw [hEq_ev.fderiv_eq]
  have hdF : DifferentiableAt ℝ F_loc z := hF_cd.differentiableAt (by simp)
  have hdG : DifferentiableAt ℝ G_loc (F_loc z) := hG_cd.differentiableAt (by simp)
  have hcomp1 := fderiv_comp z hdG hdF
  rw [hGF, fderiv_id] at hcomp1
  have hG_Fz : G_loc (F_loc z) = z := congrFun hGF z
  have hcomp2 := fderiv_comp (F_loc z) (hG_Fz.symm ▸ hdF) hdG
  rw [hFG, fderiv_id, hG_Fz] at hcomp2
  constructor
  · intro x y hxy
    have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hcomp1
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp1
    calc x = (fderiv ℝ G_loc (F_loc z)) ((fderiv ℝ F_loc z) x) := by simpa using hx
      _ = (fderiv ℝ G_loc (F_loc z)) ((fderiv ℝ F_loc z) y) := by rw [hxy]
      _ = y := by simpa using hy.symm
  · intro y
    refine ⟨(fderiv ℝ G_loc (F_loc z)) y, ?_⟩
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp2
    simpa using hy.symm

private lemma ue_detourH_props {r₀ r₁ α₀ ρ₀ : ℝ}
    (_hr : r₀ < r₁) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) :
    ContDiffOn ℝ ∞ (ue_detourH r₀ r₁ α₀ ρ₀) {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} ∧
    Set.InjOn (ue_detourH r₀ r₁ α₀ ρ₀)
      {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} ∧
    (∀ z : Euc4, 0 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).2‖ < 3 / 2 →
      Function.Bijective (fderiv ℝ (ue_detourH r₀ r₁ α₀ ρ₀) z)) :=
  ⟨ue_detourH_contDiffOn, ue_detourH_injOn hρ0 hρ1, fun _ hu hv => ue_detourH_bij_fderiv hρ0 hρ1 hu hv⟩

set_option maxHeartbeats 2400000 in
/-- **4-Band Detour Collar Gluer (`uniEng_glue_detourCap`)**:
Given `S : SmoothModelSurfaceStage4D b` and a contracted cap `C_sh : SmoothCap4D (S.subStage α₀ ρ₀).b`
matching `(S.subStage α₀ ρ₀).baseMap` on `r_col ≤ ‖p.1‖` with open interior disjoint from `range b.map`,
glues `C_sh` onto `S.baseMap` along `r_lo < ‖p.1‖ ≤ 1` via `ue_detourH`, returning `C_out : SmoothCap4D b`
whose:
1. full framing lies in `range C_sh.disc.framing` or `S.baseMap (handleToEuc4 q)` (`r_lo ≤ ‖q.1‖`),
2. open interior lies in `C_sh`'s open interior or `S.baseMap (handleToEuc4 q)` (`r_lo ≤ ‖q.1‖ < 1`),
3. every nonzero shift `C_out.subCap α ρ_s` (`α ≠ 0`, `ρ_s ≤ |sin α| / 4`) lies in
   `range C_sh.disc.framing` or `S.baseMap (handleToEuc4 q)` with `r_lo ≤ ‖q.1‖` and `q.2.1 ≠ 0`! -/
theorem uniEng_glue_detourCap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {α₀ ρ₀ : ℝ} (hα₀0 : 0 < α₀) (hα₀200 : α₀ ≤ 1 / 200)
    (hρ₀0 : 0 < ρ₀) (hρ₀sin : ρ₀ ≤ Real.sin α₀ / 8)
    (hα₀abs : |α₀| ≤ 1 / 200) (hα₀16 : |α₀| ≤ 1 / 16) (hρ₀32 : ρ₀ ≤ 1 / 32)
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
        ∃ q : StandardHandle, r_lo ≤ ‖(q.1 : Euc2)‖ ∧ ‖(q.1 : Euc2)‖ = ‖(p.1 : Euc2)‖ ∧
          C_out.disc.framing p = S.baseMap (handleToEuc4 q)) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ < 1 →
        C_out.disc.framing p ∈ C_sh.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} ∨
        ∃ q : StandardHandle, r_lo ≤ ‖(q.1 : Euc2)‖ ∧ ‖(q.1 : Euc2)‖ < 1 ∧
          C_out.disc.framing p = S.baseMap (handleToEuc4 q)) ∧
      (∀ {α ρ_s : ℝ} (_hα0 : 0 < |α|) (hα16 : |α| ≤ 1 / 16)
        (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin α| / 4),
        ∀ y ∈ Set.range (C_out.subCap hα16 hρs0 (fplus_rho_le_32 hα16 hρs)).disc.framing,
          y ∈ Set.range C_sh.disc.framing ∨
          ∃ q : StandardHandle, r_lo ≤ ‖(q.1 : Euc2)‖ ∧ q.2.1 ≠ 0 ∧
            y = S.baseMap (handleToEuc4 q)) := by
  classical
  have hInPunc : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ →
      p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun p hp j => by
    by_contra hlt; push Not at hlt
    linarith [punctureBall_norm_lt_quarter S.genus_pos j hlt.le]
  have hρ₀1 : ρ₀ ≤ 1 := hρ₀32.trans (by norm_num)
  let r₀ : ℝ := r_lo + (1 - r_lo) / 8
  let r₁ : ℝ := 1 - (1 - r_lo) / 8
  let r_mid : ℝ := r₀ + (r₁ - r₀) / 16
  have hr0_gt : r_lo < r₀ := by dsimp [r₀]; linarith
  have hr0_r1 : r₀ < r₁ := by dsimp [r₀, r₁]; linarith
  have hr1_lt : r₁ < 1 := by dsimp [r₁]; linarith
  have hrmid_gt : r₀ < r_mid := by dsimp [r_mid]; linarith
  have hrmid_lt : r_mid < r₀ + (r₁ - r₀) / 8 := by dsimp [r_mid]; linarith
  have hrmid_lt1 : r_mid < 1 := by dsimp [r_mid, r₀, r₁]; linarith
  -- Choose thickening `ε_s` around the collar annulus `{r_lo ≤ ‖u‖ ≤ 1} × ClosedD2` inside `S.baseOpenDom`.
  let K_ann : Set Euc4 :=
    euc2ProdToEuc4 '' ({u : Euc2 | r_lo ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ ClosedD2)
  have hKann_cpt : IsCompact K_ann := by
    have hA_cl : IsClosed {u : Euc2 | r_lo ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hA_cpt : IsCompact {u : Euc2 | r_lo ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
      (isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset hA_cl (fun u hu => mem_closedBall_zero_iff.mpr hu.2)
    exact (hA_cpt.prod (isCompact_closedBall (0 : Euc2) 1)).image contDiff_euc2ProdToEuc4.continuous
  have hKann_dom : K_ann ⊆ S.baseOpenDom := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨hlo, hhi⟩, hv⟩, rfl⟩
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hhi⟩, ⟨v, hv⟩)
    exact S.base_subset_dom ⟨p, hInPunc p (by change (1 / 2 : ℝ) ≤ ‖u‖; linarith), rfl⟩
  obtain ⟨ε_dom, hεdom_pos, hεdom_th⟩ :=
    hKann_cpt.exists_thickening_subset_open S.isOpen_baseOpenDom hKann_dom
  let ε_s : ℝ := min (min (ε_dom / 4) (1 / 8)) ((r₀ - r_lo) / 4)
  have hεs_pos : 0 < ε_s := lt_min (lt_min (by positivity) (by norm_num)) (by linarith)
  have hεs_dom : 2 * ε_s < ε_dom := by
    have h1 : ε_s ≤ ε_dom / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hεs_8 : ε_s ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hεs_r0 : ε_s ≤ (r₀ - r_lo) / 4 := min_le_right _ _
  have hAnn_dom : ∀ u v : Euc2, r_lo ≤ ‖u‖ → ‖u‖ ≤ 1 + ε_s → ‖v‖ ≤ 1 + ε_s →
      euc2ProdToEuc4 (u, v) ∈ S.baseOpenDom := by
    intro u v hu_lo hu_hi hv_hi
    refine hεdom_th (Metric.mem_thickening_iff.mpr ?_)
    let u₀ : Euc2 := if ‖u‖ ≤ 1 then u else ‖u‖⁻¹ • u
    let v₀ : Euc2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hu_pos : 0 < ‖u‖ := by linarith
    have hu₀_mem : r_lo ≤ ‖u₀‖ ∧ ‖u₀‖ ≤ 1 := by
      dsimp only [u₀]; split_ifs with h
      · exact ⟨hu_lo, h⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
        exact ⟨hrlo_lt.le, le_rfl⟩
    have hv₀_mem : v₀ ∈ ClosedD2 := by
      dsimp only [v₀]; rw [mem_closedBall_zero_iff]; split_ifs with h
      · exact h
      · have hvp : 0 < ‖v‖ := by linarith [not_le.mp h]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le), inv_mul_cancel₀ hvp.ne']
    refine ⟨euc2ProdToEuc4 (u₀, v₀), ⟨(u₀, v₀), ⟨hu₀_mem, hv₀_mem⟩, rfl⟩, ?_⟩
    have hdu : ‖u - u₀‖ ≤ ε_s := by
      dsimp only [u₀]; split_ifs with h
      · rw [sub_self, norm_zero]; exact hεs_pos.le
      · have hsub : u - ‖u‖⁻¹ • u = (1 - ‖u‖⁻¹) • u := by rw [sub_smul, one_smul]
        have hpos : 0 ≤ 1 - ‖u‖⁻¹ := sub_nonneg.mpr ((inv_le_one_iff₀.mpr (Or.inr (le_of_not_ge h))))
        rw [hsub, norm_smul, Real.norm_of_nonneg hpos, sub_mul, one_mul, inv_mul_cancel₀ hu_pos.ne']
        linarith
    have hdv : ‖v - v₀‖ ≤ ε_s := by
      dsimp only [v₀]; split_ifs with h
      · rw [sub_self, norm_zero]; exact hεs_pos.le
      · have hvp : 0 < ‖v‖ := by linarith [not_le.mp h]
        have hsub : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
        have hpos : 0 ≤ 1 - ‖v‖⁻¹ := sub_nonneg.mpr ((inv_le_one_iff₀.mpr (Or.inr (le_of_not_ge h))))
        rw [hsub, norm_smul, Real.norm_of_nonneg hpos, sub_mul, one_mul, inv_mul_cancel₀ hvp.ne']
        linarith
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((norm_euc2ProdToEuc4_sub_le u v u₀ v₀).trans (add_le_add hdu hdv)) (by linarith)
  -- Smooth radial clamps `sq_u` (clamping `‖u‖ > 1` into `(r_lo, 1 + ε_s]`) and `sq_v` (into `‖v‖ ≤ 1 + ε_s`).
  let sq_u : Euc2 → Euc2 := fun u =>
    let s := ue_s01 (1 + ε_s / 2) (1 + ε_s) ‖u‖
    ((1 - s) + s * ((1 + ε_s) / ‖u‖)) • u
  let sq_v : Euc2 → Euc2 := fun v =>
    let s := ue_s01 ((1 + ε_s / 2) ^ 2) ((1 + ε_s) ^ 2) (‖v‖ ^ 2)
    (1 - s) • v
  have hsqu_cd : ContDiffOn ℝ ∞ sq_u {u : Euc2 | r_lo < ‖u‖} := by
    intro u hu
    have hu' : r_lo < ‖u‖ := hu
    have hne : u ≠ 0 := norm_pos_iff.mp (by linarith)
    have hn : ContDiffAt ℝ ∞ (fun w : Euc2 => ‖w‖) u := contDiffAt_norm (𝕜 := ℝ) hne
    have hs : ContDiffAt ℝ ∞ (fun w : Euc2 => ue_s01 (1 + ε_s / 2) (1 + ε_s) ‖w‖) u :=
      (ue_s01_contDiff _ _).contDiffAt.comp u hn
    have hdiv : ContDiffAt ℝ ∞ (fun w : Euc2 => (1 + ε_s) / ‖w‖) u :=
      contDiffAt_const.div hn (by linarith)
    exact (((contDiffAt_const.sub hs).add (hs.mul hdiv)).smul contDiffAt_id).contDiffWithinAt
  have hsqv_cd : ContDiff ℝ ∞ sq_v := by
    have hsq : ContDiff ℝ ∞ (fun v : Euc2 => ‖v‖ ^ 2) := by
      have : (fun v : Euc2 => ‖v‖ ^ 2) = fun v : Euc2 => (v 0) ^ 2 + (v 1) ^ 2 := funext euc2_norm_sq_expand
      rw [this]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    exact (contDiff_const.sub ((ue_s01_contDiff _ _).comp hsq)).smul contDiff_id
  have hsqu_id : ∀ u : Euc2, r_lo < ‖u‖ → ‖u‖ ≤ 1 + ε_s / 2 → sq_u u = u := fun u _ hhi => by
    dsimp only [sq_u]
    rw [ue_s01_zero (by linarith) hhi]; simp
  have hsqv_id : ∀ v : Euc2, ‖v‖ ≤ 1 + ε_s / 2 → sq_v v = v := fun v hhi => by
    dsimp only [sq_v]
    have hle : ‖v‖ ^ 2 ≤ (1 + ε_s / 2) ^ 2 := by nlinarith [norm_nonneg v]
    rw [ue_s01_zero (by nlinarith) hle]; simp
  have hsqu_bd : ∀ u : Euc2, r_lo < ‖u‖ → r_lo < ‖sq_u u‖ ∧ ‖sq_u u‖ ≤ 1 + ε_s := by
    intro u hu
    have hup : 0 < ‖u‖ := by linarith
    dsimp only [sq_u]
    set s := ue_s01 (1 + ε_s / 2) (1 + ε_s) ‖u‖
    have hs := ue_s01_mem_Icc (1 + ε_s / 2) (1 + ε_s) ‖u‖
    have hcoef_pos : 0 ≤ (1 - s) + s * ((1 + ε_s) / ‖u‖) :=
      add_nonneg (by linarith [hs.2]) (mul_nonneg hs.1 (div_nonneg (by linarith) hup.le))
    have hnorm : ‖((1 - s) + s * ((1 + ε_s) / ‖u‖)) • u‖ = (1 - s) * ‖u‖ + s * (1 + ε_s) := by
      rw [norm_smul, Real.norm_of_nonneg hcoef_pos, add_mul, mul_assoc, div_mul_cancel₀ _ hup.ne']
    rw [hnorm]
    by_cases h1 : ‖u‖ ≤ 1 + ε_s
    · exact ⟨by nlinarith, by nlinarith⟩
    · have hs1 : s = 1 := ue_s01_one (by linarith) (le_of_not_ge h1)
      rw [hs1]; constructor <;> linarith
  have hsqv_bd : ∀ v : Euc2, ‖sq_v v‖ ≤ 1 + ε_s := by
    intro v; dsimp only [sq_v]
    by_cases h : ‖v‖ ≤ 1 + ε_s
    · have hs := ue_s01_mem_Icc ((1 + ε_s / 2) ^ 2) ((1 + ε_s) ^ 2) (‖v‖ ^ 2)
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg v]
    · have hs1 : ue_s01 ((1 + ε_s / 2) ^ 2) ((1 + ε_s) ^ 2) (‖v‖ ^ 2) = 1 :=
        ue_s01_one (by nlinarith) (by nlinarith [norm_nonneg v])
      rw [hs1, sub_self, zero_smul, norm_zero]; linarith
  -- Paste inner cap `F_in` and outer detour collar `F_out` across `r_mid`:
  let F_in : Euc4 → M := fun z =>
    C_sh.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ue_softClamp ((1 / 4 : ℝ) • sq_v (euc4ToEuc2Prod z).2)))
  let G_out : Euc4 → Euc4 := fun z =>
    ue_detourH r₀ r₁ α₀ ρ₀ (euc2ProdToEuc4 (sq_u (euc4ToEuc2Prod z).1, sq_v (euc4ToEuc2Prod z).2))
  let F_out : Euc4 → M := S.baseMap ∘ G_out
  let extM : Euc4 → M := fun z => if ‖(euc4ToEuc2Prod z).1‖ < r_mid then F_in z else F_out z
  have hOverlap : ∀ z : Euc4, r_lo < ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ < r₀ + (r₁ - r₀) / 8 → F_in z = F_out z := by
    intro z hlo hhi
    set u := (euc4ToEuc2Prod z).1
    set v := (euc4ToEuc2Prod z).2
    have hu_lt1 : ‖u‖ < 1 := by linarith
    have hsqu : sq_u u = u := hsqu_id u hlo (by linarith)
    set w := ue_softClamp ((1 / 4 : ℝ) • sq_v v)
    have hw_le1 : ‖w‖ ≤ 1 := (ue_softClamp_norm_le _).trans (by norm_num)
    let p_in : StandardHandle :=
      (⟨u, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨w, mem_closedBall_zero_iff.mpr hw_le1⟩)
    have hFin : F_in z = C_sh.disc.framing p_in := C_sh.disc.extMap_eq p_in
    rw [hFin, hCsh_col p_in (by change r_col ≤ ‖u‖; linarith)]
    have hSub_eq : (S.subStage hα₀abs hρ₀0 hρ₀32).baseMap (handleToEuc4 p_in) =
        S.baseMap (euc2ProdToEuc4 (u, normalStripBlendMap α₀ ρ₀ u w)) := rfl
    rw [hSub_eq, normalStripBlendMap_eq_affine (by linarith)]
    dsimp only [F_out, Function.comp_apply, G_out]
    rw [hsqu]; unfold ue_detourH; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    have ht_le : (‖u‖ - r₀) / (r₁ - r₀) ≤ 1 / 8 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [ue_detourV_eq_sub ht_le (sq_v v)]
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
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ue_softClamp ((1 / 4 : ℝ) • sq_v (euc4ToEuc2Prod z).2))) :=
      contDiff_euc2ProdToEuc4.comp (euc4FstCLM.contDiff.prodMk
        (ue_softClamp_contDiff.comp ((hsqv_cd.comp euc4SndCLM.contDiff).const_smul (1 / 4 : ℝ))))
    exact C_sh.disc.contMDiff_extMap.comp hmap.contMDiff
  have hGout_in : ∀ z : Euc4, r_lo < ‖(euc4ToEuc2Prod z).1‖ → G_out z ∈ S.baseOpenDom := fun z hz => by
    have hsu := hsqu_bd (euc4ToEuc2Prod z).1 hz
    have hsv := hsqv_bd (euc4ToEuc2Prod z).2
    dsimp only [G_out, ue_detourH]; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact hAnn_dom _ _ hsu.1.le hsu.2 (ue_detourV_norm_le_near hα₀0 hα₀200 hρ₀0 hρ₀1 hεs_pos (by linarith) _ hsv)
  have hGout_cd : ContDiffOn ℝ ∞ G_out {z : Euc4 | r_lo < ‖(euc4ToEuc2Prod z).1‖} := by
    have hinner : ContDiffOn ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4 (sq_u (euc4ToEuc2Prod z).1, sq_v (euc4ToEuc2Prod z).2))
        {z : Euc4 | r_lo < ‖(euc4ToEuc2Prod z).1‖} :=
      contDiff_euc2ProdToEuc4.comp_contDiffOn
        ((hsqu_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz).prodMk
          (hsqv_cd.comp euc4SndCLM.contDiff).contDiffOn)
    exact (ue_detourH_props hr0_r1 hρ₀0 hρ₀1).1.comp hinner fun z hz => by
      simp only [Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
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
      ue_softClamp_eq_self (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [mem_closedBall_zero_iff.mp p.2.2])]
    exact C_sh.disc.extMap_eq (p.1, ⟨(1 / 4 : ℝ) • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  have hfr_out_eq : ∀ p : StandardHandle, r_lo < ‖(p.1 : Euc2)‖ →
      extM (handleToEuc4 p) = S.baseMap (ue_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p)) := fun p hp => by
    have h1 : extM (handleToEuc4 p) = F_out (handleToEuc4 p) :=
      (hext_ev_out _ (by simpa [handleToEuc4] using hp)).self_of_nhds
    rw [h1]; dsimp only [F_out, Function.comp_apply, G_out]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hsqu_id p.1.1 hp (by linarith [mem_closedBall_zero_iff.mp p.1.2]),
      hsqv_id p.2.1 (by linarith [mem_closedBall_zero_iff.mp p.2.2])]
  have hDetour_handle : ∀ p : StandardHandle, r_lo < ‖(p.1 : Euc2)‖ →
      ∃ q : StandardHandle, q.1 = p.1 ∧
        q.2.1 = ue_detourV α₀ ρ₀ ((‖(p.1 : Euc2)‖ - r₀) / (r₁ - r₀)) p.2.1 ∧
        handleToEuc4 q = ue_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p) ∧
        q ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun p hp => by
    let q : StandardHandle :=
      (p.1, ⟨ue_detourV α₀ ρ₀ ((‖(p.1 : Euc2)‖ - r₀) / (r₁ - r₀)) p.2.1,
        mem_closedBall_zero_iff.mpr (ue_detourV_norm_le_one hα₀0 hα₀200 hρ₀0 hρ₀1 _
          (mem_closedBall_zero_iff.mp p.2.2))⟩)
    exact ⟨q, rfl, rfl, by unfold ue_detourH; simp [q, handleToEuc4],
      hInPunc q (by change (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖; linarith)⟩
  let frC : C(StandardHandle, M) :=
    ⟨fun p => extM (handleToEuc4 p), hext_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  let disc : CInfFramedDisc b :=
    { framing := frC
      agrees_boundary := fun q => by
        have hq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        change extM (handleToEuc4 q.1) = b.map q
        rw [hfr_out_eq q.1 (by linarith)]
        have ht1 : 7 / 8 ≤ (‖(q.1.1 : Euc2)‖ - r₀) / (r₁ - r₀) := by
          rw [hq1, le_div_iff₀ (by linarith)]; linarith
        have hEqH : ue_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 q.1) = handleToEuc4 q.1 := by
          unfold ue_detourH; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [ue_detourV_eq_id ht1]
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
        · let g_sh : StandardHandle → StandardHandle := fun x =>
            (x.1, ⟨(1 / 4 : ℝ) • x.2.1, by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
              nlinarith [mem_closedBall_zero_iff.mp x.2.2]⟩)
          obtain ⟨V_c, hVc_nhd, hVc_inj⟩ := C_sh.disc.locally_injective (g_sh p)
          have hg_cont : Continuous g_sh := Continuous.prodMk continuous_fst
            (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).const_smul (1 / 4 : ℝ)) _)
          have hO1 : IsOpen {x : StandardHandle | ‖(x.1 : Euc2)‖ < r_mid} :=
            isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
          refine ⟨{x : StandardHandle | ‖(x.1 : Euc2)‖ < r_mid} ∩ g_sh ⁻¹' V_c,
            Filter.inter_mem (hO1.mem_nhds hp) (hg_cont.continuousAt.preimage_mem_nhds hVc_nhd), ?_⟩
          intro x₁ hx₁ x₂ hx₂ hEq
          change extM (handleToEuc4 x₁) = extM (handleToEuc4 x₂) at hEq
          rw [hfr_in_eq x₁ hx₁.1, hfr_in_eq x₂ hx₂.1] at hEq
          have hgEq : g_sh x₁ = g_sh x₂ := hVc_inj hx₁.2 hx₂.2 hEq
          have hfst : (g_sh x₁).1 = (g_sh x₂).1 := congrArg Prod.fst hgEq
          have hsnd : (g_sh x₁).2.1 = (g_sh x₂).2.1 := congrArg (fun a : StandardHandle => a.2.1) hgEq
          exact Prod.ext hfst
            (Subtype.ext (smul_right_injective Euc2 (by norm_num : (1 / 4 : ℝ) ≠ 0) hsnd))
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
          have hHinj := (ue_detourH_props hr0_r1 hρ₀0 hρ₀1).2.1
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
            simp [L, q_p, handleToEuc4, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM]
          have hO : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r₀ + (r₁ - r₀) / 8 ∧ ‖(euc4ToEuc2Prod w).2‖ < 1 + ε_s / 2} :=
            (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
              (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
          have hev_L : extM =ᶠ[𝓝 (handleToEuc4 p)] (C_sh.disc.extMap ∘ L) := by
            filter_upwards [hext_ev_in (handleToEuc4 p) (by simpa [handleToEuc4] using lt_trans hp hrmid_lt),
              hO.mem_nhds ⟨by simpa [handleToEuc4] using lt_trans hp hrmid_lt,
                by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by linarith)⟩] with w hw1 hw2
            rw [hw1]; dsimp only [F_in, Function.comp_apply, L]
            rw [hsqv_id _ hw2.2.le, ue_softClamp_eq_self (by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [hw2.2])]
            rfl
          have hce : (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) =ᶠ[𝓝 (handleToEuc4 p)]
              (chartAt Euc4 (C_sh.disc.extMap (handleToEuc4 q_p)) ∘ C_sh.disc.extMap) ∘ L := by
            have hval : extM (handleToEuc4 p) = C_sh.disc.extMap (handleToEuc4 q_p) := by
              rw [hev_L.self_of_nhds, Function.comp_apply, hLp]
            rw [hval]; exact hev_L.fun_comp _
          change Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p))
          rw [hce.fderiv_eq]
          have hd1 : DifferentiableAt ℝ (chartAt Euc4 (C_sh.disc.extMap (handleToEuc4 q_p)) ∘ C_sh.disc.extMap) (L (handleToEuc4 p)) := by
            rw [hLp]
            exact (contMDiffAt_iff_contDiffAt.mp
              (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
                ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp
                (handleToEuc4 q_p) C_sh.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
          rw [fderiv_comp (handleToEuc4 p) hd1 L.differentiableAt, L.fderiv, hLp]
          have hL_bij : Function.Bijective L := by
            have hLx : ∀ z : Euc4, L z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (1 / 4 : ℝ) • (euc4ToEuc2Prod z).2) :=
              fun _ => rfl
            have hinj : Function.Injective L := fun x y hxy => by
              rw [hLx, hLx] at hxy
              have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hxy
              have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hxy
              simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
              have h2' := smul_right_injective Euc2 (by norm_num : (1 / 4 : ℝ) ≠ 0) h2
              rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y, Prod.ext h1 h2']
            exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
          exact (C_sh.bij_fderiv q_p).comp hL_bij
        · push Not at hp
          have hp_lo : r_lo < ‖(p.1 : Euc2)‖ := by linarith
          have hO : IsOpen {w : Euc4 | r_lo < ‖(euc4ToEuc2Prod w).1‖ ∧
              ‖(euc4ToEuc2Prod w).1‖ < 1 + ε_s / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ < 1 + ε_s / 2} :=
            (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
              ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
                (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
          have hev_H : extM =ᶠ[𝓝 (handleToEuc4 p)] (S.baseMap ∘ ue_detourH r₀ r₁ α₀ ρ₀) := by
            filter_upwards [hext_ev_out (handleToEuc4 p) (by simpa [handleToEuc4] using hp_lo),
              hO.mem_nhds ⟨by simpa [handleToEuc4] using hp_lo,
                by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.1.2) (by linarith),
                by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by linarith)⟩] with w hw1 hw2
            rw [hw1]; dsimp only [F_out, Function.comp_apply, G_out]
            rw [hsqu_id _ hw2.1 hw2.2.1.le, hsqv_id _ hw2.2.2.le, euc2ProdToEuc4_euc4ToEuc2Prod]
          have hHp_dom : ue_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p) ∈ S.baseOpenDom := by
            obtain ⟨q, _, _, hqH, hqpb⟩ := hDetour_handle p hp_lo
            rw [← hqH]; exact S.base_subset_dom ⟨q, hqpb, rfl⟩
          have hval : extM (handleToEuc4 p) = S.baseMap (ue_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p)) :=
            hev_H.self_of_nhds
          have hce : (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) =ᶠ[𝓝 (handleToEuc4 p)]
              (chartAt Euc4 (S.baseMap (ue_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p))) ∘ S.baseMap) ∘ ue_detourH r₀ r₁ α₀ ρ₀ := by
            rw [hval]; exact hev_H.fun_comp _
          change Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p))
          rw [hce.fderiv_eq]
          have hd1 : DifferentiableAt ℝ
              (chartAt Euc4 (S.baseMap (ue_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p))) ∘ S.baseMap)
              (ue_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p)) :=
            (contMDiffAt_iff_contDiffAt.mp
              (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
                ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp
                _ (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hHp_dom)))).differentiableAt (by simp)
          have hOp1 : IsOpen {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} :=
            isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
          have hd2 : DifferentiableAt ℝ (ue_detourH r₀ r₁ α₀ ρ₀) (handleToEuc4 p) :=
            ((ue_detourH_props hr0_r1 hρ₀0 hρ₀1).1.contDiffAt
              (hOp1.mem_nhds (by simpa [handleToEuc4] using lt_trans (by linarith : (0 : ℝ) < r_lo) hp_lo))).differentiableAt (by simp)
          rw [fderiv_comp (handleToEuc4 p) hd1 hd2]
          exact (S.bij_fderiv_baseMap _ hHp_dom).comp
            ((ue_detourH_props hr0_r1 hρ₀0 hρ₀1).2.2 _
              (by simpa [handleToEuc4] using lt_trans (by linarith : (0 : ℝ) < r_lo) hp_lo)
              (by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by norm_num)))
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q_b, hqb⟩
        have hp_lt1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        have hqb' : extM (handleToEuc4 p) = b.map q_b := hqb.symm
        by_cases hlt : ‖(p.1 : Euc2)‖ < r_mid
        · rw [hfr_in_eq p hlt] at hqb'
          exact Set.disjoint_left.mp hCsh_open_b
            ⟨(p.1, ⟨(1 / 4 : ℝ) • p.2.1, by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
              nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩), hp, hqb'⟩ (mem_range_self q_b)
        · push Not at hlt
          rw [hfr_out_eq p (by linarith), ← S.agrees_b q_b] at hqb'
          obtain ⟨q, hq1, _, hqH, hqpb⟩ := hDetour_handle p (by linarith)
          rw [← hqH] at hqb'
          have hqb_pb : q_b.1 ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
            hInPunc q_b.1 (by rw [mem_sphere_zero_iff_norm.mp q_b.2]; norm_num)
          have hInj := isEmbedding_handleToEuc4.injective (S.injOn_base ⟨q, hqpb, rfl⟩ ⟨q_b.1, hqb_pb, rfl⟩ hqb')
          have hp1 : ‖(p.1 : Euc2)‖ = 1 := by
            rw [← hq1, congrArg Prod.fst hInj]; exact mem_sphere_zero_iff_norm.mp q_b.2
          linarith }
  refine ⟨C_out, ?_, ?_, ?_⟩
  · intro p
    by_cases hp : ‖(p.1 : Euc2)‖ < r_mid
    · left; change extM (handleToEuc4 p) ∈ _; rw [hfr_in_eq p hp]; exact mem_range_self _
    · push Not at hp; right
      obtain ⟨q, hq1, _, hqH, _⟩ := hDetour_handle p (by linarith)
      exact ⟨q, by rw [hq1]; linarith, by rw [hq1], by change extM (handleToEuc4 p) = _; rw [hfr_out_eq p (by linarith), hqH]⟩
  · intro p hp1
    by_cases hp : ‖(p.1 : Euc2)‖ < r_mid
    · left; change extM (handleToEuc4 p) ∈ _; rw [hfr_in_eq p hp]
      exact ⟨(p.1, ⟨(1 / 4 : ℝ) • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩), mem_ball_zero_iff.mpr hp1, rfl⟩
    · push Not at hp; right
      obtain ⟨q, hq1, _, hqH, _⟩ := hDetour_handle p (by linarith)
      exact ⟨q, by rw [hq1]; linarith, by rw [hq1]; exact hp1, by change extM (handleToEuc4 p) = _; rw [hfr_out_eq p (by linarith), hqH]⟩
  · intro α ρ_s hα0 hα16 hρs0 hρs y hy
    let hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
    rcases hy with ⟨p, rfl⟩
    set v_s : Euc2 := WithLp.toLp 2 ![ρ_s * p.2.1 0, Real.sin α + ρ_s * p.2.1 1]
    have hvs_le : ‖v_s‖ ≤ 1 := by
      have h1 := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32 (u := torusBaseE0)
        (mem_closedBall_zero_iff.mp p.2.2)
      have h2 := normalStripBlendMap_eq_affine (α := α) (ρ := ρ_s) (u := torusBaseE0) (v := p.2.1)
        (by rw [norm_torusBaseE0]; norm_num)
      rwa [h2] at h1
    have hvs1_ne : v_s 1 ≠ 0 := by
      simp only [v_s, Matrix.cons_val_one]
      exact fplus_affine_y_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
    let p_s : StandardHandle := (p.1, ⟨v_s, mem_closedBall_zero_iff.mpr hvs_le⟩)
    have hsub_eq : (C_out.subCap hα16 hρs0 hρ32).disc.framing p = C_out.disc.framing p_s := by
      rw [← (C_out.subCap hα16 hρs0 hρ32).disc.extMap_eq p, ← C_out.disc.extMap_eq p_s]; rfl
    rw [hsub_eq]
    by_cases hp : ‖(p_s.1 : Euc2)‖ < r_mid
    · left; change extM (handleToEuc4 p_s) ∈ _; rw [hfr_in_eq p_s hp]; exact mem_range_self _
    · push Not at hp; right
      obtain ⟨q, hq1, hq2, hqH, _⟩ := hDetour_handle p_s (by linarith)
      refine ⟨q, by rw [hq1]; linarith, ?_, by change extM (handleToEuc4 p_s) = _; rw [hfr_out_eq p_s (by linarith), hqH]⟩
      rw [hq2]; exact ue_detourV_ne_zero hα₀0 hα₀200 hρ₀0 hρ₀sin _ hvs_le hvs1_ne

end DetourCollarAndGlue

/-! ## Section 3 — Zero-Sites `FramedSurface` → Globally Embedded `SmoothCap4D` -/

section NoSitesCapLift

lemma uniEng_noSites_image_eq (r : FramedSurface) (hempty : r.sites.sites = ∅) :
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
`.first` cap `r₆.cap p` or a genus-0 Stage-6 surface) into a globally framing-injective `SmoothCap4D b`
matching `Φ ∘ r_cap.attachingBoundary.chart ∘ p1bStep3_polarCollarMap η ρ_base sgn ∘ TW` on ALL of
`StandardHandle`, whose every nonzero shift `C.subCap α ρ_s` avoids `Φ '' r_cap.image`! -/
theorem uniEng_noSites_cap_lift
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
      hp_cd.comp hTW_cd.contDiffOn (fun z hz => by
        show |(euc4ToEuc2Prod (TW z)).2 1| < 3 / 2; rw [hTW_snd]; exact hz)
    have hUdom_o : IsOpen U_dom :=
      hbc_cd.continuousOn.isOpen_inter_preimage hUpol_o (hOb_open.prod isOpen_ball)
    have hHandle_dom : handleToEuc4 '' (univ : Set StandardHandle) ⊆ U_dom := by
      rintro _ ⟨p, -, rfl⟩
      have hu : ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ ≤ 1 := by
        rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
      have hv : ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).2‖ ≤ 1 := by
        rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
      have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad hu hv
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
      have hv1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| < 3 / 2 := by
        have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
      refine ⟨hv1, hcl_Ob (mem_closedUnitDisk_iff.mpr (hbd.1.trans hu)), mem_ball_zero_iff.mpr (by linarith [hbd.2.1])⟩
    have hH_cpt : IsCompact (handleToEuc4 '' (univ : Set StandardHandle)) := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      exact isCompact_univ.image isEmbedding_handleToEuc4.continuous
    obtain ⟨δ_sq, hδsq_pos, hδsq_th⟩ := hH_cpt.exists_thickening_subset_open hUdom_o hHandle_dom
    let δ : ℝ := min (δ_sq / 4) (1 / 4)
    have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ_th : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ → z ∈ U_dom := by
      intro z hu hv
      let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
      let u₀ : Euc2 := if ‖u‖ ≤ 1 then u else ‖u‖⁻¹ • u
      let v₀ : Euc2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
      have hu₀ : ‖u₀‖ ≤ 1 := by
        dsimp only [u₀]; split_ifs with h
        · exact h
        · have hup : 0 < ‖u‖ := by linarith [not_le.mp h]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hup.le), inv_mul_cancel₀ hup.ne']
      have hv₀ : ‖v₀‖ ≤ 1 := by
        dsimp only [v₀]; split_ifs with h
        · exact h
        · have hvp : 0 < ‖v‖ := by linarith [not_le.mp h]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le), inv_mul_cancel₀ hvp.ne']
      let p : StandardHandle := (⟨u₀, mem_closedBall_zero_iff.mpr hu₀⟩, ⟨v₀, mem_closedBall_zero_iff.mpr hv₀⟩)
      refine hδsq_th (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p, ⟨p, mem_univ _, rfl⟩, ?_⟩)
      have hdu : ‖u - u₀‖ ≤ δ := by
        dsimp only [u₀]; split_ifs with h
        · rw [sub_self, norm_zero]; exact hδ0.le
        · have hup : 0 < ‖u‖ := by linarith [not_le.mp h]
          have hsub : u - ‖u‖⁻¹ • u = (1 - ‖u‖⁻¹) • u := by rw [sub_smul, one_smul]
          have hpos : 0 ≤ 1 - ‖u‖⁻¹ := sub_nonneg.mpr (inv_le_one_iff₀.mpr (Or.inr (le_of_not_ge h)))
          rw [hsub, norm_smul, Real.norm_of_nonneg hpos, sub_mul, one_mul, inv_mul_cancel₀ hup.ne']; linarith
      have hdv : ‖v - v₀‖ ≤ δ := by
        dsimp only [v₀]; split_ifs with h
        · rw [sub_self, norm_zero]; exact hδ0.le
        · have hvp : 0 < ‖v‖ := by linarith [not_le.mp h]
          have hsub : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
          have hpos : 0 ≤ 1 - ‖v‖⁻¹ := sub_nonneg.mpr (inv_le_one_iff₀.mpr (Or.inr (le_of_not_ge h)))
          rw [hsub, norm_smul, Real.norm_of_nonneg hpos, sub_mul, one_mul, inv_mul_cancel₀ hvp.ne']; linarith
      rw [dist_eq_norm, ← euc2ProdToEuc4_euc4ToEuc2Prod z]
      have h1 : δ + δ < δ_sq := by have : δ ≤ δ_sq / 4 := min_le_left _ _; linarith
      exact lt_of_le_of_lt ((norm_euc2ProdToEuc4_sub_le u v u₀ v₀).trans (add_le_add hdu hdv)) h1
    let sq2 : Euc2 → Euc2 := fun w =>
      (1 - ue_s01 ((1 + δ / 2) ^ 2) ((1 + δ) ^ 2) (‖w‖ ^ 2)) • w
    have hsq2_cd : ContDiff ℝ ∞ sq2 := by
      have hsq : ContDiff ℝ ∞ (fun v : Euc2 => ‖v‖ ^ 2) := by
        have : (fun v : Euc2 => ‖v‖ ^ 2) = fun v : Euc2 => (v 0) ^ 2 + (v 1) ^ 2 := funext euc2_norm_sq_expand
        rw [this]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
      exact (contDiff_const.sub ((ue_s01_contDiff _ _).comp hsq)).smul contDiff_id
    have hsq2_id : ∀ w : Euc2, ‖w‖ ≤ 1 + δ / 2 → sq2 w = w := fun w hw => by
      dsimp only [sq2]
      rw [ue_s01_zero (by nlinarith) (by nlinarith [norm_nonneg w]), sub_zero, one_smul]
    have hsq2_bd : ∀ w : Euc2, ‖sq2 w‖ ≤ 1 + δ := fun w => by
      dsimp only [sq2]
      by_cases h : ‖w‖ ≤ 1 + δ
      · have hs := ue_s01_mem_Icc ((1 + δ / 2) ^ 2) ((1 + δ) ^ 2) (‖w‖ ^ 2)
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith [norm_nonneg w]
      · rw [ue_s01_one (by nlinarith) (by nlinarith [norm_nonneg w]), sub_self, zero_smul, norm_zero]; linarith
    let sq4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (sq2 (euc4ToEuc2Prod z).1, sq2 (euc4ToEuc2Prod z).2)
    have hsq4_cd : ContDiff ℝ ∞ sq4 :=
      contDiff_euc2ProdToEuc4.comp ((hsq2_cd.comp euc4FstCLM.contDiff).prodMk (hsq2_cd.comp euc4SndCLM.contDiff))
    have hsq4_dom : ∀ z : Euc4, sq4 z ∈ U_dom := fun z =>
      hδ_th (sq4 z) (by simpa [sq4] using hsq2_bd _) (by simpa [sq4] using hsq2_bd _)
    have hdom_in_W : ∀ z ∈ U_dom, r_cap.attachingBoundary.chart (bc z) ∈ W ∧
        r_cap.sites.thickenedBase (bc z) ∈ e_r.source := fun z hz => by
      have hsrc := htube_sub (a := r_cap.sites.thickenedBase (bc z))
        ⟨hOb_surf (mem_image_of_mem r_cap.sites.planeInclusion hz.2.1), hz.2.2⟩
      exact ⟨hsrc.2, hsrc.1⟩
    let rawM : Euc4 → M := fun z => Φ (r_cap.attachingBoundary.chart (bc z))
    let extM : Euc4 → M := rawM ∘ sq4
    have hbc_bij : ∀ z : Euc4, |(euc4ToEuc2Prod z).2 1| < 3 / 2 → Function.Bijective (fderiv ℝ bc z) := fun z hz => by
      have hTW_in : |(euc4ToEuc2Prod (TW z)).2 1| < 3 / 2 := by rw [hTW_snd]; exact hz
      have h1 := (hp_cd.contDiffAt (hUp_open.mem_nhds hTW_in)).differentiableAt (by simp)
      have h2 := hTW_cd.differentiable (by simp) z
      change Function.Bijective (fderiv ℝ (p1bStep3_polarCollarMap η ρ_base sgn ∘ TW) z)
      rw [fderiv_comp z h1 h2]
      exact (hp_bij (TW z) hTW_in).comp (hTW_bij z)
    have hraw_reg : ∀ z ∈ U_dom, ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ rawM z ∧
        Function.Bijective (fderiv ℝ (chartAt Euc4 (rawM z) ∘ rawM) z) := by
      intro z hz
      have htb_mem := hdom_in_W z hz
      have hld_tb : LocalDiffeoAt (r_cap.chart ∘ r_cap.sites.thickenedBase) (bc z) := by
        have h1 : LocalDiffeoAt r_cap.sites.thickenedBase (bc z) :=
          (r_cap.sites.diffeoOn_planeInclusion.localDiffeoAt _ (hOb_src hz.2.1)).prodMap (LocalDiffeoAt.id _)
        have h2 : LocalDiffeoAt r_cap.chart (r_cap.sites.thickenedBase (bc z)) := by
          rw [← he_eq]; exact he_dif.localDiffeoAt _ htb_mem.2
        exact h1.join h2
      obtain ⟨hmid_cd, hmid_bij⟩ := localDiffeoAt_euc_contDiffAt_and_bij_A9 hld_tb
      have hbc_at : ContDiffAt ℝ ∞ bc z := hbc_cd.contDiffAt (hUpol_o.mem_nhds hz.1)
      have hcomp_cd : ContDiffAt ℝ ∞ ((r_cap.chart ∘ r_cap.sites.thickenedBase) ∘ bc) z :=
        hmid_cd.comp z hbc_at
      have hcomp_bij : Function.Bijective (fderiv ℝ ((r_cap.chart ∘ r_cap.sites.thickenedBase) ∘ bc) z) := by
        rw [fderiv_comp z (hmid_cd.differentiableAt (by simp)) (hbc_at.differentiableAt (by simp))]
        exact hmid_bij.comp (hbc_bij z hz.1)
      exact p1bStep3_contMDiff_comp_chart hWo hΦ_cd hΦ_bij hcomp_cd hcomp_bij htb_mem.1
    have hraw_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ rawM U_dom := fun z hz =>
      (hraw_reg z hz).1.contMDiffWithinAt
    have hext_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM :=
      hraw_cd.comp_contMDiff hsq4_cd.contMDiff hsq4_dom
    have hraw_inj : Set.InjOn rawM U_dom := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have h1 := hΦ_inj (hdom_in_W z₁ hz₁).1 (hdom_in_W z₂ hz₂).1 hEq
      have h2 := e_r.injOn (hdom_in_W z₁ hz₁).2 (hdom_in_W z₂ hz₂).2
        (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
      have h2_snd : (r_cap.sites.thickenedBase (bc z₁)).2 = (r_cap.sites.thickenedBase (bc z₂)).2 :=
        congrArg Prod.snd h2
      have h3 : bc z₁ = bc z₂ :=
        Prod.ext (r_cap.sites.diffeoOn_planeInclusion.injOn (hOb_src hz₁.2.1) (hOb_src hz₂.2.1)
          (congrArg Prod.fst h2)) h2_snd
      have h4 := hp_inj (by show |(euc4ToEuc2Prod (TW z₁)).2 1| ≤ 3 / 2; rw [hTW_snd]; exact hz₁.1.le)
        (by show |(euc4ToEuc2Prod (TW z₂)).2 1| ≤ 3 / 2; rw [hTW_snd]; exact hz₂.1.le) h3
      exact hTW_inj h4
    have hfr_eq : ∀ p : StandardHandle, extM (handleToEuc4 p) = rawM (handleToEuc4 p) := fun p => by
      dsimp only [extM, Function.comp_apply]
      congr 1; dsimp only [sq4]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hsq2_id p.1.1 (by linarith [mem_closedBall_zero_iff.mp p.1.2]),
        hsq2_id p.2.1 (by linarith [mem_closedBall_zero_iff.mp p.2.2])]
    have hfr_inj : Function.Injective (fun p : StandardHandle => extM (handleToEuc4 p)) := fun p₁ p₂ h => by
      dsimp only at h; rw [hfr_eq p₁, hfr_eq p₂] at h
      exact isEmbedding_handleToEuc4.injective
        (hraw_inj (hHandle_dom ⟨p₁, mem_univ _, rfl⟩) (hHandle_dom ⟨p₂, mem_univ _, rfl⟩) h)
    let frC : C(StandardHandle, M) :=
      ⟨fun p => extM (handleToEuc4 p), hext_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    let disc : CInfFramedDisc b :=
      { framing := frC
        agrees_boundary := fun q => (hfr_eq q.1).trans (hb_eq q).symm
        disjoint_K := Set.disjoint_left.mpr fun _ ⟨p, hp⟩ hK => by
          rw [← hp] at hK; change extM (handleToEuc4 p) ∈ K at hK; rw [hfr_eq p] at hK
          exact Set.disjoint_left.mp hW_K ⟨_, (hdom_in_W _ (hHandle_dom ⟨p, mem_univ _, rfl⟩)).1, rfl⟩ hK
        locally_injective := fun _ => ⟨univ, univ_mem, hfr_inj.injOn⟩
        extMap := extM
        contMDiff_extMap := hext_cd
        extMap_eq := fun _ => rfl }
    have hbij : ∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p)) := fun p => by
      have hO : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 + δ / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + δ / 2} :=
        (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
      have hev : extM =ᶠ[𝓝 (handleToEuc4 p)] rawM := by
        filter_upwards [hO.mem_nhds ⟨by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.1.2) (by linarith),
          by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by linarith)⟩] with z hz
        dsimp only [extM, Function.comp_apply]; congr 1
        dsimp only [sq4]; rw [hsq2_id _ hz.1.le, hsq2_id _ hz.2.le, euc2ProdToEuc4_euc4ToEuc2Prod]
      have hz := hHandle_dom ⟨p, mem_univ _, rfl⟩
      have hce : (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) =ᶠ[𝓝 (handleToEuc4 p)]
          (chartAt Euc4 (rawM (handleToEuc4 p)) ∘ rawM) := by rw [hfr_eq p]; exact hev.fun_comp _
      rw [hce.fderiv_eq]
      exact (hraw_reg _ hz).2
    let C : SmoothCap4D b :=
      { disc := disc
        bij_fderiv := hbij
        open_disj_bdy := by
          rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
          have hp_lt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
          have hq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
          have hEq : disc.framing p = disc.framing q.1 := hq.symm.trans (disc.agrees_boundary q).symm
          have hpq := hfr_inj hEq
          rw [congrArg Prod.fst hpq] at hp_lt; linarith }
    refine ⟨C, hfr_inj, ?_, ?_, hfr_eq, ?_⟩
    · rintro _ ⟨p, rfl⟩; change extM (handleToEuc4 p) ∈ _; rw [hfr_eq p]
      exact ⟨_, (hdom_in_W _ (hHandle_dom ⟨p, mem_univ _, rfl⟩)).1, rfl⟩
    · rintro _ ⟨p, rfl⟩; change extM (handleToEuc4 p) ∈ _; rw [hfr_eq p]
      have hu : ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ ≤ 1 := by
        rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
      have hv : ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).2‖ ≤ 1 := by
        rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
      have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad hu hv
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
      exact ⟨_, ⟨(r_cap.sites.planeInclusion (bc (handleToEuc4 p)).1, (bc (handleToEuc4 p)).2),
        ⟨r_cap.sites.plane_mem_surface (hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr (hbd.1.trans hu)),
         mem_closedBall_zero_iff.mpr hbd.2.1⟩, rfl⟩, rfl⟩
    · intro α ρ_s hα0 hα16 hρs0 hρs
      let hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
      rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ ⟨_, ⟨s, hs, rfl⟩, hEq⟩
      set v_s : Euc2 := WithLp.toLp 2 ![ρ_s * p.2.1 0, Real.sin α + ρ_s * p.2.1 1]
      have hvs_le : ‖v_s‖ ≤ 1 := by
        have h1 := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32 (u := torusBaseE0) (mem_closedBall_zero_iff.mp p.2.2)
        have h2 := normalStripBlendMap_eq_affine (α := α) (ρ := ρ_s) (u := torusBaseE0) (v := p.2.1)
          (by rw [norm_torusBaseE0]; norm_num)
        rwa [h2] at h1
      let p_s : StandardHandle := (p.1, ⟨v_s, mem_closedBall_zero_iff.mpr hvs_le⟩)
      have hsub_eq : (C.subCap hα16 hρs0 hρ32).disc.framing p = C.disc.framing p_s := by
        rw [← (C.subCap hα16 hρs0 hρ32).disc.extMap_eq p, ← C.disc.extMap_eq p_s]; rfl
      rw [hsub_eq] at hEq
      change Φ (r_cap.parametrization s) = extM (handleToEuc4 p_s) at hEq
      rw [hfr_eq p_s] at hEq
      have hs_src := htube_sub (a := (s, 0)) ⟨hU_sub hs, mem_ball_self hρtube_pos⟩
      have hp_src := hdom_in_W _ (hHandle_dom ⟨p_s, mem_univ _, rfl⟩)
      have hcEq := hΦ_inj hs_src.2 hp_src.1 hEq
      have hpEq := e_r.injOn hs_src.1 hp_src.2 (by rw [congrFun he_eq, congrFun he_eq]; exact hcEq)
      have him0 : (bc (handleToEuc4 p_s)).2.im = 0 := by
        have h2 := congrArg (fun q : r_cap.sites.ambientSurface × ℂ => q.2.im) hpEq
        simpa [HandleSites.thickenedBase] using h2.symm
      have hv1_ne : (euc4ToEuc2Prod (TW (handleToEuc4 p_s))).2 1 ≠ 0 := by
        rw [hTW_snd]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p_s, v_s, Matrix.cons_val_one]
        exact fplus_affine_y_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
      have hv1_bd : |(euc4ToEuc2Prod (TW (handleToEuc4 p_s))).2 1| ≤ 1 := by
        rw [hTW_snd]
        exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((euc4ToEuc2Prod (handleToEuc4 p_s)).2) (1 : Fin 2)).trans
          (by simpa [handleToEuc4] using hvs_le)
      exact fplus_polarCollarMap_im_ne_zero hρ0 hsgn hv1_bd hv1_ne him0

end NoSitesCapLift

/-! ## Section 4 — `S.subStage` Disjointness from `{w.im = 0}` Slice -/

section SubStageZeroImAvoid

set_option maxHeartbeats 1200000 in
/-- `SmoothModelSurfaceStage4D.subStage` of a `p1bStep3_oaiStage_to_smoothModelSurface` stage avoids
the entire `{w.im = 0, ‖w‖ < ρ_tube}` slice of `r.chart`! -/
theorem uniEng_oaiStage_subStage_disj_zeroIm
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
    have hbe : (S.subStage hα hρs0 hρ32).baseMap (handleToEuc4 p) = S.baseMap (handleToEuc4 (p.1, v_sh)) := by
      change S.baseMap (baseStripMap4D α ρ_s (handleToEuc4 p)) = _
      exact congrArg S.baseMap (by
        simp only [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v_sh])
    rw [hbe] at hEq
    obtain ⟨u', hu'_sites, hS_eq⟩ := hS_base (p.1, v_sh) hp
    rw [hS_eq] at hEq
    set pc := p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (u', v_sh)))
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad
      (u := (euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).1)
      (v := (euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).2)
      (by
        have hu1 : ‖(u' : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u'.2
        rw [hTW_norm]; simpa [handleToEuc4] using hu1)
      (by
        have hv1 : ‖(v_sh : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v_sh.2
        rw [hTW_snd]; simpa [handleToEuc4] using hv1)
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
    have hpc1_pd : pc.1 ∈ r.sites.puncturedDisk := by
      refine ⟨mem_closedUnitDisk_iff.mpr (by
        have h1 : ‖pc.1‖ ≤ ‖(euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).1‖ := hbd.1
        have hu1 : ‖(u' : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u'.2
        rw [hTW_norm] at h1
        exact h1.trans (by simpa [handleToEuc4] using hu1)), ?_⟩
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
    have hpc_src := htube_sub (a := r.sites.thickenedBase pc)
      ⟨hsurf_sub (r.sites.plane_mem_surface hpc1_pd),
       mem_ball_zero_iff.mpr (lt_of_le_of_lt (show ‖pc.2‖ ≤ 2 * ρ_base from hbd.2.1) hρ_tube)⟩
    have hcEq := hΦ_inj hpc_src.2 hsw_src.2 hEq
    have hpEq := e_r.injOn hpc_src.1 hsw_src.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hcEq)
    have him0 : pc.2.im = 0 :=
      (congrArg (fun q : r.sites.ambientSurface × ℂ => q.2.im) hpEq).trans hw_im
    have hv1_ne : (euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).2 1 ≠ 0 := by
      rw [hTW_snd]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v_sh]
      exact fplus_normalStripBlend_y_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
    have hv1_bd : |(euc4ToEuc2Prod (TW (handleToEuc4 (u', v_sh)))).2 1| ≤ 1 := by
      have hv1 : ‖(v_sh : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v_sh.2
      rw [hTW_snd]
      exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((euc4ToEuc2Prod (handleToEuc4 (u', v_sh))).2) (1 : Fin 2)).trans
        (by simpa [handleToEuc4] using hv1)
    exact fplus_polarCollarMap_im_ne_zero hρ0 hsgn hv1_bd hv1_ne him0
  · rcases mem_iUnion.mp hyT with ⟨j, z, hz_mpt, hEq⟩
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
      dsimp only at hEq_st; rw [hEq_st] at h1
      have hnv : ‖normalStripMap α ρ_s v.1‖ ≤ 1 := by
        have := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32 (u := 0) hv
        rwa [normalStripBlendMap_eq_strip (by simp)] at this
      have h2 := (torusThickInv_leftInverse ((norm_circlePinchMap (thetaPinchScale ρ_s v.1) θ.1).trans hθ)
        ((norm_circlePinchMap (phiPinchScale ρ_s v.1) φ.1).trans hφ) hnv).2.2
      exact h1.symm.trans h2
    let jc : Fin (Fintype.card r.sites.sites) := j.cast hG
    have hj_eq : S.torusMap j (torusThickMap θ'.1 φ'.1 v'.1) =
        Φ (r.chart (Prod.map (r.sites.torusInclusion (e jc).1) id
          (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (ρ_base / 8)) (ρ_base / 8) sgn
            (torusThickMap θ'.1 φ'.1 v'.1)))) := by
      have hc : jc.cast hG.symm = j := Fin.ext rfl
      rw [← hc]; exact hS_torus jc _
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
    have htw2_im : tw.2.im ≠ 0 := by
      rw [htw2_eq, hv_eq]
      have hy_ne := fplus_normalStrip_y_ne_zero hα0 hα16 hρs0 hρs hv
      simp only [p1bStep3_normalSign, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact mul_ne_zero hsgn_ne (mul_ne_zero hρtor0.ne' hy_ne)
    have hpin_src := htube_sub (a := (r.sites.torusInclusion (e jc).1 tw.1, tw.2))
      ⟨hsurf_sub (r.sites.torus_mem_surface (e jc).2 _ htw1), mem_ball_zero_iff.mpr htw2_lt⟩
    rw [← hEq_st, hj_eq] at hEq
    have hcEq := hΦ_inj hpin_src.2 hsw_src.2 hEq
    have hpEq := e_r.injOn hpin_src.1 hsw_src.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hcEq)
    exact htw2_im ((congrArg (fun q : r.sites.ambientSurface × ℂ => q.2.im) hpEq).trans hw_im)

end SubStageZeroImAvoid

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.uniEng_glue_detourCap
#print axioms Poincare4DModern.Core.uniEng_noSites_cap_lift
#print axioms Poincare4DModern.Core.uniEng_oaiStage_subStage_disj_zeroIm
