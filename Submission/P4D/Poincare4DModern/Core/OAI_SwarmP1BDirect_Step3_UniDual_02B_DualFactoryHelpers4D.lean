import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03C1_ExtCollarLiftAndKproj4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03D1_Stage3ClearCore4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_01_Unified3PassInterface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_GropeOpsAndCopies4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — UniDual Part 2B: Dual-Sphere Factory Geometric Helpers
(`OAI_SwarmP1BDirect_Step3_UniDual_02B_DualFactoryHelpers4D`)

Modular geometric helpers powering `UniDual_02_DualFactory4D`:
1. **`uniDual_extPolarCollarMap_eq_polar_on_sphere`** & **`uniDual_extPolarCollarMap_outlet_props`**:
   outer-band outlet bounds for `p1bStep3A_extPolarCollarMap`.
2. **`uniDual_pinchBridgeCircle_continuous`**: continuity of `p1bStep3_pinchBridgeCircle lam`.
3. **`uniDual_thinCap_avoid_all_and_col`**: two-step normal thinning via compiled
   `p1bStep3_thinMerid_avoid_closed_annulus`, simultaneously making:
   - ALL of `Set.range M0.disc.framing` avoid closed `Z_all` (`M_r3_loc`!), AND
   - the outer annulus `M0.disc.framing '' {2 / 3 ≤ ‖p.1‖}` avoid closed `Z_col` (`M_col_disj_r3`!),
   preserving `core` and `discCoreMap4D` verbatim!
4. **`uniDual_baseRest`** & **`uniDual_baseRest_props`**: exact decomposition of `T6.baseCarrier`
   outside `r₃.surface.image ∪ r₂.surface.image ∪ (dec.h₂ i₁ i₂d).support`, proving closedness,
   disjointness from handle `i₂.1.1` of `r₂.surface`, disjointness from ALL of `(dec.h₂ i₁ i₂d).support`,
   and full coverage of `T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — `extPolarCollarMap` Outlet Bounds & `pinchBridgeCircle` Continuity -/

section ExtPolarAndPinchHelpers

lemma uniDual_extPolarCollarMap_eq_polar_on_sphere {η δ ρ Λ sgn : ℝ}
    (hη0 : 0 < η) (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hδ8 : δ ≤ 1 / 8)
    {z : Euc4} (hu1 : ‖(euc4ToEuc2Prod z).1‖ = 1) :
    p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z = p1bStep3_polarCollarMap η ρ sgn z := by
  rw [p1bStep3A_extPolarCollarMap_eq_outer hη0 hδ0 hδ_η hδ8 (by linarith),
    p1bStep3_polarCollarMap_eq_outer (by linarith)]
  have h1 : p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1) =
      p1bStep3_radNorm2D η ρ sgn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1) := by
    rw [hu1, p1bStep3A_extRadNorm2D_eq_ext hδ0 (by linarith)]
    unfold p1bStep3_radNorm2D
    rw [p1bStep3_collarChi_one hη0 (by linarith)]
    ext <;> ring
  simp only [h1]

set_option maxHeartbeats 800000 in
lemma uniDual_extPolarCollarMap_outlet_props {η δ ρ Λ sgn : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8)
    (hρ0 : 0 < ρ) (hρ_le : ρ ≤ 1 / (16 * Real.pi)) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2)
    (hsgn : |sgn| = 1) (f : TorusFactor)
    {z : Euc4} (hu_lo : 1 - η / 8 ≤ ‖(euc4ToEuc2Prod z).1‖) (hu_hi : ‖(euc4ToEuc2Prod z).1‖ ≤ 1)
    (hv_le : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    let w_pol := p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z
    let out := f.outletCoordinates w_pol
    (f = .first → 0 < out.2.re) ∧
    (f = .second → out.2.re < 0) ∧
    ‖out.2‖ ≤ η / 8 + 4 * ρ ∧
    |w_pol.2.re| ≤ ρ / 8 ∧
    ‖w_pol.1‖ ≤ 1 ∧
    1 - ‖w_pol.1‖ ≤ η / 8 + 2 * ρ ∧
    ‖w_pol.2‖ ≤ 3 * ρ ∧
    (‖(euc4ToEuc2Prod z).1‖ < 1 → ρ < ‖out.2‖) := by
  intro w_pol out
  have hδ8 : δ ≤ 1 / 8 := by linarith
  have hρ_lt16 : ρ < 1 / 16 := lt_of_le_of_lt hρ_le (by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.two_le_pi])
  have hv0 : |(euc4ToEuc2Prod z).2 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 0).trans hv_le
  have hv1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1).trans hv_le
  have hcos_ge : 7 / 8 ≤ Real.cos ((euc4ToEuc2Prod z).2 1 / 8) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (euc4ToEuc2Prod z).2 1 / 8)
    have h2 : ((euc4ToEuc2Prod z).2 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ((euc4ToEuc2Prod z).2 1)]
    nlinarith
  have hcos_le : Real.cos ((euc4ToEuc2Prod z).2 1 / 8) ≤ 1 := Real.cos_le_one _
  have hsin_le : |Real.sin ((euc4ToEuc2Prod z).2 1 / 8)| ≤ 1 := Real.abs_sin_le_one _
  by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ / 2
  · have hweq : w_pol = p1bStep3_polarCollarMap η ρ sgn z := p1bStep3A_extPolarCollarMap_eq_polar hle
    have hρ_rad : ρ < (1 - η / 8) / 2 := by linarith
    have hout := p1bStep3_polarCollarMap_outlet_props hη0 (by linarith) hρ0 hsgn hρ_rad
      (u := (euc4ToEuc2Prod z).1) (v := (euc4ToEuc2Prod z).2)
      hu_lo hu_hi (hv0.trans (by norm_num)) (hv1.trans (by norm_num)) f
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hout
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn (by linarith)
      (u := (euc4ToEuc2Prod z).1) (v := (euc4ToEuc2Prod z).2) hu_hi hv_le
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
    have hgt : 1 - η / 2 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
    have h1m : 1 - ‖w_pol.1‖ ≤ η / 8 + 2 * ρ := by
      rw [hweq, p1bStep3_polarCollarMap_eq_outer hgt]
      simp only [p1bStep3_radNorm2D, p1bStep3_collarChi_one hη0 hu_lo, mul_one]
      have hrad_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ - ρ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8) := by nlinarith
      have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrad_pos.le hu_pos.le),
        LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hu_pos.ne']
      nlinarith
    refine ⟨by simpa [out, hweq] using hout.1, by simpa [out, hweq] using hout.2.1,
      by have h1 := hout.2.2.1; rw [show out = f.outletCoordinates (p1bStep3_polarCollarMap η ρ sgn z) by simp [out, hweq]]; linarith,
      by rw [hweq, fplus_polarCollarMap_re_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ρ / 8)]; nlinarith,
      by rw [hweq]; linarith [hbd.1], h1m, by rw [hweq]; linarith [hbd.2.1], fun hlt => ?_⟩
    have hex := p1bStep3_polarCollarMap_exit_norm_gt hη0 (by linarith) hρ0 hsgn hρ_rad
      (u := (euc4ToEuc2Prod z).1) (v := (euc4ToEuc2Prod z).2) hu_lo hlt (hv1.trans (by norm_num)) f
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hex
    simpa [out, hweq] using hex
  · push Not at hle
    have hu_ge_d : 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ := by linarith
    have hweq := p1bStep3A_extPolarCollarMap_eq_outer (ρ := ρ) (Λ := Λ) (sgn := sgn) hη0 hδ0 hδ_η hδ8 hu_ge_d
    set u := (euc4ToEuc2Prod z).1
    set v := (euc4ToEuc2Prod z).2
    set χ := p1bStep3A_extChi δ ‖u‖
    set amp := p1bStep3A_extAmp δ Λ ‖u‖
    have hχ := p1bStep3A_extChi_mem_Icc δ ‖u‖
    have hχΛ0 : 0 ≤ χ * Λ := mul_nonneg hχ.1 hΛ0.le
    have hχΛ1 : χ * Λ ≤ 1 / 2 := by nlinarith [hχ.2]
    have h1mu0 : 0 ≤ 1 - ‖u‖ := by linarith
    have h1mu_le : 1 - ‖u‖ ≤ η / 8 := by linarith
    have hamp_ge1 : 1 ≤ amp := by
      dsimp [amp, p1bStep3A_extAmp]
      have : 0 ≤ χ * Λ * (1 - ‖u‖) := mul_nonneg hχΛ0 h1mu0
      linarith
    have hamp_le2 : amp ≤ 2 := by
      dsimp [amp, p1bStep3A_extAmp]
      have : χ * Λ * (1 - ‖u‖) ≤ 1 := by nlinarith
      linarith
    have hρamp_pos : 0 < ρ * amp := mul_pos hρ0 (by linarith)
    have hρamp_le : ρ * amp ≤ 2 * ρ := by nlinarith
    set R := (1 - χ) * ‖u‖ + χ - ρ * amp * Real.cos (v 1 / 8)
    have h1mR_eq : 1 - R = (1 - χ) * (1 - ‖u‖) + ρ * amp * Real.cos (v 1 / 8) := by dsimp [R]; ring
    have h1mχ_nn : 0 ≤ 1 - χ := sub_nonneg.mpr hχ.2
    have h1mχ_le : 1 - χ ≤ 1 := by linarith [hχ.1]
    have h1mR_pos : 0 < 1 - R := by
      rw [h1mR_eq]
      have h1 : 0 ≤ (1 - χ) * (1 - ‖u‖) := mul_nonneg h1mχ_nn h1mu0
      have h2 : 0 < ρ * amp * Real.cos (v 1 / 8) := mul_pos hρamp_pos (by linarith)
      linarith
    have h1mR_le : 1 - R ≤ η / 8 + 2 * ρ := by
      rw [h1mR_eq]
      have h1 : (1 - χ) * (1 - ‖u‖) ≤ η / 8 := by nlinarith
      have h2 : ρ * amp * Real.cos (v 1 / 8) ≤ 2 * ρ := by nlinarith
      linarith
    have hR_pos : 0 < R := by linarith
    have hR_le1 : R ≤ 1 := by linarith
    have hu_pos : 0 < ‖u‖ := by linarith
    have hw1_norm : ‖w_pol.1‖ = R := by
      dsimp only [w_pol]; rw [hweq]; dsimp only [p1bStep3A_extRadNorm2D]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR_pos.le hu_pos.le),
        LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hu_pos.ne']
    have hw2_re : w_pol.2.re = (ρ / 8) * v 0 := by dsimp only [w_pol]; rw [hweq]
    have hw2_im : w_pol.2.im = sgn * (ρ * amp * Real.sin (v 1 / 8)) := by dsimp only [w_pol]; rw [hweq]; rfl
    have hw2_re_abs : |w_pol.2.re| ≤ ρ / 8 := by
      rw [hw2_re, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ρ / 8)]; nlinarith
    have hw2_im_abs : |w_pol.2.im| ≤ 2 * ρ := by
      rw [hw2_im, abs_mul, hsgn, one_mul, abs_mul, abs_of_pos (by nlinarith : 0 < ρ * amp)]; nlinarith
    have hw2_norm : ‖w_pol.2‖ ≤ 3 * ρ := by
      have hsq : ‖w_pol.2‖ ^ 2 ≤ (3 * ρ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hr2 : w_pol.2.re ^ 2 ≤ (ρ / 8) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg w_pol.2.re]
        have hi2 : w_pol.2.im ^ 2 ≤ (2 * ρ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg w_pol.2.im]
        nlinarith
      nlinarith [norm_nonneg w_pol.2]
    have hout_re : out.2.re = f.signedDistance (1 - R) := by
      dsimp only [out, TorusFactor.outletCoordinates]; rw [hw1_norm]; simp [toComplex]
    have hout_im : out.2.im = w_pol.2.im := by
      dsimp only [out, TorusFactor.outletCoordinates]; simp [toComplex]
    have hout_norm_le : ‖out.2‖ ≤ η / 8 + 4 * ρ := by
      have hsq : ‖out.2‖ ^ 2 ≤ (η / 8 + 4 * ρ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hout_re, hout_im]
        have hf2 : (f.signedDistance (1 - R)) ^ 2 = (1 - R) ^ 2 := by
          cases f <;> simp [TorusFactor.signedDistance] <;> ring
        have hi2 : w_pol.2.im ^ 2 ≤ (2 * ρ) ^ 2 := by
          rw [← sq_abs]; nlinarith only [hw2_im_abs, abs_nonneg w_pol.2.im, hρ0]
        have hr2 : (1 - R) ^ 2 ≤ (η / 8 + 2 * ρ) ^ 2 := by
          nlinarith only [h1mR_pos, h1mR_le, hη0, hρ0]
        nlinarith only [hf2, hi2, hr2, hη0, hρ0]
      nlinarith only [hsq, norm_nonneg out.2, hη0, hρ0]
    refine ⟨fun hf => by rw [hout_re, hf]; exact h1mR_pos,
      fun hf => by rw [hout_re, hf]; change -(1 - R) < 0; linarith,
      hout_norm_le, hw2_re_abs, hw1_norm ▸ hR_le1, hw1_norm ▸ h1mR_le, hw2_norm, fun hlt => ?_⟩
    have hsq_gt : ρ ^ 2 < ‖out.2‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hout_re, hout_im, hw2_im]
      have hf2 : (f.signedDistance (1 - R)) ^ 2 = (1 - R) ^ 2 := by
        cases f <;> simp [TorusFactor.signedDistance] <;> ring
      have hsgn2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
      have hcs : Real.cos (v 1 / 8) ^ 2 + Real.sin (v 1 / 8) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      have him2 : (sgn * (ρ * amp * Real.sin (v 1 / 8))) ^ 2 = (ρ * amp) ^ 2 * Real.sin (v 1 / 8) ^ 2 := by
        calc (sgn * (ρ * amp * Real.sin (v 1 / 8))) ^ 2
            = sgn ^ 2 * ((ρ * amp) ^ 2 * Real.sin (v 1 / 8) ^ 2) := by ring
          _ = (ρ * amp) ^ 2 * Real.sin (v 1 / 8) ^ 2 := by rw [hsgn2, one_mul]
      rw [show f.signedDistance (1 - R) * f.signedDistance (1 - R) = (f.signedDistance (1 - R)) ^ 2 by ring,
        show (sgn * (ρ * amp * Real.sin (v 1 / 8))) * (sgn * (ρ * amp * Real.sin (v 1 / 8))) =
          (sgn * (ρ * amp * Real.sin (v 1 / 8))) ^ 2 by ring, hf2, him2, h1mR_eq]
      have hterm_ge : (ρ * amp * Real.cos (v 1 / 8)) ^ 2 + (ρ * amp) ^ 2 * Real.sin (v 1 / 8) ^ 2 = (ρ * amp) ^ 2 := by
        linear_combination (ρ * amp) ^ 2 * hcs
      by_cases hχ0 : χ = 0
      · have h1m_pos' : 0 < (1 - χ) * (1 - ‖u‖) := by rw [hχ0]; linarith
        have hc_pos : 0 < ρ * amp * Real.cos (v 1 / 8) := mul_pos hρamp_pos (by linarith)
        have hpa : ρ ≤ ρ * amp := by nlinarith only [hρ0, hamp_ge1]
        nlinarith only [hterm_ge, h1m_pos', hc_pos, hpa, hρ0]
      · have hχp : 0 < χ := lt_of_le_of_ne hχ.1 (Ne.symm hχ0)
        have hamp_gt : 1 < amp := by
          dsimp [amp, p1bStep3A_extAmp]
          have h1 : 0 < χ * Λ := mul_pos hχp hΛ0
          have h2 : 0 < χ * Λ * (1 - ‖u‖) := mul_pos h1 (by linarith)
          linarith
        have hnn : 0 ≤ (1 - χ) * (1 - ‖u‖) := mul_nonneg h1mχ_nn h1mu0
        have hc_pos : 0 < ρ * amp * Real.cos (v 1 / 8) := mul_pos hρamp_pos (by linarith)
        have hpa : ρ < ρ * amp := by nlinarith only [hρ0, hamp_gt]
        nlinarith only [hterm_ge, hnn, hc_pos, hpa, hρ0]
    nlinarith only [hsq_gt, norm_nonneg out.2, hρ0]

lemma uniDual_pinchBridgeCircle_continuous {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    Continuous (p1bStep3_pinchBridgeCircle lam) := by
  obtain ⟨hH_cd, _, _⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  let f : Icc (0 : ℝ) 1 → unitCircle := fun t => circleParam t.1
  have hf_cont : Continuous f := continuous_circleParam.comp continuous_subtype_val
  have hf_surj : Function.Surjective f := fun u => by
    obtain ⟨t, ht, hct⟩ := circleParam_Ico 0 u
    exact ⟨⟨t, ht.1, by linarith [ht.2]⟩, hct⟩
  have hf_closed : IsClosedMap f := hf_cont.isClosedMap
  rw [continuous_iff_isClosed]
  intro s hs
  have hcomp_cont : Continuous (fun t : Icc (0 : ℝ) 1 => circleParam (p1bStep3_pinchBridgeLift lam t.1)) :=
    continuous_circleParam.comp (hH_cd.continuous.comp continuous_subtype_val)
  have hpre_eq : (p1bStep3_pinchBridgeCircle lam) ⁻¹' s =
      f '' ((fun t : Icc (0 : ℝ) 1 => circleParam (p1bStep3_pinchBridgeLift lam t.1)) ⁻¹' s) := by
    ext u; constructor
    · intro hu
      obtain ⟨t, rfl⟩ := hf_surj u
      exact ⟨t, by simpa [f, p1bStep3_pinchBridgeCircle_circleParam] using hu, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      simpa [f, p1bStep3_pinchBridgeCircle_circleParam] using ht
  rw [hpre_eq]
  exact hf_closed _ (hs.preimage hcomp_cont)

end ExtPolarAndPinchHelpers

/-! ## Section 2 — Two-Step Meridian Normal Thinning (`M_r3_loc` + `M_col_disj_r3`) -/

section MeridianThinning

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Two-step normal thinning of a framing-injective `SmoothCap4D b`:
1. Thin globally (`r_lo = 0`) so ALL of `Set.range M0.disc.framing` avoids closed `Z_all`,
2. Thin on `{2 / 3 ≤ ‖p.1‖}` so the outer collar annulus avoids closed `Z_col`,
preserving `core`, `discCoreMap4D`, global framing injectivity, and `openInt` subset! -/
lemma uniDual_thinCap_avoid_all_and_col
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hInj : Function.Injective C.disc.framing)
    {Z_all Z_col : Set M} (hZall_cl : IsClosed Z_all) (hZcol_cl : IsClosed Z_col)
    (hCore_all : ∀ u : ClosedD2, C.disc.core u ∉ Z_all)
    (hBdy_all : Disjoint (Set.range b.map) Z_all)
    (hCore_col : ∀ u : ClosedD2, 2 / 3 ≤ ‖(u : Euc2)‖ → C.disc.core u ∉ Z_col)
    (hBdy_col : Disjoint (Set.range b.map) Z_col) :
    ∃ D : SmoothCap4D b,
      Function.Injective D.disc.framing ∧
      Set.range D.disc.framing ⊆ Set.range C.disc.framing ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, D.disc.core u = C.disc.core u) ∧
      discCoreMap4D D.disc = discCoreMap4D C.disc ∧
      Disjoint (Set.range D.disc.framing) Z_all ∧
      Disjoint (D.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) Z_col := by
  obtain ⟨M1, hM1_inj, hM1_rng, hM1_open, hM1_core, hM1_cm, hM1_disj⟩ :=
    p1bStep3_thinMerid_avoid_closed_annulus C hInj 0 zero_lt_one Z_all hZall_cl
      (fun u _ => hCore_all u) hBdy_all
  have hM1_all_disj : Disjoint (Set.range M1.disc.framing) Z_all := by
    refine hM1_disj.mono_left ?_
    rintro _ ⟨p, rfl⟩; exact ⟨p, norm_nonneg (p.1 : Euc2), rfl⟩
  obtain ⟨M0, hM0_inj, hM0_rng, hM0_open, hM0_core, hM0_cm, hM0_col⟩ :=
    p1bStep3_thinMerid_avoid_closed_annulus M1 hM1_inj (2 / 3) (by norm_num) Z_col hZcol_cl
      (fun u hu => hM1_core u ▸ hCore_col u hu) hBdy_col
  exact ⟨M0, hM0_inj, hM0_rng.trans hM1_rng, hM0_open.trans hM1_open,
    fun u => (hM0_core u).trans (hM1_core u), hM0_cm.trans hM1_cm,
    hM1_all_disj.mono_left hM0_rng, hM0_col⟩

end MeridianThinning

/-! ## Section 3 — Exact `T6.baseCarrier` Partition Outside `r₃ ∪ r₂ ∪ h₂_dual` -/

section BaseRestPartition

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- The closed subset of `T6.baseCarrier` consisting of `L`, `collar`, `r₁`, all other Stage-1
children `h₁ i₁'`, all other Stage-2 children `h₂ i₁ i₂'` (`i₂' ∉ {i₂, i₂d}`), and all Stage-3
children `h₃ i₁ i₂ i₃` of the target Stage-3 stage `r₃`. -/
def uniDual_baseRest {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) : Set M :=
  (T6.Φ '' T6.L ∪ Set.range T6.collar.collarMap) ∪
  T6.Φ '' (dec.r₁.support ∪
    (⋃ (i₁' : dec.r₁.Outlet) (_ : i₁' ≠ i₁), (dec.h₁ i₁').support) ∪
    (⋃ (i₂' : (dec.r₂ i₁).Outlet) (_ : i₂' ≠ i₂ ∧ i₂' ≠ p1bStep3_dualStage2Outlet dec i₂),
      (dec.h₂ i₁ i₂').support) ∪
    (⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, (dec.h₃ i₁ i₂ i₃).support))

lemma uniDual_baseRest_props
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (hColL : Disjoint (Set.range T6.collar.collarMap ∪ T6.Φ '' T6.L)
      (T6.Φ '' (dec.h₁ i₁).support)) :
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    let K_rest := uniDual_baseRest T6 dec i₁ i₂
    IsClosed K_rest ∧
    Disjoint K_rest (T6.Φ '' ((dec.r₂ i₁).surface.chart ''
      (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))) ∧
    Disjoint K_rest (T6.Φ '' (dec.h₂ i₁ i₂d).support) ∧
    T6.baseCarrier ⊆ K_rest ∪ T6.Φ '' (dec.h₂ i₁ i₂d).support ∪
      T6.Φ '' (dec.r₂ i₁).surface.image ∪ T6.Φ '' (dec.r₃ i₁ i₂).surface.image := by
  classical
  intro i₂d K_rest
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hs₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).support ⊆ T6.W :=
    dec.eq₃ i₁ i₂ ▸ (Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂
  let S_rest : Set complexTwoSpace :=
    dec.r₁.support ∪
    (⋃ (i₁' : dec.r₁.Outlet) (_ : i₁' ≠ i₁), (dec.h₁ i₁').support) ∪
    (⋃ (i₂' : (dec.r₂ i₁).Outlet) (_ : i₂' ≠ i₂ ∧ i₂' ≠ i₂d), (dec.h₂ i₁ i₂').support) ∪
    (⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, (dec.h₃ i₁ i₂ i₃).support)
  have hSrest_sub_W : S_rest ⊆ T6.W := by
    refine union_subset (union_subset (union_subset
      ((Tower.stage dec.h₁).trans hs₁)
      (iUnion₂_subset fun i₁' _ => (Tower.child_subset dec.h₁ i₁').trans hs₁))
      (iUnion₂_subset fun i₂' _ => (Tower.child_subset (dec.h₂ i₁) i₂').trans hs₂))
      (iUnion_subset fun i₃ => (Tower.child_subset (dec.h₃ i₁ i₂) i₃).trans hs₃)
  have hSrest_cpt : IsCompact S_rest := by
    have : Finite dec.r₁.Outlet := inferInstance
    have : Finite (dec.r₂ i₁).Outlet := inferInstance
    have : Finite (dec.r₃ i₁ i₂).Outlet := inferInstance
    have h1 : IsCompact (⋃ (i₁' : dec.r₁.Outlet) (_ : i₁' ≠ i₁), (dec.h₁ i₁').support) :=
      isCompact_iUnion fun i₁' => by by_cases h : i₁' ≠ i₁ <;> simp [h, (dec.h₁ i₁').compact_support]
    have h2 : IsCompact (⋃ (i₂' : (dec.r₂ i₁).Outlet) (_ : i₂' ≠ i₂ ∧ i₂' ≠ i₂d), (dec.h₂ i₁ i₂').support) :=
      isCompact_iUnion fun i₂' => by
        by_cases h : i₂' ≠ i₂ ∧ i₂' ≠ i₂d <;> simp [h, (dec.h₂ i₁ i₂').compact_support]
    exact ((dec.r₁.compact_support.union h1).union h2).union
      (isCompact_iUnion fun i₃ => (dec.h₃ i₁ i₂ i₃).compact_support)
  have hCol_cpt : IsCompact (Set.range T6.collar.collarMap) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
        IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
    exact isCompact_range T6.collar.isEmbedding.continuous
  have hKrest_cl : IsClosed K_rest := by
    have hL_cpt : IsCompact (T6.Φ '' T6.L) :=
      T6.compactL.image_of_continuousOn (T6.smooth.continuousOn.mono (subset_union_right.trans T6.base_sub))
    have hS_cpt : IsCompact (T6.Φ '' S_rest) :=
      hSrest_cpt.image_of_continuousOn (T6.smooth.continuousOn.mono hSrest_sub_W)
    exact ((hL_cpt.union hCol_cpt).union hS_cpt).isClosed
  let K_tor_c : Set complexTwoSpace := (dec.r₂ i₁).surface.chart ''
    (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKtor_sub_r2int : K_tor_c ⊆ (dec.r₂ i₁).surface.interiorImage := by
    obtain ⟨η₂, hη₂0, hη₂1, hη₂s⟩ := p1bStep3_sites_exists_eta (dec.r₂ i₁).surface.sites
    obtain ⟨_, _, hKs_disj⟩ := p1bStep3_oai_surface_innerCore_compact (dec.r₂ i₁).surface hη₂0 hη₂1 hη₂s
    rintro _ ⟨⟨s, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨⟨_, (dec.r₂ i₁).surface.sites.torus_mem_surface i₂.1.1.2 t ht, rfl⟩, fun hb =>
      Set.disjoint_left.mp hKs_disj
        ⟨((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 t, 0),
          ⟨Or.inr (mem_iUnion₂.mpr ⟨i₂.1.1.1, i₂.1.1.2, t, ht, rfl⟩), rfl⟩, rfl⟩ hb⟩
  have hKtor_sub_h1int : K_tor_c ⊆ (dec.h₁ i₁).interiorSupport := fun x hx => by
    rw [dec.eq₂ i₁]; exact Tower.stageInterior_subset _ (Or.inl (hKtor_sub_r2int hx))
  have hKtor_sub_W : K_tor_c ⊆ T6.W :=
    (hKtor_sub_h1int.trans sdiff_subset).trans ((Tower.child_subset dec.h₁ i₁).trans hs₁)
  have hColL_symm : Disjoint (T6.Φ '' T6.L ∪ Set.range T6.collar.collarMap) (T6.Φ '' (dec.h₁ i₁).support) := by
    rw [union_comm]; exact hColL
  have hKtor_disj_Srest : Disjoint S_rest K_tor_c := by
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_
    · exact (ha₁.interior_disjoint i₁).symm.mono_right hKtor_sub_h1int
    · refine disjoint_iUnion₂_left.mpr fun i₁' hne => ?_
      exact (ha₁.sibling_interior_disjoint hne.symm).symm.mono_right hKtor_sub_h1int
    · refine disjoint_iUnion₂_left.mpr fun i₂' ⟨hne2, hne2d⟩ => ?_
      rw [Set.disjoint_left]; intro x hx2' hxtor
      have hx_r2 : x ∈ (dec.r₂ i₁).support := subset_union_left (hKtor_sub_r2int hxtor).1
      have hx_att : x ∈ (dec.h₂ i₁ i₂').attachingBoundary.support := (ha₂.contact i₂') ▸ ⟨hx_r2, hx2'⟩
      rw [(ha₂.entry i₂').framedCircle_image_eq, TowerStage.outletCircle, FramedCircle.image_eq_range_circle] at hx_att
      rcases hx_att with ⟨θ, rfl⟩
      rw [FramedSurface.circle_outgoingBoundary] at hxtor
      rcases hxtor with ⟨⟨s, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, hEq⟩
      have hw0 : w = 0 := hw; subst hw0
      have hpl := (dec.r₂ i₁).surface.embeddingOn_parametrization.injOn
        ((dec.r₂ i₁).surface.sites.torus_mem_surface i₂.1.1.2 t ht)
        ((dec.r₂ i₁).surface.sites.torus_mem_surface i₂'.1.1.2 _
          (axes_subset_puncturedTorus (coordinateCircle_axes i₂'.1.2 θ))) hEq
      have hsite := (dec.r₂ i₁).surface.sites.torusInclusion_eq i₂.1.1.2 i₂'.1.1.2
        (puncturedTorus_subset_chart ht)
        (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes i₂'.1.2 θ))) hpl
      have h1 : i₂'.1.1 = i₂.1.1 := Subtype.ext hsite.1.symm
      cases hf : i₂.1.2 <;> cases hf' : i₂'.1.2
      · exact hne2 (Subtype.ext (Prod.ext h1 (hf'.trans hf.symm)))
      · exact hne2d (Subtype.ext (Prod.ext h1 (by simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, hf'])))
      · exact hne2d (Subtype.ext (Prod.ext h1 (by simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, hf'])))
      · exact hne2 (Subtype.ext (Prod.ext h1 (hf'.trans hf.symm)))
    · refine disjoint_iUnion_left.mpr fun i₃ => ?_
      have hsub : (dec.h₃ i₁ i₂ i₃).support ⊆ (dec.h₂ i₁ i₂).interiorSupport := by
        intro x hx; rw [dec.eq₃ i₁ i₂]
        refine ⟨Tower.child_subset (dec.h₃ i₁ i₂) i₃ hx, fun hb => ?_⟩
        have hr3 : x ∈ (dec.r₃ i₁ i₂).support := subset_union_left ((dec.r₃ i₁ i₂).surface.attachingBoundary_subset_image hb)
        have hc : x ∈ (dec.h₃ i₁ i₂ i₃).attachingBoundary.support := (ha₃.contact i₃) ▸ ⟨hr3, hx⟩
        rw [(ha₃.entry i₃).framedCircle_image_eq] at hc
        exact ((dec.r₃ i₁ i₂).surface.outgoingBoundary_subset_interior i₃.1 hc).2 hb
      exact (ha₂.interior_disjoint i₂).mono hsub (fun _ h => subset_union_left (hKtor_sub_r2int h).1)
  have hh2d_sub_h1int : (dec.h₂ i₁ i₂d).support ⊆ (dec.h₁ i₁).interiorSupport := by
    intro x hx; rw [dec.eq₂ i₁]
    refine ⟨Tower.child_subset (dec.h₂ i₁) i₂d hx, fun hb => ?_⟩
    have hr2 : x ∈ (dec.r₂ i₁).support := subset_union_left ((dec.r₂ i₁).surface.attachingBoundary_subset_image hb)
    have hc : x ∈ (dec.h₂ i₁ i₂d).attachingBoundary.support := (ha₂.contact i₂d) ▸ ⟨hr2, hx⟩
    rw [(ha₂.entry i₂d).framedCircle_image_eq] at hc
    exact ((dec.r₂ i₁).surface.outgoingBoundary_subset_interior i₂d.1 hc).2 hb
  have hh2d_sub_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W :=
    (hh2d_sub_h1int.trans sdiff_subset).trans ((Tower.child_subset dec.h₁ i₁).trans hs₁)
  have hh2d_disj_Srest : Disjoint S_rest (dec.h₂ i₁ i₂d).support := by
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_
    · exact (ha₁.interior_disjoint i₁).symm.mono_right hh2d_sub_h1int
    · refine disjoint_iUnion₂_left.mpr fun i₁' hne => ?_
      exact (ha₁.sibling_interior_disjoint hne.symm).symm.mono_right hh2d_sub_h1int
    · refine disjoint_iUnion₂_left.mpr fun i₂' ⟨hne2, hne2d⟩ => ?_
      rw [Set.disjoint_left]; intro x hx2' hx2d
      by_cases hb : x ∈ (dec.h₂ i₁ i₂').attachingBoundary.support
      · have hx_r2 : x ∈ (dec.r₂ i₁).support :=
          subset_union_left ((dec.r₂ i₁).surface.outgoingBoundary_subset_interior i₂'.1
            ((ha₂.entry i₂').framedCircle_image_eq ▸ hb)).1
        have hb2d : x ∈ (dec.h₂ i₁ i₂d).attachingBoundary.support := (ha₂.contact i₂d) ▸ ⟨hx_r2, hx2d⟩
        rw [(ha₂.entry i₂').framedCircle_image_eq, TowerStage.outletCircle, FramedCircle.image_eq_range_circle] at hb
        rw [(ha₂.entry i₂d).framedCircle_image_eq, TowerStage.outletCircle, FramedCircle.image_eq_range_circle] at hb2d
        rcases hb with ⟨θ₁, rfl⟩; rcases hb2d with ⟨θ₂, hEq⟩
        rw [FramedSurface.circle_outgoingBoundary, FramedSurface.circle_outgoingBoundary] at hEq
        have hpl := (dec.r₂ i₁).surface.embeddingOn_parametrization.injOn
          ((dec.r₂ i₁).surface.sites.torus_mem_surface i₂d.1.1.2 _
            (axes_subset_puncturedTorus (coordinateCircle_axes i₂d.1.2 θ₂)))
          ((dec.r₂ i₁).surface.sites.torus_mem_surface i₂'.1.1.2 _
            (axes_subset_puncturedTorus (coordinateCircle_axes i₂'.1.2 θ₁))) hEq
        have hsite := (dec.r₂ i₁).surface.sites.torusInclusion_eq i₂d.1.1.2 i₂'.1.1.2
          (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes i₂d.1.2 θ₂)))
          (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes i₂'.1.2 θ₁))) hpl
        have h1 : i₂'.1.1 = i₂.1.1 := Subtype.ext hsite.1.symm
        cases hf : i₂.1.2 <;> cases hf' : i₂'.1.2
        · exact hne2 (Subtype.ext (Prod.ext h1 (hf'.trans hf.symm)))
        · exact hne2d (Subtype.ext (Prod.ext h1 (by simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, hf'])))
        · exact hne2d (Subtype.ext (Prod.ext h1 (by simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, hf'])))
        · exact hne2 (Subtype.ext (Prod.ext h1 (hf'.trans hf.symm)))
      · exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hne2d) ⟨hx2', hb⟩ hx2d
    · refine disjoint_iUnion_left.mpr fun i₃ => ?_
      have hne : i₂ ≠ i₂d := (p1bStep3_dualStage2Outlet_ne dec i₂).symm
      have hsub : (dec.h₃ i₁ i₂ i₃).support ⊆ (dec.h₂ i₁ i₂).interiorSupport := by
        intro x hx; rw [dec.eq₃ i₁ i₂]
        refine ⟨Tower.child_subset (dec.h₃ i₁ i₂) i₃ hx, fun hb => ?_⟩
        have hr3 : x ∈ (dec.r₃ i₁ i₂).support := subset_union_left ((dec.r₃ i₁ i₂).surface.attachingBoundary_subset_image hb)
        have hc : x ∈ (dec.h₃ i₁ i₂ i₃).attachingBoundary.support := (ha₃.contact i₃) ▸ ⟨hr3, hx⟩
        rw [(ha₃.entry i₃).framedCircle_image_eq] at hc
        exact ((dec.r₃ i₁ i₂).surface.outgoingBoundary_subset_interior i₃.1 hc).2 hb
      exact (ha₂.sibling_interior_disjoint hne).mono_left hsub
  refine ⟨hKrest_cl, ?_, ?_, ?_⟩
  · refine Disjoint.union_left
      (hColL_symm.mono_right (image_mono (hKtor_sub_h1int.trans sdiff_subset))) ?_
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    exact Set.disjoint_left.mp hKtor_disj_Srest hx
      ((T6.injective (hSrest_sub_W hx) (hKtor_sub_W hy) hEq.symm) ▸ hy)
  · refine Disjoint.union_left
      (hColL_symm.mono_right (image_mono (hh2d_sub_h1int.trans sdiff_subset))) ?_
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    exact Set.disjoint_left.mp hh2d_disj_Srest hx
      ((T6.injective (hSrest_sub_W hx) (hh2d_sub_W hy) hEq.symm) ▸ hy)
  · rintro y ((⟨z, hz_t | hz_L, rfl⟩) | hcol)
    · rw [dec.eq₁] at hz_t
      rcases hz_t with hr1 | hh1
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨z, Or.inl (Or.inl (Or.inl hr1)), rfl⟩)))
      · rcases mem_iUnion.mp hh1 with ⟨i₁', hi₁'⟩
        by_cases h1 : i₁' = i₁
        · rw [h1, dec.eq₂ i₁] at hi₁'
          rcases hi₁' with hr2 | hh2
          · have hr2_img : z ∈ (dec.r₂ i₁).surface.image := by
              rcases hr2 with h | ⟨he, _⟩; exact h; cases he
            exact Or.inl (Or.inr ⟨z, hr2_img, rfl⟩)
          · rcases mem_iUnion.mp hh2 with ⟨i₂', hi₂'⟩
            by_cases h2 : i₂' = i₂
            · rw [h2, dec.eq₃ i₁ i₂] at hi₂'
              rcases hi₂' with hr3 | hh3
              · have hr3_img : z ∈ (dec.r₃ i₁ i₂).surface.image := by
                  rcases hr3 with h | ⟨he, _⟩; exact h; cases he
                exact Or.inr ⟨z, hr3_img, rfl⟩
              · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨z, Or.inr hh3, rfl⟩)))
            · by_cases h2d : i₂' = i₂d
              · rw [h2d] at hi₂'; exact Or.inl (Or.inl (Or.inr ⟨z, hi₂', rfl⟩))
              · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨z, Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i₂', ⟨h2, h2d⟩, hi₂'⟩)), rfl⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨z, Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i₁', h1, hi₁'⟩))), rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨z, hz_L, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hcol))))

end BaseRestPartition

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.uniDual_extPolarCollarMap_outlet_props
#print axioms Poincare4DModern.Core.uniDual_pinchBridgeCircle_continuous
#print axioms Poincare4DModern.Core.uniDual_thinCap_avoid_all_and_col
#print axioms Poincare4DModern.Core.uniDual_baseRest_props
