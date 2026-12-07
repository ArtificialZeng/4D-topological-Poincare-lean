import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03B_CoreAvoidExtTMinus4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03C1_ExtCollarLiftAndKproj4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_02C2_SurfaceClear4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_01_Unified3PassInterface4D

/-!
# Pillar 1B Direct V2 Step 3A (Route B) — Part 3C2: Unobstructed `body5`-Clear Stage-3 Dual-Sphere Factory
(`OAI_SwarmP1BDirect_Step3A_RouteB_03C2_Body5ClearDualFactory4D`)

Constructs the 100%-unobstructed Stage-3 balanced dual-sphere factory
**`p1bStep3A_routeB_body5Clear_stage3_dualSpheres`** producing `P1BStep3SurfaceDualSpheres` on
`(dec.r₃ i₁ i₂).surface` inside `T6.Φ '' T6.W \ (K_ext ∪ T6.Φ '' fplusTowerBody (dec.h₂ i₁ i₂d) ∪ T6.Φ '' (dec.r₂ i₁).surface.image)`:
- Uses compiled `fplus_lift_oaiStage6_inner_coreAvoid` (`FPlus_01A`, zero `.first`-cap framing
  obstruction!) + `fplus_lift_oaiTower_step_coreAvoid` (`FPlus_01B`) +
  `p1bStep3A_lift_oaiTower_step_extCollar_coreAvoid` (`RouteB_03C1`) to lift `dec.h₂ i₁ i₂d`
  directly with `extCollar` inside `T6.W ∩ T6.Φ ⁻¹' K_extᶜ`.
- Uses compiled `p1bStep3A_oaiStage_to_smoothModelSurface_extCollar` (`RouteB_03A`) directly on
  `dec.r₃ i₁ i₂` (no `G₃_self` needed!).
- Runs compiled `p1bStep3A_Kproj_disj_r3Dual` (`RouteB_03C1`) + `p1bStep3A_exterior_TMinus_coreAvoid`
  (`RouteB_03B`) + `p1bStep3_symContract_height3_to_height2_pushOff` (`GropeHeightRed4D`) +
  `p1bStep3A_lemma18_2_split_height0_avoid_ZT` (`RouteB_03B`) +
  `p1bStep3_sub1E_build_flatPatch_on_collar` (`Sub1E_03B`) +
  `p1bStep3A_polarCollar_homeo_props` (`RouteB_03C1`).

Powers Half-1 `(+)`-cap separation (`F_+^1`) and Prop. 18.1 Step 1 with zero framing obstructions!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — `extPolarCollarMap` Outlet Bounds, Collar Thinning & Flat-Patch Transversality -/

section DualFactoryHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- At `‖u‖ = 1`, `p1bStep3A_extPolarCollarMap` agrees identically with `p1bStep3_polarCollarMap`. -/
lemma routeB_extPolarCollarMap_eq_polar_on_sphere {η δ ρ Λ sgn : ℝ}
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

/-- Outer-band outlet properties for `p1bStep3A_extPolarCollarMap` on `1 - η / 8 ≤ ‖u‖ ≤ 1`,
`‖v‖ ≤ 1` (covering both `‖u‖ ≤ 1 - δ/2` and `1 - δ/2 < ‖u‖ ≤ 1` uniformly!). -/
lemma routeB_extPolarCollarMap_outlet_props {η δ ρ Λ sgn : ℝ}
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
    have hχΛ_nn : 0 ≤ χ * Λ := mul_nonneg hχ.1 hΛ0.le
    have hχΛ_le : χ * Λ ≤ 1 / 2 := by nlinarith only [hχ.1, hχ.2, hΛ0, hΛ2]
    have hamp_ge1 : 1 ≤ amp := by
      dsimp only [amp, p1bStep3A_extAmp]
      have : 0 ≤ (χ * Λ) * (1 - ‖u‖) := mul_nonneg hχΛ_nn (by linarith only [hu_hi])
      linarith only [this]
    have hamp_le2 : amp ≤ 2 := by
      dsimp only [amp, p1bStep3A_extAmp]
      have h1 : (χ * Λ) * (1 - ‖u‖) ≤ (1 / 2 : ℝ) * 1 :=
        mul_le_mul hχΛ_le (by linarith only [hu_lo, hη1]) (by linarith only [hu_hi]) (by norm_num)
      linarith only [h1]
    have hρamp_pos : 0 < ρ * amp := mul_pos hρ0 (by linarith only [hamp_ge1])
    have hρamp_le : ρ * amp ≤ 2 * ρ := by nlinarith only [hρ0, hamp_le2]
    have hρamp_cos_pos : 0 < ρ * amp * Real.cos (v 1 / 8) :=
      mul_pos hρamp_pos (by linarith only [hcos_ge])
    have hρamp_cos_le : ρ * amp * Real.cos (v 1 / 8) ≤ 2 * ρ :=
      (mul_le_mul_of_nonneg_left hcos_le hρamp_pos.le).trans (by linarith only [hρamp_le])
    set R := (1 - χ) * ‖u‖ + χ - ρ * amp * Real.cos (v 1 / 8)
    have h1mR_eq : 1 - R = (1 - χ) * (1 - ‖u‖) + ρ * amp * Real.cos (v 1 / 8) := by dsimp [R]; ring
    have h1mχ_nn : 0 ≤ (1 - χ) * (1 - ‖u‖) := mul_nonneg (by linarith only [hχ.2]) (by linarith only [hu_hi])
    have h1mχ_le : (1 - χ) * (1 - ‖u‖) ≤ η / 8 := by
      have h1 : (1 - χ) * (1 - ‖u‖) ≤ 1 * (η / 8) :=
        mul_le_mul (by linarith only [hχ.1]) (by linarith only [hu_lo]) (by linarith only [hu_hi]) zero_le_one
      linarith only [h1]
    have h1mR_pos : 0 < 1 - R := by rw [h1mR_eq]; linarith only [h1mχ_nn, hρamp_cos_pos]
    have h1mR_le : 1 - R ≤ η / 8 + 2 * ρ := by rw [h1mR_eq]; linarith only [h1mχ_le, hρamp_cos_le]
    have hR_pos : 0 < R := by linarith only [h1mR_le, hη1, hρ_lt16]
    have hR_le1 : R ≤ 1 := by linarith only [h1mR_pos]
    have hu_pos : 0 < ‖u‖ := by linarith only [hu_lo, hη1]
    have hw1_norm : ‖w_pol.1‖ = R := by
      dsimp only [w_pol]; rw [hweq]; dsimp only [p1bStep3A_extRadNorm2D]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR_pos.le hu_pos.le),
        LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hu_pos.ne']
    have hw2_re : w_pol.2.re = (ρ / 8) * v 0 := by dsimp only [w_pol]; rw [hweq]
    have hw2_im : w_pol.2.im = sgn * (ρ * amp * Real.sin (v 1 / 8)) := by dsimp only [w_pol]; rw [hweq]; rfl
    have hw2_re_abs : |w_pol.2.re| ≤ ρ / 8 := by
      rw [hw2_re, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ρ / 8)]
      nlinarith only [hρ0, hv0]
    have hw2_im_abs : |w_pol.2.im| ≤ 2 * ρ := by
      rw [hw2_im, abs_mul, hsgn, one_mul, abs_mul, abs_of_pos hρamp_pos]
      exact (mul_le_mul_of_nonneg_left hsin_le hρamp_pos.le).trans (by linarith only [hρamp_le])
    have hw2_norm : ‖w_pol.2‖ ≤ 3 * ρ := by
      have hsq : ‖w_pol.2‖ ^ 2 ≤ (3 * ρ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hr2 : w_pol.2.re ^ 2 ≤ (ρ / 8) ^ 2 := by
          rw [← sq_abs]; nlinarith only [hw2_re_abs, abs_nonneg w_pol.2.re, hρ0]
        have hi2 : w_pol.2.im ^ 2 ≤ (2 * ρ) ^ 2 := by
          rw [← sq_abs]; nlinarith only [hw2_im_abs, abs_nonneg w_pol.2.im, hρ0]
        nlinarith only [hr2, hi2, hρ0]
      nlinarith only [hsq, norm_nonneg w_pol.2, hρ0]
    have hout_re : out.2.re = f.signedDistance (1 - R) := by
      dsimp only [out, TorusFactor.outletCoordinates]; rw [hw1_norm]; simp [toComplex]
    have hout_im : out.2.im = w_pol.2.im := by
      dsimp only [out, TorusFactor.outletCoordinates]; simp [toComplex]
    have hout_norm_le : ‖out.2‖ ≤ η / 8 + 4 * ρ := by
      have hsq : ‖out.2‖ ^ 2 ≤ (η / 8 + 4 * ρ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hout_re, hout_im]
        have hf2 : (f.signedDistance (1 - R)) ^ 2 = (1 - R) ^ 2 := by
          cases f
          · simp [TorusFactor.signedDistance]
          · simp [TorusFactor.signedDistance]; ring
        have hi2 : w_pol.2.im ^ 2 ≤ (2 * ρ) ^ 2 := by
          rw [← sq_abs]; nlinarith only [hw2_im_abs, abs_nonneg w_pol.2.im, hρ0]
        have h1m2 : (1 - R) ^ 2 ≤ (η / 8 + 2 * ρ) ^ 2 := by
          nlinarith only [h1mR_pos, h1mR_le, hη0, hρ0]
        nlinarith only [hf2, hi2, h1m2, hη0, hρ0]
      nlinarith only [hsq, norm_nonneg out.2, hη0, hρ0]
    refine ⟨fun hf => by rw [hout_re, hf]; exact h1mR_pos,
      fun hf => by rw [hout_re, hf]; change -(1 - R) < 0; linarith only [h1mR_pos],
      hout_norm_le, hw2_re_abs, hw1_norm ▸ hR_le1, hw1_norm ▸ h1mR_le, hw2_norm, fun hlt => ?_⟩
    have hsq_gt : ρ ^ 2 < ‖out.2‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hout_re, hout_im, hw2_im]
      have hf2 : (f.signedDistance (1 - R)) ^ 2 = (1 - R) ^ 2 := by
        cases f
        · simp [TorusFactor.signedDistance]
        · simp [TorusFactor.signedDistance]; ring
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
      · have h1m_pos' : 0 < (1 - χ) * (1 - ‖u‖) := by rw [hχ0]; linarith only [hlt]
        have hρ_le_ra : ρ ≤ ρ * amp := by nlinarith only [hρ0, hamp_ge1]
        nlinarith only [hterm_ge, hρ_le_ra, h1m_pos', hρamp_cos_pos, hρ0]
      · have hχp : 0 < χ := lt_of_le_of_ne hχ.1 (Ne.symm hχ0)
        have hamp_gt : 1 < amp := by
          dsimp only [amp, p1bStep3A_extAmp]
          have : 0 < (χ * Λ) * (1 - ‖u‖) := mul_pos (mul_pos hχp hΛ0) (by linarith only [hlt])
          linarith only [this]
        have hρ_lt_ra : ρ < ρ * amp := by nlinarith only [hρ0, hamp_gt]
        nlinarith only [hterm_ge, hρ_lt_ra, h1mχ_nn, hρamp_cos_pos, hρ0]
    nlinarith only [hsq_gt, norm_nonneg out.2, hρ0]

/-- Thin the normal fiber of a framing-injective cap `C : SmoothCap4D b` so its outer collar
`{p | 2 / 3 ≤ ‖p.1‖}` avoids any closed set `Z` disjoint from `C.disc.core '' {u | 2 / 3 ≤ ‖u‖} ∪ range b.map`. -/
lemma routeB_thinCollar_disj_closed {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hInj : Function.Injective C.disc.framing)
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hCore_Z : Disjoint (C.disc.core '' {u : ClosedD2 | 2 / 3 ≤ ‖(u : Euc2)‖}) Z)
    (hBdy_Z : Disjoint (Set.range b.map) Z) :
    ∃ C' : SmoothCap4D b,
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      Function.Injective C'.disc.framing ∧
      Disjoint (C'.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) Z := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S_att : Set Euc4 := handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}
  have hSatt_cpt : IsCompact S_att :=
    ((isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact).image
      isEmbedding_handleToEuc4.continuous
  have hSatt_V : S_att ⊆ C.disc.extMap ⁻¹' Zᶜ := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_preimage, C.disc.extMap_eq, C.disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩]
    exact Set.disjoint_left.mp hBdy_Z (mem_range_self _)
  obtain ⟨η₁, hη₁_pos, hη₁_sub⟩ :=
    hSatt_cpt.exists_thickening_subset_open (hZ_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) hSatt_V
  let R : ℝ := max (3 / 4) (1 - η₁ / 2)
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hR1 : R < 1 := max_lt (by norm_num) (by linarith)
  let K_in : Set Euc4 := euc2ProdToEuc4 '' ({u : Euc2 | 2 / 3 ≤ ‖u‖ ∧ ‖u‖ ≤ R} ×ˢ ({(0 : Euc2)} : Set Euc2))
  have hKin_cpt : IsCompact K_in := by
    have hA : IsCompact {u : Euc2 | 2 / 3 ≤ ‖u‖ ∧ ‖u‖ ≤ R} :=
      (isCompact_closedBall (0 : Euc2) R).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun _ h => mem_closedBall_zero_iff.mpr h.2)
    exact (hA.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKin_V : K_in ⊆ C.disc.extMap ⁻¹' Zᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨hlo, hhi⟩, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst hv0
    have hu1 : ‖u‖ ≤ 1 := hhi.trans hR1.le
    change discCoreMap4D C.disc u ∈ Zᶜ
    rw [discCoreMap4D_eq_core C.disc ⟨u, mem_closedBall_zero_iff.mpr hu1⟩]
    exact Set.disjoint_left.mp hCore_Z ⟨⟨u, mem_closedBall_zero_iff.mpr hu1⟩, hlo, rfl⟩
  obtain ⟨η₂, hη₂_pos, hη₂_sub⟩ :=
    hKin_cpt.exists_thickening_subset_open (hZ_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) hKin_V
  let ρ : ℝ := min 1 (η₂ / 2)
  have hρ0 : 0 < ρ := lt_min zero_lt_one (half_pos hη₂_pos)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  let C' : SmoothCap4D b := C.thinNormal hρ0 hρ1 hR0 hR1
  have hFr_eq (p : StandardHandle) :
      C'.disc.framing p = C.disc.framing (p.1, ⟨thinNormalScale ρ R ‖(p.1 : Euc2)‖ • p.2.1,
        mem_closedBall_zero_iff.mpr (by
          have hb := thinNormalScale_bounds (r₀ := R) hρ1 ‖(p.1 : Euc2)‖
          rw [norm_smul, Real.norm_of_nonneg (hρ0.le.trans hb.1)]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, hb.2, norm_nonneg p.2.1, hρ0.le.trans hb.1])⟩) := by
    rw [← C'.disc.extMap_eq]
    change C.disc.extMap (thinNormalMap4D ρ R (handleToEuc4 p)) = _
    rw [← C.disc.extMap_eq]; congr 1
    simp [thinNormalMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨C', C.thinNormal_range_subset hρ0 hρ1 hR0 hR1, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨(p.1, ⟨thinNormalScale ρ R ‖(p.1 : Euc2)‖ • p.2.1, ?_⟩), hp, (hFr_eq p).symm⟩
    have hb := thinNormalScale_bounds (r₀ := R) hρ1 ‖(p.1 : Euc2)‖
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ0.le.trans hb.1)]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, hb.2, norm_nonneg p.2.1, hρ0.le.trans hb.1]
  · intro u
    rw [← discCoreMap4D_eq_core C'.disc u, ← discCoreMap4D_eq_core C.disc u]
    change C.disc.extMap (thinNormalMap4D ρ R (euc2ProdToEuc4 (u.1, 0))) = _
    rw [thinNormalMap4D_core]; rfl
  · intro p₁ p₂ hEq
    rw [hFr_eq p₁, hFr_eq p₂] at hEq
    have hpair := hInj hEq
    have hu : p₁.1 = p₂.1 := (Prod.mk.inj hpair).1
    have hv := congrArg Subtype.val (Prod.mk.inj hpair).2
    dsimp only at hv; rw [hu] at hv
    have hsc_pos : 0 < thinNormalScale ρ R ‖(p₂.1 : Euc2)‖ :=
      lt_of_lt_of_le hρ0 (thinNormalScale_bounds (r₀ := R) hρ1 _).1
    exact Prod.ext hu (Subtype.ext (smul_right_injective Euc2 hsc_pos.ne' hv))
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp23, rfl⟩
    by_cases hp : ‖(p.1 : Euc2)‖ ≤ R
    · rw [C.thinNormal_framing_of_le hρ0 hρ1 hR0 hR1 p hp]
      apply hη₂_sub
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
        ⟨(p.1.1, 0), ⟨⟨hp23, hp⟩, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at h
      nlinarith [h, min_le_right (1 : ℝ) (η₂ / 2), mem_closedBall_zero_iff.mp p.2.2, hη₂_pos]
    · rw [hFr_eq p, ← C.disc.extMap_eq]
      have hgt : R < ‖(p.1 : Euc2)‖ := not_le.mp hp
      have hp_pos : 0 < ‖(p.1 : Euc2)‖ := hR0.trans hgt
      let u₁ : ClosedD2 := ⟨‖(p.1 : Euc2)‖⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne'])⟩
      have hu₁_norm : ‖(u₁ : Euc2)‖ = 1 := by
        dsimp [u₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
      let sv := thinNormalScale ρ R ‖(p.1 : Euc2)‖
      have hsv_le : ‖sv • p.2.1‖ ≤ 1 := by
        have hb := thinNormalScale_bounds (r₀ := R) hρ1 ‖(p.1 : Euc2)‖
        rw [norm_smul, Real.norm_of_nonneg (hρ0.le.trans hb.1)]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, hb.2, norm_nonneg p.2.1, hρ0.le.trans hb.1]
      let q : StandardHandle := (u₁, ⟨sv • p.2.1, mem_closedBall_zero_iff.mpr hsv_le⟩)
      apply hη₁_sub
      refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 q, ⟨q, hu₁_norm, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold handleToEuc4
      have h := norm_euc2ProdToEuc4_sub_le p.1.1 (sv • p.2.1) u₁.1 (sv • p.2.1)
      rw [sub_self, norm_zero, add_zero] at h
      have hdiff : p.1.1 - u₁.1 = (1 - ‖(p.1 : Euc2)‖⁻¹) • p.1.1 := by simp [u₁, sub_smul]
      have hd_eq : ‖p.1.1 - u₁.1‖ = 1 - ‖(p.1 : Euc2)‖ := by
        rw [hdiff, norm_smul, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hp_pos).mpr (mem_closedBall_zero_iff.mp p.1.2)))]
        field_simp [hp_pos.ne']; ring
      have hR_ge : 1 - η₁ / 2 ≤ R := le_max_right _ _
      linarith

/-- Transfer 4D transversality from `p1bStep2_planeChartMap S Φ_emb (·, 0)` to any embedded
`CInfFramedDisc` `F_patch` whose core factors through `S.parametrization ∘ S.sites.planeInclusion ∘ z_patch`. -/
lemma routeB_F_transv_of_plane (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b_F : FramedDiskBoundary M K_obs} (F_patch : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p)))
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    (z_patch : ClosedD2 → ℂ) (hz_cont : Continuous z_patch)
    (hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2) ∧
      F_patch.core x = Φ_emb (S.parametrization (S.sites.planeInclusion (z_patch x)))) :
    ∀ (α : Euc2 → M) (y x : Euc2) (hx : x ∈ OpenD2),
      α y = discCoreMap4D F_patch x →
      manifoldTransverseSign4D orient α
        (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0)))
        y (complexToEuc2CLE_A8 (z_patch ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
      manifoldTransverseSign4D orient α (discCoreMap4D F_patch) y x ≠ 0 := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K_pl : Set Euc2 := (complexToEuc2CLE_A8 ∘ z_patch) '' univ
  have hKpl_cpt : IsCompact K_pl := isCompact_univ.image (complexToEuc2CLE_A8.continuous.comp hz_cont)
  have hKpl_src : ∀ u ∈ K_pl, complexToEuc2CLE_A8.symm u ∈ S.sites.planeChartSource := by
    rintro _ ⟨q, -, rfl⟩
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hrem := (hz_props q).1.2
    rw [HandleSites.planeChartSource, S.sites.remainingPlane_iff]
    rw [S.sites.remainingPlane_iff] at hrem
    intro p hp hmem
    exact hrem p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))
  have hKpl_disk : ∀ u ∈ K_pl, ‖u‖ ≤ 1 := by
    rintro _ ⟨q, -, rfl⟩
    simp only [Function.comp_apply, complexToEuc2CLE_A8_norm]
    exact (mem_ball_zero_iff.mp (hz_props q).1.1).le
  obtain ⟨W_pl, inv_pl, r_norm, hr_pos, hWpl_o, hFWpl_o, hFpl_cd, hinv_cd, hleft, hright, _, _, hBox⟩ :=
    p1bStep2_framedSurface_planeChart S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hKpl_cpt hKpl_src hKpl_disk
  intro α y x hx hEq hSign
  let xC : ClosedD2 := ⟨x, ball_subset_closedBall hx⟩
  let u₀ : Euc2 := complexToEuc2CLE_A8 (z_patch xC)
  have hEq_core : discCoreMap4D F_patch x = p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u₀, 0)) := by
    rw [discCoreMap4D_eq_core F_patch xC, (hz_props xC).2]
    unfold p1bStep2_planeChartMap FramedSurface.parametrization HandleSites.thickenedBase
    simp [u₀]
  have hTr_pl : IsManifoldTransverseAt 4 α
      (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0))) y u₀ :=
    (manifoldTransverseSign4D_ne_zero_iff_transverse orient (hEq.trans hEq_core)).mp hSign
  refine (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mpr ?_
  intro hEq_pt
  have hspan_pl := hTr_pl (hEq_pt.trans hEq_core)
  -- Express `discCoreMap4D F_patch = (fun u => planeChartMap (u, 0)) ∘ φ` near `x`!
  let φ : Euc2 → Euc2 := fun u => (euc4ToEuc2Prod (inv_pl (discCoreMap4D F_patch u))).1
  have hcm_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D F_patch) :=
    F_patch.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hu0_W : euc2ProdToEuc4 (u₀, 0) ∈ W_pl :=
    hBox u₀ ⟨xC, trivial, rfl⟩ 0 (by simpa using hr_pos)
  have hfx_FW : discCoreMap4D F_patch x ∈ p1bStep2_planeChartMap S Φ_emb '' W_pl :=
    ⟨euc2ProdToEuc4 (u₀, 0), hu0_W, hEq_core.symm⟩
  have hφ_at : ContDiffAt ℝ ∞ φ x := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (inv_pl ∘ discCoreMap4D F_patch) x :=
      (hinv_cd.contMDiffAt (hFWpl_o.mem_nhds hfx_FW)).comp x (hcm_cd.contMDiffAt)
    exact euc4FstCLM.contDiff.contDiffAt.comp x (contMDiffAt_iff_contDiffAt.mp h1)
  have hφ_x : φ x = u₀ := by
    dsimp only [φ]; rw [hEq_core, hleft _ hu0_W, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hEv_eq : discCoreMap4D F_patch =ᶠ[𝓝 x]
      (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0))) ∘ φ := by
    have hO : IsOpen (OpenD2 ∩ discCoreMap4D F_patch ⁻¹' (p1bStep2_planeChartMap S Φ_emb '' W_pl)) :=
      isOpen_ball.inter (hFWpl_o.preimage hcm_cd.continuous)
    filter_upwards [hO.mem_nhds ⟨hx, hfx_FW⟩] with u hu
    let uC : ClosedD2 := ⟨u, ball_subset_closedBall hu.1⟩
    let w_u : Euc2 := complexToEuc2CLE_A8 (z_patch uC)
    have hwu_W : euc2ProdToEuc4 (w_u, 0) ∈ W_pl :=
      hBox w_u ⟨uC, trivial, rfl⟩ 0 (by simpa using hr_pos)
    have heq_u : discCoreMap4D F_patch u = p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (w_u, 0)) := by
      rw [discCoreMap4D_eq_core F_patch uC, (hz_props uC).2]
      unfold p1bStep2_planeChartMap FramedSurface.parametrization HandleSites.thickenedBase
      simp [w_u]
    have hφ_u : φ u = w_u := by
      dsimp only [φ]; rw [heq_u, hleft _ hwu_W, euc4ToEuc2Prod_euc2ProdToEuc4]
    change discCoreMap4D F_patch u = p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (φ u, 0))
    rw [hφ_u]; exact heq_u
  -- Chain rule: `fderiv (chart ∘ F_core) x = fderiv (chart ∘ planeCore) u₀ ∘ fderiv φ x`.
  let ψ_pl : Euc2 → Euc4 := chartAt Euc4 (α y) ∘ fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0))
  have hψpl_diff : DifferentiableAt ℝ ψ_pl u₀ := by
    have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (α y)) (p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u₀, 0))) := by
      rw [← hEq_core, ← hEq_pt]
      exact contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    have hpl : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
        (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0))) u₀ := by
      change ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
        (p1bStep2_planeChartMap S Φ_emb ∘ fun u => euc2ProdToEuc4 (u, 0)) u₀
      exact (hFpl_cd.contMDiffAt (hWpl_o.mem_nhds hu0_W)).comp u₀
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp (hch.comp u₀ hpl)).differentiableAt (by simp)
  have hφ_diff : DifferentiableAt ℝ φ x := hφ_at.differentiableAt (by simp)
  have hfderiv_eq : fderiv ℝ (chartAt Euc4 (α y) ∘ discCoreMap4D F_patch) x =
      (fderiv ℝ ψ_pl u₀).comp (fderiv ℝ φ x) := by
    have hev : (chartAt Euc4 (α y) ∘ discCoreMap4D F_patch) =ᶠ[𝓝 x] (ψ_pl ∘ φ) :=
      hEv_eq.fun_comp (chartAt Euc4 (α y))
    rw [hev.fderiv_eq, fderiv_comp x (hφ_x.symm ▸ hψpl_diff) hφ_diff, hφ_x]
  -- `fderiv (chart ∘ F_core) x` is injective because `F_patch.extMap` has bijective `fderiv` at `(x, 0)`!
  have hcore_inj : Function.Injective (fderiv ℝ (chartAt Euc4 (α y) ∘ discCoreMap4D F_patch) x) := by
    let p_x : StandardHandle := (xC, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hbij_ext := hF_bij p_x
    have hpt_eq : F_patch.extMap (handleToEuc4 p_x) = α y := by
      rw [hEq_pt]; rfl
    rw [hpt_eq] at hbij_ext
    let ι : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)
    have hι_inj : Function.Injective ι := fun a b h => by
      have h1 : (euc4ToEuc2Prod (euc2ProdToEuc4 (a, 0))).1 = (euc4ToEuc2Prod (euc2ProdToEuc4 (b, 0))).1 :=
        congrArg (fun z => (euc4ToEuc2Prod z).1) h
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h1
    have hF_ext_diff : DifferentiableAt ℝ (chartAt Euc4 (α y) ∘ F_patch.extMap) (handleToEuc4 p_x) := by
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (α y)) (F_patch.extMap (handleToEuc4 p_x)) := by
        rw [hpt_eq]
        exact contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp _ F_patch.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hcomp_eq : (chartAt Euc4 (α y) ∘ discCoreMap4D F_patch) = (chartAt Euc4 (α y) ∘ F_patch.extMap) ∘ ι := by
      funext u; rfl
    rw [hcomp_eq, fderiv_comp x (show DifferentiableAt ℝ _ (ι x) from hF_ext_diff) ι.differentiableAt, ι.fderiv]
    exact hbij_ext.1.comp hι_inj
  have hφ_inj : Function.Injective (fderiv ℝ φ x) := fun v₁ v₂ h =>
    hcore_inj (by rw [hfderiv_eq]; simp [h])
  have hφ_surj : Function.Surjective (fderiv ℝ φ x) :=
    LinearMap.injective_iff_surjective.mp hφ_inj
  have hrng_eq : LinearMap.range (fderiv ℝ (chartAt Euc4 (α y) ∘ discCoreMap4D F_patch) x).toLinearMap =
      LinearMap.range (fderiv ℝ ψ_pl u₀).toLinearMap := by
    rw [hfderiv_eq]
    ext v; constructor
    · rintro ⟨w, rfl⟩; exact ⟨fderiv ℝ φ x w, rfl⟩
    · rintro ⟨w, rfl⟩; obtain ⟨w', rfl⟩ := hφ_surj w; exact ⟨w', rfl⟩
  change LinearMap.range (fderiv ℝ (chartAt Euc4 (α y) ∘ α) y).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (α y) ∘ discCoreMap4D F_patch) x).toLinearMap = ⊤
  rw [hrng_eq]
  exact hspan_pl

set_option maxHeartbeats 800000 in
/-- Composed height-3 `extCollar` core-avoiding lift of any Stage-2 child `dec.h₂ i₁ o` inside
`W_clean := T6.W ∩ T6.Φ ⁻¹' K_extᶜ`, avoiding `K_ext` globally and avoiding
`T6.Φ '' fplusTowerBody (dec.h₂ i₁ o)` on every nonzero rotated shift `shrinkOuterCollar.subGropeRot`. -/
lemma routeB_lift_stage2_child_extCollar_body5
    {ε : ControlRadius} {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    [SecondCountableTopology M]
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (o : (dec.r₂ i₁).Outlet)
    {W_clean U_box : Set complexTwoSpace}
    (hWcl_o : IsOpen W_clean) (hWcl_W : W_clean ⊆ T6.W)
    (hSup_Wcl : (dec.h₂ i₁ o).support ⊆ W_clean)
    (hUbox_o : IsOpen U_box) (hUbox_Wcl : U_box ⊆ W_clean)
    (hUbox_int : (dec.h₂ i₁ o).interiorSupport ⊆ U_box)
    {η δ Λ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ (dec.r₃ i₁ o).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace),
      0 < ρ_max ∧ IsCompact K_body ∧ K_body ⊆ U_box ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
        ∀ {b : FramedDiskBoundary M OG.obstacleWExt} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = T6.Φ ((dec.h₂ i₁ o).attachingBoundary.chart
              (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p.1))))) →
          ∃ (G : SmoothModelGrope4D b 3) (η_col : ℝ),
            0 < η_col ∧ η_col ≤ δ / 4 ∧
            (∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
              G.stage.baseMap (handleToEuc4 p) =
                T6.Φ ((dec.h₂ i₁ o).attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.bodyCarrier G ⊆ T6.Φ '' W_clean ∧
            (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
              y ∈ T6.Φ '' K_body ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = T6.Φ ((dec.h₂ i₁ o).attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.capsCarrier G ⊆ T6.Φ '' K_body ∧
            SmoothModelGrope4D.openCapsCarrier G ⊆ T6.Φ '' K_body ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
              {β ρ_s : ℝ} (_hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 3)
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
              have hρ32 : ρ_s ≤ 1 / 32 := by
                have h1 : |Real.sin β| ≤ 1 / 200 :=
                  Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 3))
                linarith
              Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier
                (T6.Φ '' fplusTowerBody (dec.h₂ i₁ o))) := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ o) (dec.h₃ i₁ o)).Admissible := dec.eq₃ i₁ o ▸ ha₂.sub o
  have ha₄ (i₃) : (Tower.attach (dec.r₄ i₁ o i₃) (dec.h₄ i₁ o i₃)).Admissible := dec.eq₄ i₁ o i₃ ▸ ha₃.sub i₃
  have ha₅ (i₃ i₄) : (Tower.attach (dec.r₅ i₁ o i₃ i₄) (dec.h₅ i₁ o i₃ i₄)).Admissible :=
    dec.eq₅ i₁ o i₃ i₄ ▸ (ha₄ i₃).sub i₄
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ T6.Φ W_clean := T6.smooth.mono hWcl_W
  have hΦ_bij : ∀ y ∈ W_clean, Function.Bijective (fderiv ℝ (chartAt Euc4 (T6.Φ y) ∘ T6.Φ) y) :=
    fun y hy => T6.regular y (hWcl_W hy)
  have hΦ_inj : InjOn T6.Φ W_clean := T6.injective.mono hWcl_W
  have hWcl_obs : Disjoint (T6.Φ '' W_clean) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub (image_mono hWcl_W hx))
  have hs₃ : (Tower.attach (dec.r₃ i₁ o) (dec.h₃ i₁ o)).support ⊆ W_clean := dec.eq₃ i₁ o ▸ hSup_Wcl
  have hres := p1bStep3A_lift_oaiTower_step_extCollar_coreAvoid (K := OG.obstacleWExt) (d := 2)
    (dec.r₃ i₁ o) (dec.h₃ i₁ o) (by obtain ⟨x⟩ := dec.ne₃ i₁ o; exact ⟨x.1, x.2⟩)
    ha₃ hWcl_o hΦ_cd hΦ_bij hΦ_inj hs₃ hWcl_obs hUbox_o hUbox_Wcl (dec.eq₃ i₁ o ▸ hUbox_int)
    (fun i₃ U₃ hU₃_o hU₃_sub hU₃_int _ => by
      have hs₄ : (Tower.attach (dec.r₄ i₁ o i₃) (dec.h₄ i₁ o i₃)).support ⊆ W_clean :=
        dec.eq₄ i₁ o i₃ ▸ (Tower.child_subset (dec.h₃ i₁ o) i₃).trans hs₃
      have hStep4 := fplus_lift_oaiTower_step_coreAvoid (K := OG.obstacleWExt) (d := 1)
        (dec.r₄ i₁ o i₃) (dec.h₄ i₁ o i₃) (by obtain ⟨x⟩ := dec.ne₄ i₁ o i₃; exact ⟨x.1, x.2⟩)
        (ha₄ i₃) hWcl_o hΦ_cd hΦ_bij hΦ_inj hs₄ hWcl_obs hU₃_o (hU₃_sub.trans hUbox_Wcl)
        (dec.eq₄ i₁ o i₃ ▸ hU₃_int)
        (fun i₄ U₄ hU₄_o hU₄_sub hU₄_int _ => by
          have hs₅ : (Tower.attach (dec.r₅ i₁ o i₃ i₄) (dec.h₅ i₁ o i₃ i₄)).support ⊆ W_clean :=
            dec.eq₅ i₁ o i₃ i₄ ▸ (Tower.child_subset (dec.h₄ i₁ o i₃) i₄).trans hs₄
          have hStep5 := fplus_lift_oaiTower_step_coreAvoid (K := OG.obstacleWExt) (d := 0)
            (dec.r₅ i₁ o i₃ i₄) (dec.h₅ i₁ o i₃ i₄) (by obtain ⟨x⟩ := dec.ne₅ i₁ o i₃ i₄; exact ⟨x.1, x.2⟩)
            (ha₅ i₃ i₄) hWcl_o hΦ_cd hΦ_bij hΦ_inj hs₅ hWcl_obs hU₄_o (hU₄_sub.trans (hU₃_sub.trans hUbox_Wcl))
            (dec.eq₅ i₁ o i₃ i₄ ▸ hU₄_int)
            (fun i₅ U₅ hU₅_o hU₅_sub hU₅_int hU₅_disj => by
              have hEq6 := dec.eq₆ i₁ o i₃ i₄ i₅
              have hr₆_W : (dec.r₆ i₁ o i₃ i₄ i₅).support ⊆ W_clean :=
                (Tower.stage (dec.h₆ i₁ o i₃ i₄ i₅)).trans
                  ((hEq6 ▸ Tower.child_subset (dec.h₅ i₁ o i₃ i₄) i₅).trans hs₅)
              have hr₆_int : (dec.r₆ i₁ o i₃ i₄ i₅).interiorSupport ⊆ U₅ := fun x hx => by
                apply hU₅_int; rw [hEq6]; exact Tower.stageInterior_subset _ hx
              have h6 := fplus_lift_oaiStage6_inner_coreAvoid (K := OG.obstacleWExt)
                (dec.r₆ i₁ o i₃ i₄ i₅) (dec.h₆ i₁ o i₃ i₄ i₅)
                hWcl_o hΦ_cd hΦ_bij hΦ_inj hr₆_W hWcl_obs hU₅_o
                (hU₅_sub.trans (hU₄_sub.trans (hU₃_sub.trans hUbox_Wcl))) hr₆_int
                (by simpa [hEq6] using hU₅_disj)
              simpa [hEq6] using h6)
          simpa [dec.eq₅ i₁ o i₃ i₄] using hStep5)
      simpa [dec.eq₄ i₁ o i₃] using hStep4)
    hη0 hη1 hη_sites hδ0 hδ_η hΛ0 hΛ2
  simpa [dec.eq₃ i₁ o] using hres

end DualFactoryHelpers

/-! ## Section 2 — Unobstructed `body5`-Clear Stage-3 Dual-Sphere Factory -/

section Body5ClearDualFactory

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma routeB_norm_zero_s_le_one {s : ℝ} (hs : |s| ≤ 1 / 8) :
    ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ≤ 1 := by
  have hsq : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ^ 2 = s ^ 2 := by rw [euc2_norm_sq_expand]; simp
  nlinarith only [(abs_le.mp hs).1, (abs_le.mp hs).2, hsq, norm_nonneg (WithLp.toLp 2 ![0, s] : Euc2)]

set_option maxHeartbeats 2400000 in
/-- **Steps 8–10 of `RouteB_03C2`**: Given an exterior height-3 grope `T_ext` and meridional disk
`D_ext` (from `p1bStep3A_exterior_TMinus_coreAvoid`) hitting `S_B`'s outer collar (which parameterizes
an outer polar band of `r₃_surf`), contracts `T_ext` (height `3 → 2`), splits into `N` pairwise-disjoint
balanced dual spheres `(Δ0 q, M0 q, V_seam q)`, builds the flat patch `F_patch`, and packages
`P1BStep3SurfaceDualSpheres`! -/
private theorem routeB_body5Clear_finish_dualSpheres
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (r₃_surf : FramedSurface) (hr₃_W : r₃_surf.image ⊆ T6.W)
    (hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt)
    {K_avoid : Set M} (hKavoid_cl : IsClosed K_avoid)
    {b₂' : FramedDiskBoundary M OG.obstacleWExt}
    (S₂' : SmoothModelSurfaceStage4D b₂')
    (j' : Fin S₂'.toThickened.genus)
    (S_B : SmoothModelSurfaceStage4D (S₂'.toThickened.basisB j'))
    {ε_ext α_ext ρ_ext Λ_c δ_B δ_B' ρ_tor lam_tor : ℝ}
    (hε0 : 0 < ε_ext) (hαext0 : 0 < α_ext) (hρext0 : 0 < ρ_ext) (hρext32 : ρ_ext ≤ 1 / 32)
    (hΛc0 : 0 < Λ_c) (hδB0 : 0 < δ_B) (hδB'0 : 0 < δ_B') (hδB'4 : δ_B' ≤ δ_B / 4) (hδB8 : δ_B ≤ 1 / 8)
    (hεΛ : ε_ext / Λ_c ≤ δ_B' / 2) (hlam0 : 0 < lam_tor) (hlam1 : lam_tor ≤ 1)
    {b_ext : FramedDiskBoundary M OG.obstacleWExt}
    (T_ext : SmoothModelGrope4D b_ext 3) (D_ext : SmoothCap4D b_ext)
    (hText_car_clean : T_ext.carrier ⊆ (T6.Φ '' T6.W) \ (K_avoid ∪ S₂'.toThickened.thickening ∪ T6.Φ '' r₃_surf.image))
    (hText_U32 : T_ext.carrier \ Set.range b_ext.map ⊆
      (T6.Φ '' T6.W) \ (K_avoid ∪ S₂'.toThickened.thickening ∪ T6.Φ '' r₃_surf.image ∪ Set.range D_ext.disc.framing))
    (hDext_inj : Function.Injective D_ext.disc.framing)
    (hDext_clean : Set.range D_ext.disc.framing ⊆ (T6.Φ '' T6.W) \ (K_avoid ∪ S₂'.toThickened.thickening))
    (hDext_R3 : ∀ y ∈ Set.range D_ext.disc.framing, y ∈ T6.Φ '' r₃_surf.image → y ∈ S_B.toThickened.coreSurface)
    (hDext_formula : ∀ p : StandardHandle,
      D_ext.disc.framing p = S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext (extAffMerid (handleToEuc4 p))))
    (hDext_hits : ∀ s : ℝ, (hs : |s| ≤ 1 / 8) →
      let u_hit : Euc2 := extMeridHitPt ε_ext Λ_c ρ_ext s
      let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (routeB_norm_zero_s_le_one hs)⟩
      1 - δ_B' < ‖u_hit‖ ∧ ‖u_hit‖ < 1 ∧
      D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) =
        S_B.baseMap (euc2ProdToEuc4 (u_hit, 0)) ∧
      (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
        D_ext.disc.framing (x, v_s) = y →
        x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_hit, 0))) ∧
      IsManifoldTransverseAt 4
        (fun x : Euc2 => S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
          (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
        (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_hit)
    (hSB_collar_r3 : ∀ u : Euc2, (hu_lo : 1 - δ_B / 4 ≤ ‖u‖) → ‖u‖ ≤ 1 →
      have hu_pos : 0 < ‖u‖ := by linarith only [hu_lo, hδB8]
      have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      let z_u : ℂ := (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
      z_u ∈ r₃_surf.sites.puncturedDisk ∧
      (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ r₃_surf.sites.remainingPlane (closedDisk 2)) ∧
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
        T6.Φ (r₃_surf.parametrization (r₃_surf.sites.planeInclusion z_u)))
    (huInv_open : ∀ U : Set Euc2, IsOpen U → (∀ u ∈ U, 1 - δ_B / 4 < ‖u‖ ∧ ‖u‖ < 1) →
      IsOpen ((fun u : Euc2 =>
        if hu : ‖u‖ = 0 then (0 : ℂ) else
        let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)),
            inv_mul_cancel₀ hu]
        (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
          (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
            ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val) '' U))
    (hCore_in : ∀ u : Euc2, 1 - δ_B' < ‖u‖ → ‖u‖ < 1 →
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W) \ K_avoid)
    (hOff_core : ∀ (u_p v_p : Euc2), 1 - δ_B' < ‖u_p‖ → ‖u_p‖ < 1 → ‖v_p‖ ≤ 1 → v_p ≠ 0 →
      S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) ∉ T6.Φ '' r₃_surf.image)
    (N : ℕ) :
    Nonempty (P1BStep3SurfaceDualSpheres P.orient OG.obstacleWExt r₃_surf T6.Φ (T6.Φ '' T6.W) K_avoid N) := by
  classical
  have hr3_cl : IsClosed (T6.Φ '' r₃_surf.image) :=
    (r₃_surf.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₃_W)).isClosed
  let U_32 : Set M := (T6.Φ '' T6.W) \ (K_avoid ∪ S₂'.toThickened.thickening ∪ T6.Φ '' r₃_surf.image ∪ Set.range D_ext.disc.framing)
  have hU32_o : IsOpen U_32 :=
    T6.openV.sdiff (((hKavoid_cl.union S₂'.toThickened.isCompact_thickening.isClosed).union hr3_cl).union
      (isCompact_range D_ext.disc.framing.continuous).isClosed)
  obtain ⟨T_ext2, _, _, _, hT2_open_sub, _, hT2_car_sub, _, _, _, _⟩ :=
    p1bStep3_symContract_height3_to_height2_pushOff P.orient T_ext U_32 hU32_o
      (hW_obs.mono_left sdiff_subset) hText_U32
      (m := 0) (K_D := Fin.elim0) (b_D := fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
      (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
  have hT2_car_clean : T_ext2.carrier ⊆ (T6.Φ '' T6.W) \ (K_avoid ∪ S₂'.toThickened.thickening ∪ T6.Φ '' r₃_surf.image) := by
    intro y hy
    rcases hT2_car_sub hy with hU | hb
    · exact ⟨hU.1, fun h => hU.2 (Or.inl h)⟩
    · exact hText_car_clean (Or.inl (SmoothModelGrope4D.bdry_subset_bodyCarrier T_ext hb))
  have hDext_open_disj_T2 : Disjoint (D_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) T_ext2.carrier := by
    rw [Set.disjoint_left]; rintro y ⟨p, hp, rfl⟩ hy
    rcases hT2_car_sub hy with hU | hb
    · exact hU.2 (Or.inr ⟨p, rfl⟩)
    · exact Set.disjoint_left.mp D_ext.open_disj_bdy ⟨p, hp, rfl⟩ hb
  have hT2_open_disj_Dext : Disjoint T_ext2.openCapsCarrier (Set.range D_ext.disc.framing) :=
    Set.disjoint_left.mpr fun _ ho hD => (hT2_open_sub ho).1.2 (Or.inr hD)
  obtain ⟨α_sp, ρ_sp, hα_sp, hρsp0, hρsp32, Δ0, M0_raw, hΔ_UZ, hM_UZ, hM_inj, hM_core,
      hΔ_open_M, hSp_pw, hΔ_sign, hΔ_fin, hΔ_nt, hΔ_bal⟩ :=
    p1bStep3A_lemma18_2_split_height0_avoid_ZT P.orient T_ext2 D_ext hDext_inj
      hDext_open_disj_T2 hT2_open_disj_Dext (T6.Φ '' T6.W) T6.openV hW_obs
      (K_avoid ∪ S₂'.toThickened.thickening) (hKavoid_cl.union S₂'.toThickened.isCompact_thickening.isClosed)
      (T6.Φ '' r₃_surf.image) hr3_cl
      (fun y hy => ⟨(hT2_car_clean hy).1, fun h => h.elim (fun h1 => (hT2_car_clean hy).2 (Or.inl h1))
        (fun h2 => (hT2_car_clean hy).2 (Or.inr h2))⟩)
      hDext_clean N
  have hMraw_core_eq : ∀ (q : Fin N) (u : ClosedD2),
      let s_q : ℝ := Real.sin (α_sp q)
      have hs_q : |s_q| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans (hα_sp q)).trans (by norm_num)
      (M0_raw q).disc.core u = D_ext.disc.framing (u, ⟨WithLp.toLp 2 ![0, s_q],
        mem_closedBall_zero_iff.mpr (routeB_norm_zero_s_le_one hs_q)⟩) := fun q u s_q hs_q => by
    rw [hM_core q u]
    rw [← (D_ext.subCap (hα_sp q) hρsp0 hρsp32).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩),
      ← D_ext.disc.extMap_eq]
    change D_ext.disc.extMap _ = D_ext.disc.extMap _
    congr 1; ext i; fin_cases i <;>
      simp [handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, s_q]
  have hMraw_S_only : ∀ (q : Fin N) (w : ClosedD2),
      (M0_raw q).disc.core w ∈ T6.Φ '' r₃_surf.image → (w : Euc2) = 0 := fun q w hw => by
    have hs_q : |Real.sin (α_sp q)| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans (hα_sp q)).trans (by norm_num)
    have hD_mem : (M0_raw q).disc.core w ∈ Set.range D_ext.disc.framing :=
      (hM_UZ q ((M0_raw q).disc.range_core_subset (mem_range_self w))).1
    have hSB_mem : (M0_raw q).disc.core w ∈ S_B.toThickened.coreSurface := hDext_R3 _ hD_mem hw
    have hHit := (hDext_hits (Real.sin (α_sp q)) hs_q).2.2.2.1 w ((M0_raw q).disc.core w) hSB_mem (hMraw_core_eq q w).symm
    exact congrArg Subtype.val hHit.1
  have hM0_ex : ∀ q : Fin N, ∃ M0 : SmoothCap4D (b_ext.subDisc (hα_sp q) hρsp0 hρsp32),
      Set.range M0.disc.framing ⊆ Set.range (M0_raw q).disc.framing ∧
      M0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (M0_raw q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, M0.disc.core u = (M0_raw q).disc.core u) ∧
      Function.Injective M0.disc.framing ∧
      Disjoint (M0.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) (T6.Φ '' r₃_surf.image) := fun q =>
    routeB_thinCollar_disj_closed (M0_raw q) (hM_inj q) hr3_cl
      (Set.disjoint_left.mpr fun _ ⟨u, hu23, rfl⟩ hr3 => by
        have h0 := hMraw_S_only q u hr3; rw [h0, norm_zero] at hu23; linarith)
      (Set.disjoint_left.mpr fun _ ⟨p, rfl⟩ hr3 =>
        (hΔ_UZ q ⟨p.1, (Δ0 q).disc.agrees_boundary p⟩).2 (Or.inr hr3))
  choose M0 hM0_rng hM0_open hM0_core hM0_inj hM0_col_disj using hM0_ex
  let K_pkg (q : Fin N) : Set M := Set.range (Δ0 q).disc.framing ∪ Set.range (M0 q).disc.framing
  have hKpkg_cpt : ∀ q, IsCompact (K_pkg q) := fun q =>
    (isCompact_range (Δ0 q).disc.framing.continuous).union (isCompact_range (M0 q).disc.framing.continuous)
  have hKpkg_pw : Pairwise (fun q₁ q₂ : Fin N => Disjoint (K_pkg q₁) (K_pkg q₂)) := fun q₁ q₂ hne =>
    (hSp_pw hne).mono (union_subset_union Subset.rfl (hM0_rng q₁)) (union_subset_union Subset.rfl (hM0_rng q₂))
  obtain ⟨O_q, hOq_o, hKpkg_Oq, hOq_pw⟩ :=
    p1bStep3_lf_compact_disjoint_open_nbhds K_pkg hKpkg_cpt hKpkg_pw (locallyFinite_of_finite _)
  let V_seam (q : Fin N) : Set M := O_q q ∩ ((T6.Φ '' T6.W) \ (K_avoid ∪ T6.Φ '' r₃_surf.image))
  have hVseam_o : ∀ q, IsOpen (V_seam q) := fun q => (hOq_o q).inter (T6.openV.sdiff (hKavoid_cl.union hr3_cl))
  let u_c : Euc2 := (1 - ε_ext / (2 * Λ_c)) • torusAntiE0
  let r_c : ℝ := ε_ext / (6 * Λ_c)
  have hrc0 : 0 < r_c := by dsimp [r_c]; positivity
  have hBall_bounds : ∀ u ∈ closedBall u_c (2 * r_c), 1 - δ_B' < ‖u‖ ∧ ‖u‖ < 1 := fun u hu => by
    have hεΛ_pos : 0 < ε_ext / Λ_c := div_pos hε0 hΛc0
    have huc_pos : 0 < 1 - ε_ext / (2 * Λ_c) := by linarith
    have huc_norm : ‖u_c‖ = 1 - ε_ext / (2 * Λ_c) := by
      dsimp only [u_c]; rw [norm_smul, Real.norm_of_nonneg huc_pos.le, norm_torusAntiE0, mul_one]
    have hdist : ‖u - u_c‖ ≤ 2 * r_c := by rwa [mem_closedBall, dist_eq_norm] at hu
    have h2rc : 2 * r_c = ε_ext / (3 * Λ_c) := by dsimp [r_c]; ring
    have hlo1 : ‖u_c‖ - ‖u - u_c‖ ≤ ‖u‖ := by
      have := norm_sub_norm_le u_c (u_c - u); rw [sub_sub_cancel, norm_sub_rev] at this; linarith
    have hhi1 : ‖u‖ ≤ ‖u_c‖ + ‖u - u_c‖ := by
      have := norm_add_le u_c (u - u_c); rwa [add_sub_cancel] at this
    have hfrac1 : ε_ext / (2 * Λ_c) + ε_ext / (3 * Λ_c) = (5 / 6 : ℝ) * (ε_ext / Λ_c) := by ring
    have hfrac2 : ε_ext / (2 * Λ_c) - ε_ext / (3 * Λ_c) = (1 / 6 : ℝ) * (ε_ext / Λ_c) := by ring
    constructor <;> linarith
  have hBall_lo : ∀ u ∈ closedBall u_c (2 * r_c), 1 / 2 < ‖u‖ := fun u hu => by
    have := (hBall_bounds u hu).1; linarith
  have hBall_hi : ∀ u ∈ closedBall u_c (2 * r_c), ‖u‖ < 1 := fun u hu => (hBall_bounds u hu).2
  obtain ⟨b_F, F_patch, τ_F, hτF0, hτF4, hF_inj, hF_bij, hF_rng_sub, hF_fr, hF_cm, hF_core⟩ :=
    p1bStep3_sub1E_build_flatPatch_on_collar S_B hrc0 hBall_lo hBall_hi
      (T6.Φ '' T6.W) T6.openV hW_obs K_avoid hKavoid_cl
      (fun u hu => hCore_in u (hBall_bounds u hu).1 (hBall_bounds u hu).2)
  let zOf : Euc2 → ℂ := fun u =>
    if hu : ‖u‖ = 0 then 0 else
    let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)), inv_mul_cancel₀ hu]
    (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
  let z_patch : ClosedD2 → ℂ := fun x => zOf (u_c + r_c • x.1)
  have hu_in_ball : ∀ x : ClosedD2, u_c + r_c • x.1 ∈ closedBall u_c (2 * r_c) := fun x => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrc0.le]
    nlinarith only [mem_closedBall_zero_iff.mp x.2, hrc0]
  have hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ r₃_surf.sites.remainingPlane (closedDisk 2) ∧
      F_patch.core x = T6.Φ (r₃_surf.parametrization (r₃_surf.sites.planeInclusion (z_patch x))) := fun x => by
    obtain ⟨hu_lo, hu_hi⟩ := hBall_bounds (u_c + r_c • x.1) (hu_in_ball x)
    have hu_ne : ‖u_c + r_c • x.1‖ ≠ 0 := by linarith
    have hcol := hSB_collar_r3 (u_c + r_c • x.1) (by linarith) hu_hi.le
    have hzp_eq : z_patch x = (1 - ρ_tor * (1 + Λ_c * (1 - ‖u_c + r_c • x.1‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ hu_ne])⟩)).val := by
      dsimp only [z_patch, zOf]; rw [dite_eq_right hu_ne]
    rw [hzp_eq, hF_core x]
    exact ⟨hcol.2.1 hu_hi, hcol.2.2⟩
  have hz_cont : Continuous z_patch := by
    have hsub_ne : ∀ x : ClosedD2, ‖u_c + r_c • x.1‖ ≠ 0 := fun x => by linarith [hBall_lo _ (hu_in_ball x)]
    have haff : Continuous (fun x : ClosedD2 => u_c + r_c • x.1) :=
      continuous_const.add (continuous_const.smul continuous_subtype_val)
    have hdir_c : Continuous (fun x : ClosedD2 =>
        (⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hBall_lo _ (hu_in_ball x)]),
            inv_mul_cancel₀ (hsub_ne x)])⟩ : BoundaryS1)) :=
      ((haff.norm.inv₀ hsub_ne).smul haff).subtype_mk _
    have hEq : z_patch = fun x : ClosedD2 =>
        (1 - ρ_tor * (1 + Λ_c * (1 - ‖u_c + r_c • x.1‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hBall_lo _ (hu_in_ball x)]),
              inv_mul_cancel₀ (hsub_ne x)])⟩)).val := by
      funext x; dsimp only [z_patch, zOf]; rw [dite_eq_right (hsub_ne x)]
    rw [hEq]
    exact (continuous_const.sub (continuous_const.mul (continuous_const.add
      (continuous_const.mul (continuous_const.sub haff.norm))))).smul
      (continuous_subtype_val.comp ((p1bStep3A_pinchBridgeCircle_continuous hlam0 hlam1).comp
        (unitCircleEquivBoundaryS1_A9.symm.continuous.comp hdir_c)))
  have hz_inj : Function.Injective z_patch := fun x₁ x₂ hEq => by
    have h1 : F_patch.core x₁ = F_patch.core x₂ := by rw [(hz_props x₁).2, (hz_props x₂).2, hEq]
    have h2 : (x₁, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) = (x₂, ⟨0, mem_closedBall_self zero_le_one⟩) :=
      hF_inj h1
    exact (Prod.mk.inj h2).1
  have hz_open_img : IsOpen (z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) := by
    have hEq : z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} = zOf '' ball u_c r_c := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨u_c + r_c • x.1, by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrc0.le]
          nlinarith only [mem_ball_zero_iff.mp hx, hrc0], rfl⟩
      · rintro ⟨u, hu, rfl⟩
        let x : Euc2 := r_c⁻¹ • (u - u_c)
        have hx1 : ‖x‖ < 1 := by
          dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrc0.le)]
          rw [inv_mul_lt_iff₀ hrc0, mul_one]; exact mem_ball.mp hu
        refine ⟨⟨x, mem_closedBall_zero_iff.mpr hx1.le⟩, mem_ball_zero_iff.mpr hx1, ?_⟩
        dsimp only [z_patch, x]; rw [smul_smul, mul_inv_cancel₀ hrc0.ne', one_smul, add_sub_cancel]
    rw [hEq]
    exact huInv_open (ball u_c r_c) isOpen_ball fun u hu => by
      have hm : u ∈ closedBall u_c (2 * r_c) := by
        rw [mem_closedBall]; exact (mem_ball.mp hu).le.trans (by linarith)
      exact ⟨by linarith [(hBall_bounds u hm).1], (hBall_bounds u hm).2⟩
  have hF_off_core_disj_S : Disjoint (Set.range F_patch.framing \ Set.range F_patch.core) (T6.Φ '' r₃_surf.image) := by
    rw [Set.disjoint_left]; rintro y ⟨⟨p, rfl⟩, hncore⟩ hr3
    have hp2_ne : p.2.1 ≠ 0 := fun h0 => hncore ⟨p.1, by
      change F_patch.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) = F_patch.framing p
      congr 1; exact Prod.ext rfl (Subtype.ext h0.symm)⟩
    rw [hF_fr p] at hr3
    have hup_bd := hBall_bounds (u_c + r_c • p.1.1) (hu_in_ball p.1)
    have hvp_le : ‖τ_F • p.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hτF0.le]
      nlinarith only [mem_closedBall_zero_iff.mp p.2.2, hτF0, hτF4]
    exact hOff_core (u_c + r_c • p.1.1) (τ_F • p.2.1) hup_bd.1 hup_bd.2 hvp_le (smul_ne_zero hτF0.ne' hp2_ne) hr3
  let x_end : Fin N → Euc2 := fun q => r_c⁻¹ • (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)) - u_c)
  have hxend_open : ∀ q : Fin N, x_end q ∈ OpenD2 := fun q => by
    have hs_q : |Real.sin (α_sp q)| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans (hα_sp q)).trans (by norm_num)
    have hdiff : extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)) - u_c =
        ((ε_ext / (2 * Λ_c)) * ((1 / 2 : ℝ) * ρ_ext * Real.sin (α_sp q))) • torusAntiE0 := by
      dsimp only [extMeridHitPt, extMeridHitRadius, u_c]; rw [← sub_smul]; congr 1; ring
    rw [mem_ball_zero_iff]; dsimp only [x_end]; rw [hdiff, smul_smul, norm_smul, norm_torusAntiE0, mul_one, Real.norm_eq_abs]
    have hcalc : r_c⁻¹ * ((ε_ext / (2 * Λ_c)) * ((1 / 2 : ℝ) * ρ_ext * Real.sin (α_sp q))) =
        (3 / 2 : ℝ) * ρ_ext * Real.sin (α_sp q) := by
      dsimp only [r_c]; field_simp [hε0.ne', hΛc0.ne']; ring
    rw [hcalc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos hρext0]
    nlinarith only [hρext32, hs_q, hρext0, abs_nonneg (Real.sin (α_sp q))]
  have hxend_eq_uh : ∀ q : Fin N, u_c + r_c • x_end q = extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)) := fun q => by
    dsimp only [x_end]; rw [smul_smul, mul_inv_cancel₀ hrc0.ne', one_smul, add_sub_cancel]
  have hxend_inj : Function.Injective x_end := fun q₁ q₂ hEq => by
    by_contra hne
    have h1 : extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q₁)) =
        extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q₂)) := by rw [← hxend_eq_uh q₁, ← hxend_eq_uh q₂, hEq]
    have h2 := congrArg (fun v : Euc2 => v 0) h1
    simp only [extMeridHitPt, extMeridHitRadius, PiLp.smul_apply, smul_eq_mul, torusAntiE0, Matrix.cons_val_zero, mul_neg, mul_one] at h2
    have hsin_eq : Real.sin (α_sp q₁) = Real.sin (α_sp q₂) := by
      have hcoef : (ε_ext / (2 * Λ_c)) * ((1 / 2 : ℝ) * ρ_ext) ≠ 0 := by positivity
      have hsub : ((ε_ext / (2 * Λ_c)) * ((1 / 2 : ℝ) * ρ_ext)) * (Real.sin (α_sp q₁) - Real.sin (α_sp q₂)) = 0 := by linarith
      linarith [(mul_eq_zero.mp hsub).resolve_left hcoef]
    have hα_eq : α_sp q₁ = α_sp q₂ := Real.strictMonoOn_sin.injOn
      ⟨by linarith [(abs_le.mp (hα_sp q₁)).1, Real.two_le_pi], by linarith [(abs_le.mp (hα_sp q₁)).2, Real.two_le_pi]⟩
      ⟨by linarith [(abs_le.mp (hα_sp q₂)).1, Real.two_le_pi], by linarith [(abs_le.mp (hα_sp q₂)).2, Real.two_le_pi]⟩ hsin_eq
    have hdisj := hSp_pw hne
    have hpt : (M0_raw q₁).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
        (M0_raw q₂).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ := by
      rw [hMraw_core_eq q₁, hMraw_core_eq q₂]; simp only [hα_eq]
    exact Set.disjoint_left.mp hdisj (Or.inr ((M0_raw q₁).disc.range_core_subset ⟨_, rfl⟩))
      (Or.inr ((M0_raw q₂).disc.range_core_subset ⟨_, hpt.symm⟩))
  refine ⟨{
    b_F := b_F
    F_patch := F_patch
    z_patch := z_patch
    b_m := fun q => b_ext.subDisc (hα_sp q) hρsp0 hρsp32
    Δ0 := Δ0
    M0 := M0
    V_seam := V_seam
    x_end := x_end
    F_inj := hF_inj
    F_bij := hF_bij
    F_range_sub := hF_rng_sub
    F_off_core_disj_S := hF_off_core_disj_S
    z_cont := hz_cont
    z_inj := hz_inj
    z_open_img := hz_open_img
    z_props := hz_props
    F_transv_of_plane := routeB_F_transv_of_plane P.orient F_patch hF_bij r₃_surf
      T6.openW T6.smooth T6.injective T6.regular hr₃_W z_patch hz_cont hz_props
    sp_sub := fun q => union_subset (union_subset
      (fun y hy => ⟨(hΔ_UZ q hy).1, fun hK => (hΔ_UZ q hy).2 (Or.inl (Or.inl hK))⟩)
      (fun y hy => ⟨(hM_UZ q (hM0_rng q hy)).2.1, fun hK => (hM_UZ q (hM0_rng q hy)).2.2 (Or.inl hK)⟩))
      (fun y hy => ⟨hy.2.1, fun hK => hy.2.2 (Or.inl hK)⟩)
    V_seam_props := fun q => ⟨hVseam_o q, fun y hy => by
      have hΔ : y ∈ Set.range (Δ0 q).disc.framing := by rcases hy with ⟨p, rfl⟩; exact ⟨p.1, (Δ0 q).disc.agrees_boundary p⟩
      exact ⟨hKpkg_Oq q (Or.inl hΔ), (hΔ_UZ q hΔ).1, fun h => h.elim (fun hK => (hΔ_UZ q hΔ).2 (Or.inl (Or.inl hK)))
        (fun hr3 => (hΔ_UZ q hΔ).2 (Or.inr hr3))⟩,
      hW_obs.mono_left (inter_subset_right.trans sdiff_subset)⟩
    sp_pw := fun q₁ q₂ hne => (hOq_pw hne).mono
      (union_subset (hKpkg_Oq q₁) inter_subset_left) (union_subset (hKpkg_Oq q₂) inter_subset_left)
    M0_inj := hM0_inj
    Δ_open_disj_M := fun q => (hΔ_open_M q).mono_right (hM0_open q)
    Δ_sign := hΔ_sign
    Δ_fin := hΔ_fin
    Δ_nt := hΔ_nt
    Δ_bal := hΔ_bal
    Δ_V_disj_S := fun q => Disjoint.union_left
      (Set.disjoint_left.mpr fun _ hy hr3 => (hΔ_UZ q hy).2 (Or.inr hr3))
      (Set.disjoint_left.mpr fun _ hy hr3 => hy.2.2 (Or.inr hr3))
    M_col_disj_S := hM0_col_disj
    M_core_S_only := fun q w hw => hMraw_S_only q w (hM0_core q w ▸ hw)
    x_end_inj := hxend_inj
    x_end_open := hxend_open
    M_hit_eq := fun q => by
      have hs_q : |Real.sin (α_sp q)| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans (hα_sp q)).trans (by norm_num)
      rw [discCoreMap4D_eq_core (M0 q).disc ⟨0, mem_closedBall_self zero_le_one⟩, hM0_core q,
        hMraw_core_eq q, (hDext_hits (Real.sin (α_sp q)) hs_q).2.2.1,
        hF_cm (x_end q) ((mem_ball_zero_iff.mp (hxend_open q)).trans (by norm_num)), hxend_eq_uh q]
    M_hit_transv := fun q => by
      have hs_q : |Real.sin (α_sp q)| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans (hα_sp q)).trans (by norm_num)
      have hEq_hit : discCoreMap4D F_patch (x_end q) = discCoreMap4D (M0 q).disc 0 := by
        rw [discCoreMap4D_eq_core (M0 q).disc ⟨0, mem_closedBall_self zero_le_one⟩, hM0_core q,
          hMraw_core_eq q, (hDext_hits (Real.sin (α_sp q)) hs_q).2.2.1,
          hF_cm (x_end q) ((mem_ball_zero_iff.mp (hxend_open q)).trans (by norm_num)), hxend_eq_uh q]
      refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_hit).mpr ?_
      intro _
      have htr := (hDext_hits (Real.sin (α_sp q)) hs_q).2.2.2.2
      have hHit_eq_M : S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
          (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, Real.sin (α_sp q)])))) =
          S_B.baseMap (euc2ProdToEuc4 (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)), 0)) := by
        rw [← hDext_formula (⟨0, mem_closedBall_self zero_le_one⟩,
          ⟨WithLp.toLp 2 ![0, Real.sin (α_sp q)], mem_closedBall_zero_iff.mpr (routeB_norm_zero_s_le_one hs_q)⟩)]
        exact (hDext_hits (Real.sin (α_sp q)) hs_q).2.2.1
      have hspan := htr hHit_eq_M
      have hEvM : discCoreMap4D (M0 q).disc =ᶠ[𝓝 (0 : Euc2)]
          fun x : Euc2 => S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
            (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, Real.sin (α_sp q)])))) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with x hx
        let xC : ClosedD2 := ⟨x, ball_subset_closedBall hx⟩
        rw [discCoreMap4D_eq_core (M0 q).disc xC, hM0_core q xC, hMraw_core_eq q xC, hDext_formula]; rfl
      let g_aff : Euc2 → Euc2 := fun u => u_c + r_c • u
      have hEvF : discCoreMap4D F_patch =ᶠ[𝓝 (x_end q)] (fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) ∘ g_aff := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
          ((mem_ball_zero_iff.mp (hxend_open q)).trans (by norm_num : (1 : ℝ) < 6 / 5))] with u hu
        exact hF_cm u hu
      have hpt_eq : discCoreMap4D F_patch (x_end q) =
          S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
            (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, Real.sin (α_sp q)])))) := by
        rw [hEq_hit, hEvM.self_of_nhds]
      have hF_fd : LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ discCoreMap4D F_patch) (x_end q)).toLinearMap =
          LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘
            fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)))).toLinearMap := by
        have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
            (chartAt Euc4 (discCoreMap4D F_patch (x_end q)))
            (S_B.baseMap (euc2ProdToEuc4 (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)), 0))) := by
          rw [← hHit_eq_M, ← hpt_eq]
          exact contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
        have hSB_dom : euc2ProdToEuc4 (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)), 0) ∈ S_B.baseOpenDom := by
          have hb := hBall_bounds (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)))
            (hxend_eq_uh q ▸ hu_in_ball ⟨x_end q, ball_subset_closedBall (hxend_open q)⟩)
          let p_h : StandardHandle := (⟨extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)), mem_closedBall_zero_iff.mpr hb.2.le⟩,
            ⟨0, mem_closedBall_self zero_le_one⟩)
          exact S_B.base_subset_dom ⟨p_h, fun l => by
            by_contra hlt; push Not at hlt
            have := punctureBall_norm_lt_quarter S_B.genus_pos l hlt.le
            linarith, rfl⟩
        have hSB_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0)))
            (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q))) := by
          change ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (S_B.baseMap ∘ fun u => euc2ProdToEuc4 (u, 0)) _
          exact (S_B.contMDiffOn_baseMap.contMDiffAt (S_B.isOpen_baseOpenDom.mem_nhds hSB_dom)).comp _
            (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
        have hdiff_SB : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘
            fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q))) :=
          (contMDiffAt_iff_contDiffAt.mp (hch.comp _ hSB_at)).differentiableAt (by simp)
        have hg_der : HasFDerivAt g_aff (r_c • ContinuousLinearMap.id ℝ Euc2) (x_end q) := by
          simpa using (hasFDerivAt_const u_c (x_end q)).add ((hasFDerivAt_id (x_end q)).const_smul r_c)
        have hcomp_eq : (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ discCoreMap4D F_patch) =ᶠ[𝓝 (x_end q)]
            (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) ∘ g_aff :=
          hEvF.fun_comp _
        rw [hcomp_eq.fderiv_eq, fderiv_comp (x_end q) (by dsimp only [g_aff]; rw [hxend_eq_uh q]; exact hdiff_SB) hg_der.differentiableAt,
          hg_der.fderiv]
        dsimp only [g_aff]; rw [hxend_eq_uh q]
        ext v; constructor
        · rintro ⟨w, rfl⟩; exact ⟨r_c • w, rfl⟩
        · rintro ⟨w, rfl⟩; exact ⟨r_c⁻¹ • w, by simp [smul_smul, mul_inv_cancel₀ hrc0.ne']⟩
      have hM_fd : fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ discCoreMap4D (M0 q).disc) 0 =
          fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ fun x => S₂'.torusMap j'
            (extLinkingAnnulus4D ε_ext α_ext ρ_ext (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, Real.sin (α_sp q)]))))) 0 :=
        (hEvM.fun_comp _).fderiv_eq
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ discCoreMap4D F_patch) (x_end q)).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ discCoreMap4D (M0 q).disc) 0).toLinearMap = ⊤
      rw [hF_fd, hM_fd, hpt_eq, sup_comm]
      exact hspan
    M_hit_uniq := fun q w u hEq => by
      have hs_q : |Real.sin (α_sp q)| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans (hα_sp q)).trans (by norm_num)
      have hFu_core : F_patch.core u ∈ S_B.toThickened.coreSurface := by
        rw [hF_core u, S_B.coreSurface_eq]; left
        have hb := hBall_bounds (u_c + r_c • u.1) (hu_in_ball u)
        let p_u : StandardHandle := (⟨u_c + r_c • u.1, mem_closedBall_zero_iff.mpr hb.2.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact ⟨handleToEuc4 p_u, ⟨p_u, ⟨fun l => by
          by_contra hlt; push Not at hlt
          have := punctureBall_norm_lt_quarter S_B.genus_pos l hlt.le
          linarith, rfl⟩, rfl⟩, rfl⟩
      rw [hM0_core q w, hMraw_core_eq q w] at hEq
      have hHit := (hDext_hits (Real.sin (α_sp q)) hs_q).2.2.2.1 w (F_patch.core u) hFu_core hEq
      refine ⟨congrArg Subtype.val hHit.1, ?_⟩
      have hFu_eq : F_patch.core u = F_patch.core ⟨x_end q, ball_subset_closedBall (hxend_open q)⟩ := by
        rw [hHit.2, hF_core ⟨x_end q, ball_subset_closedBall (hxend_open q)⟩, hxend_eq_uh q]
      have hpair := hF_inj hFu_eq
      exact congrArg Subtype.val (Prod.mk.inj hpair).1
  }⟩

omit [SecondCountableTopology M] in
private lemma routeB_swapAB_for_factor {K_obs : Set M} {b₂ : FramedDiskBoundary M K_obs}
    (S₂ : SmoothModelSurfaceStage4D b₂) (j : Fin S₂.toThickened.genus) (f : TorusFactor) :
    ∃ (b₂' : FramedDiskBoundary M K_obs) (S₂' : SmoothModelSurfaceStage4D b₂') (j' : Fin S₂'.toThickened.genus),
      S₂'.toThickened.thickening = S₂.toThickened.thickening ∧
      S₂'.torusMap j' '' modelPuncturedTorus4D = S₂.torusMap j '' modelPuncturedTorus4D ∧
      (∀ p, (S₂'.toThickened.basisA j').map p =
        match f with | .first => (S₂.toThickened.basisB j).map p | .second => (S₂.toThickened.basisA j).map p) ∧
      (∀ p, (S₂'.toThickened.basisB j').map p =
        match f with | .first => (S₂.toThickened.basisA j).map p | .second => (S₂.toThickened.basisB j).map p) ∧
      (∀ (side : Bool) {z : Euc4}, 0 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 2 →
        S₂'.torusMap j' (extBasisModel4D side z) =
          S₂.torusMap j (extBasisModel4D (match f with | .first => !side | .second => side) z)) ∧
      (∀ (θ φ wv : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → ‖wv‖ ≤ 1 →
        S₂'.torusMap j' (torusThickMap θ φ wv) =
          match f with
          | .first => S₂.torusMap j (torusThickMap φ θ (-wv))
          | .second => S₂.torusMap j (torusThickMap θ φ wv)) := by
  cases f
  · refine ⟨b₂.p1bStep3A_negV, S₂.p1bStep3A_swapAB, j, rfl, ?_, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
    · change (S₂.torusMap j ∘ p1bStep3A_torusSwapInv) '' modelPuncturedTorus4D = _
      rw [Set.image_comp, p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D]
    · intro side z hlo hhi
      exact S₂.p1bStep3A_swapAB_torusMap_extBasis j side hlo hhi
    · intro θ φ wv hθ hφ hwv
      change S₂.torusMap j (p1bStep3A_torusSwapInv (torusThickMap θ φ wv)) = _
      rw [p1bStep3A_torusSwapInv_torusThickMap hθ hφ (by linarith only [hwv])]
  · exact ⟨b₂, S₂, j, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

set_option maxHeartbeats 4800000 in
/-- **Unobstructed `body5`-Clear Stage-3 Balanced Dual-Sphere Factory
(`p1bStep3A_routeB_body5Clear_stage3_dualSpheres`)**:
For any `T6`, `dec`, `(i₁, i₂)` (with dual `i₂d := p1bStep3_dualStage2Outlet dec i₁ i₂`), any closed
`K_ext` avoiding `r₂`'s handle torus `torusInclusion i₂.1.1 '' puncturedTorus` and
`T6.Φ '' (dec.h₂ i₁ i₂d).support`, and any `N : ℕ`, produces a complete
`P1BStep3SurfaceDualSpheres` packet on `(dec.r₃ i₁ i₂).surface` inside `T6.Φ '' T6.W` avoiding
`K_ext ∪ T6.Φ '' fplusTowerBody (dec.h₂ i₁ i₂d) ∪ T6.Φ '' (dec.r₂ i₁).surface.image`! -/
theorem p1bStep3A_routeB_body5Clear_stage3_dualSpheres
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {K_ext : Set M} (hKext_cl : IsClosed K_ext)
    (hKext_tor : Disjoint K_ext
      (T6.Φ '' ((dec.r₂ i₁).surface.chart ''
        (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))))
    (hKext_h2d : Disjoint K_ext (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support))
    (N : ℕ) :
    Nonempty (P1BStep3SurfaceDualSpheres P.orient OG.obstacleWExt
      (dec.r₃ i₁ i₂).surface T6.Φ (T6.Φ '' T6.W)
      (K_ext ∪ T6.Φ '' fplusTowerBody (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)) ∪
        T6.Φ '' (dec.r₂ i₁).surface.image) N) := by
  classical
  let i₂d : (dec.r₂ i₁).Outlet := p1bStep3_dualStage2Outlet dec i₂
  have hi₂_ne : i₂d ≠ i₂ := fun h =>
    p1bStep3_swapFactor_ne i₂.1.2 (congrArg (fun o : (dec.r₂ i₁).Outlet => o.1.2) h)
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  let r₃d := dec.r₃ i₁ i₂d
  have hr₂_W : r₂.surface.image ⊆ T6.W := (r₂.body.trans (Tower.stage (dec.h₂ i₁))).trans hs₂
  have hr₃_W : r₃.surface.image ⊆ T6.W :=
    r₃.body.trans ((dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂)).trans ((Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂))
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  -- Step 1: Side-separated child boxes for `r₂`, open `W_clean := T6.W ∩ T6.Φ ⁻¹' K_extᶜ`, and tubes on `r₂`.
  obtain ⟨U_c0, ρ_side, hρside_pos, hUc0_o, hUc0_W, hUc0_int, hUc0_disj, hUc0_pw, hUc0_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes ha₂ T6.openW hs₂ T6.openW (Tower.nostrict _ |>.trans hs₂)
  let W_clean : Set complexTwoSpace := T6.W ∩ T6.Φ ⁻¹' K_extᶜ
  have hWcl_o : IsOpen W_clean := T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hKext_cl.isOpen_compl
  have hWcl_W : W_clean ⊆ T6.W := inter_subset_left
  have hh2d_Wcl : (dec.h₂ i₁ i₂d).support ⊆ W_clean := fun x hx =>
    ⟨hh2d_W hx, fun hK => Set.disjoint_left.mp hKext_h2d hK ⟨x, hx, rfl⟩⟩
  let U_d_cl : Set complexTwoSpace := U_c0 i₂d ∩ W_clean
  have hUdcl_o : IsOpen U_d_cl := (hUc0_o i₂d).inter hWcl_o
  have hUdcl_int : (dec.h₂ i₁ i₂d).interiorSupport ⊆ U_d_cl := fun x hx =>
    ⟨hUc0_int i₂d hx, hh2d_Wcl ((dec.h₂ i₁ i₂d).nostrict hx)⟩
  -- SameBoundaryGerm thickenings for `i₂d` and `i₂`!
  have hgerm_d : SameBoundaryGerm (dec.h₂ i₁ i₂d).attachingBoundary.chart (r₂.outletCircle i₂d).chart := ha₂.entry i₂d
  have hgerm_s : SameBoundaryGerm r₃.surface.attachingBoundary.chart (r₂.outletCircle i₂).chart := by
    have h := ha₂.entry i₂; rwa [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at h
  obtain ⟨V_gd, hVgd_nhds, hVgd_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm_d
  obtain ⟨V_gd', hVgd'_o, hVgd'_sub, hVgd'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVgd_nhds
  obtain ⟨ε_gd, hεgd_pos, hεgd_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVgd'_o hVgd'_sub
  obtain ⟨V_gs, hVgs_nhds, hVgs_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm_s
  obtain ⟨V_gs', hVgs'_o, hVgs'_sub, hVgs'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVgs_nhds
  obtain ⟨ε_gs, hεgs_pos, hεgs_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVgs'_o hVgs'_sub
  -- Site clearances for `r₂`, `r₃`, `r₃d`.
  obtain ⟨η₂0, hη₂0_pos, hη₂0_half, hη₂0_sites⟩ := p1bStep3_sites_exists_eta r₂.surface.sites
  let η₂ : ℝ := η₂0 / 2
  have hη₂_pos : 0 < η₂ := half_pos hη₂0_pos
  have hη₂_half : η₂ < 1 / 2 := by dsimp [η₂]; linarith
  have hη₂_sites : ∀ p ∈ r₂.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₂ :=
    fun p hp => by dsimp [η₂]; linarith [hη₂0_sites p hp]
  obtain ⟨η₃, hη₃_pos, hη₃_half, hη₃_sites⟩ := p1bStep3_sites_exists_eta r₃.surface.sites
  obtain ⟨η₃d, hη₃d_pos, hη₃d_half, hη₃d_sites⟩ := p1bStep3_sites_exists_eta r₃d.surface.sites
  obtain ⟨ρ_surf2, ρ_tube2, hρsurf2_pos, hρtube2_pos, hSurf2⟩ :=
    p1bStep3_oaiStage_to_smoothModelSurface (K := OG.obstacleWExt) r₂.surface
      (by obtain ⟨x⟩ := dec.ne₂ i₁; exact ⟨x.1, x.2⟩)
      T6.openW T6.smooth T6.regular T6.injective hr₂_W hW_obs hη₂_pos hη₂_half hη₂_sites
  obtain ⟨e_r2, U_surf2, _, _, ρ_tube0, _, _, he_eq2, _, hsurf2_sub, hρt0_pos, htube2_sub, _⟩ :=
    p1bStep3_oai_stage_openTube r₂.surface T6.openW hr₂_W
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  -- `K_ext`-clear tube around the handle torus `K_tor := torusInclusion i₂.1.1 '' puncturedTorus` of `r₂`!
  let K_tor : Set r₂.surface.sites.ambientSurface := r₂.surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus
  have hKtor_cpt : IsCompact K_tor :=
    isCompact_puncturedTorus.image_of_continuousOn
      ((r₂.surface.sites.diffeoOn_torusInclusion i₂.1.1.2).cont.mono puncturedTorus_subset_chart)
  have hKtor_sub : K_tor ⊆ r₂.surface.sites.surface := by
    rintro _ ⟨t, ht, rfl⟩; exact r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht
  have hKtor_Wcl : r₂.surface.chart '' (K_tor ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W_clean := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨hr₂_W ⟨s, hKtor_sub hs, rfl⟩, fun hK =>
      Set.disjoint_left.mp hKext_tor hK ⟨_, ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, rfl⟩⟩
  obtain ⟨ρ_nK, hρnK_pos, hρnK_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₂.surface T6.openW hr₂_W hKtor_cpt hKtor_sub hWcl_o hKtor_Wcl
  -- Boundary tube of `r₂` inside `T6.W`.
  obtain ⟨e_b2, hb2_src, _, hb2_eq⟩ :=
    r₂.surface.attachingBoundary.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  obtain ⟨ρ_b2w, hρb2w_pos, hρb2w_mem⟩ :=
    p1bStep3_polarCollar_mem_open_of_support_sub (e_b2.open_source.inter
      ((hb2_eq ▸ e_b2.continuousOn).isOpen_inter_preimage e_b2.open_source T6.openW))
      (fun y hy => by
        rcases hy with ⟨w, hw, rfl⟩
        exact ⟨hb2_src hw, hb2_src hw, hr₂_W (r₂.surface.attachingBoundary_subset_image ⟨w, hw, rfl⟩)⟩)
  obtain ⟨C_η2, hCη2_pos, hCη2_bd⟩ := p1bStep3_collarChi_deriv_bound hη₂_pos
  -- Choose uniform `η_c, δ_c, Λ_c` (opaque via `obtain` so kernel never unfolds `Finset.min'`)!
  obtain ⟨η_c, hηc0, hηc_4, hηc_η3, hηc_η3d, hηc_tube2, hηc_tube0, hηc_side, hηc_nK, hηc_egd, hηc_egs⟩ :
      ∃ η_c : ℝ, 0 < η_c ∧ η_c ≤ 1 / 4 ∧ η_c ≤ η₃ / 2 ∧ η_c ≤ η₃d / 2 ∧
        η_c ≤ ρ_tube2 / 2 ∧ η_c ≤ ρ_tube0 / 2 ∧ η_c ≤ 4 * ρ_side ∧ η_c ≤ 4 * ρ_nK ∧
        η_c ≤ 2 * ε_gd ∧ η_c ≤ 2 * ε_gs := by
    let S_etac : Finset ℝ := {1 / 4, η₃ / 2, η₃d / 2, ρ_tube2 / 2, ρ_tube0 / 2, 4 * ρ_side, 4 * ρ_nK, 2 * ε_gd, 2 * ε_gs}
    have hSetac_ne : S_etac.Nonempty := by simp [S_etac]
    refine ⟨S_etac.min' hSetac_ne, ?_, Finset.min'_le S_etac _ (by simp [S_etac]),
      Finset.min'_le S_etac _ (by simp [S_etac]), Finset.min'_le S_etac _ (by simp [S_etac]),
      Finset.min'_le S_etac _ (by simp [S_etac]), Finset.min'_le S_etac _ (by simp [S_etac]),
      Finset.min'_le S_etac _ (by simp [S_etac]), Finset.min'_le S_etac _ (by simp [S_etac]),
      Finset.min'_le S_etac _ (by simp [S_etac]), Finset.min'_le S_etac _ (by simp [S_etac])⟩
    rw [Finset.lt_min'_iff]; intro x hx
    simp only [S_etac, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity
  have hηc_sites3 : ∀ p ∈ r₃.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_c :=
    fun p hp => by linarith [hη₃_sites p hp]
  have hηc_sites3d : ∀ p ∈ r₃d.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_c :=
    fun p hp => by linarith [hη₃d_sites p hp]
  let δ_c : ℝ := η_c / 8
  have hδc0 : 0 < δ_c := by positivity
  have hδc_η : δ_c ≤ η_c / 8 := le_rfl
  have hδc8 : δ_c ≤ 1 / 8 := by dsimp [δ_c]; linarith
  let Λ_c : ℝ := 1 / 4
  have hΛc0 : 0 < Λ_c := by norm_num
  have hΛc2 : Λ_c ≤ 1 / 2 := by norm_num
  -- Obtain `extCollar` builders for `G_A` (`dec.h₂ i₁ i₂d` in `W_clean`) and `S_B` (`r₃.surface` in `T6.W`)!
  obtain ⟨ρ_d_max, K_bd, hρd_pos, hKbd_cpt, hKbd_sub, hGA_build⟩ :=
    routeB_lift_stage2_child_extCollar_body5 T6 dec i₁ i₂d hWcl_o hWcl_W hh2d_Wcl
      hUdcl_o inter_subset_right hUdcl_int hηc0 (by linarith) hηc_sites3d hδc0 hδc_η hΛc0 hΛc2
  obtain ⟨e_r3, U_surf3, ρ_s_max, ρ_tube3, he_eq3, hsurf3_sub, htube3_sub, hρs_pos, hρt3_pos, _, hSB_build⟩ :=
    p1bStep3A_oaiStage_to_smoothModelSurface_extCollar (K := OG.obstacleWExt) r₃.surface
      (by obtain ⟨x⟩ := dec.ne₃ i₁ i₂; exact ⟨x.1, x.2⟩)
      T6.openW T6.smooth T6.regular T6.injective hr₃_W hW_obs hηc0 (by linarith) hηc_sites3 hδc0 hδc_η hΛc0 hΛc2
  -- Compact inner parts of `K_bd`, `r₃.surface`, and `r₃d.surface` separated from `r₂.surface`!
  obtain ⟨hKs3_cpt, hKs3_sub, hKs3_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r₃.surface hηc0 (by linarith) hηc_sites3
  let K_bs0 : Set complexTwoSpace := r₃.surface.chart ''
    ((r₃.surface.sites.planeInclusion '' (r₃.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η_c / 8)) ∪
      ⋃ p ∈ r₃.surface.sites.sites, r₃.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKbs0_cpt : IsCompact K_bs0 :=
    (hKs3_cpt.prod isCompact_singleton).image_of_continuousOn (r₃.surface.diffeoOn.cont.mono fun _ h => ⟨hKs3_sub h.1, h.2⟩)
  have hKbs0_Uc : K_bs0 ⊆ U_c0 i₂ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
    exact hUc0_int i₂ ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body ⟨s, hKs3_sub hs, rfl⟩), fun hb =>
      Set.disjoint_left.mp hKs3_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩ (by simpa [dec.eq₃ i₁ i₂] using hb)⟩
  obtain ⟨ρ_Os3, hρOs3_pos, hSep_Os3⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₃.surface T6.openW hr₃_W hKs3_cpt hKs3_sub (hUc0_o i₂) hKbs0_Uc
  -- Shrink `K_bs_tube` to compact inside `U_c0 i₂` so it separates cleanly from `r₂.surface`!
  obtain ⟨O_bs, hObs_o, hKbs0_Obs, hObs_cl_cpt, hObs_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKbs0_cpt (hUc0_o i₂) hKbs0_Uc
  obtain ⟨ρ_Obs, hρObs_pos, hρObs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₃.surface T6.openW hr₃_W hKs3_cpt hKs3_sub hObs_o hKbs0_Obs
  obtain ⟨ρ_sbd, hρsbd_pos, hSep_d⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hKbd_cpt
      ((hUc0_disj i₂d).mono (hKbd_sub.trans inter_subset_left) r₂.body)
  obtain ⟨ρ_sbs, hρsbs_pos, hSep_s⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hObs_cl_cpt
      ((hUc0_disj i₂).mono hObs_cl_sub r₂.body)
  -- Compact far parts of `r₃.surface` and `r₃d.surface` outside attaching bands, separated from `r₂.surface`!
  let ε_far : ℝ := min (ε_gs / 2) (min (η₃ / 2) (min (ρ_tube2 / 2) (1 / 4)))
  have hεfar_pos : 0 < ε_far := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hεfar_gs : ε_far ≤ ε_gs / 2 := min_le_left _ _
  have hεfar_η3 : ε_far ≤ η₃ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεfar_t2 : ε_far ≤ ρ_tube2 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεfar_4 : ε_far ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr3_band_sub_chart : ∀ z : ℂ, 1 - ε_far < ‖z‖ → ‖z‖ ≤ 1 →
      z ∈ r₃.surface.sites.puncturedDisk ∧
      (‖z‖ < 1 → z ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2)) ∧
      r₃.surface.parametrization (r₃.surface.sites.planeInclusion z) =
        r₂.surface.chart (r₂.surface.sites.outletChart i₂.1.1.1 i₂.1.2 1 (z, 0)) := by
    intro z hz_lo hz_hi
    have hz_rem : ∀ (rad : ℝ), rad ≤ 2 → z ∈ r₃.surface.sites.remainingPlane (closedDisk rad) := by
      intro rad hrad
      rw [r₃.surface.sites.remainingPlane_iff]; intro p hp hmem
      have h1 : ‖z - p.center‖ ≤ rad * p.radius := by
        rw [ScaledDisk.mem_image_iff, closedDisk_mem] at hmem
        have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
          change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
        rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
          ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
        exact hmem
      have h2 := hη₃_sites p hp
      have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
      have h4 : rad * p.radius ≤ 2 * p.radius := mul_le_mul_of_nonneg_right hrad p.radius_pos.le
      linarith
    have hz_pd : z ∈ r₃.surface.sites.puncturedDisk :=
      ⟨mem_closedUnitDisk_iff.mpr hz_hi, by rw [HandleSites.puncturedPlane]; exact hz_rem 1 (by norm_num)⟩
    refine ⟨hz_pd, fun hlt => ⟨mem_ball_zero_iff.mpr hlt, hz_rem 2 le_rfl⟩, ?_⟩
    have hrad1 : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
    have hz_V : (z, (0 : ℂ)) ∈ V_gs := hVgs'_mem (hεgs_thick (Metric.mem_thickening_iff.mpr
      ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
          rw [sub_smul, one_smul, scale_radialDirection z]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
        linarith⟩))
    have hEq := hVgs_eq (z, 0) hz_V
    rw [TowerStage.outletCircle, r₂.surface.outgoingBoundary_eq i₂.1, r₂.freeFactorUntwisted i₂.1 i₂.2] at hEq
    exact hEq
  let O_band_far : Set r₃.surface.sites.ambientSurface :=
    r₃.surface.sites.planeInclusion '' {z : ℂ | 1 - ε_far < ‖z‖ ∧ ‖z‖ < 1 + ε_far}
  have hObf_open : IsOpen O_band_far := by
    have hsub_ch : {z : ℂ | 1 - ε_far < ‖z‖ ∧ ‖z‖ < 1 + ε_far} ⊆ r₃.surface.sites.planeChartSource := by
      intro z ⟨hz_lo, _⟩
      rw [HandleSites.planeChartSource, r₃.surface.sites.remainingPlane_iff]; intro p hp hmem
      rw [ScaledDisk.mem_image_iff, closedDisk_mem] at hmem
      have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
        change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
        ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
      have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
      linarith [hη₃_sites p hp, p.radius_pos]
    exact r₃.surface.sites.diffeoOn_planeInclusion.isOpen_image
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)) hsub_ch
  let R3_far_c : Set complexTwoSpace := r₃.surface.parametrization '' (r₃.surface.sites.surface \ O_band_far)
  have hR3far_cpt : IsCompact R3_far_c :=
    (r₃.surface.sites.isCompact_surface.diff hObf_open).image_of_continuousOn
      (r₃.surface.continuousOn_parametrization.mono sdiff_subset)
  have hR3far_disj_r2 : Disjoint R3_far_c r₂.surface.image := by
    rw [Set.disjoint_left]; rintro _ ⟨x, ⟨hx_s, hx_nO⟩, rfl⟩ hy2
    have hy_int : r₃.surface.parametrization x ∈ (dec.h₂ i₁ i₂).interiorSupport := by
      refine ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body ⟨x, hx_s, rfl⟩), fun hb => ?_⟩
      rw [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at hb
      rcases hb with ⟨w, hw, hEq⟩; rcases attachingCircle_iff.mp hw with ⟨hw1, hw2⟩
      have hpl : r₃.surface.parametrization (r₃.surface.sites.planeInclusion w.1) = r₃.surface.parametrization x := by
        have h0 : r₃.surface.chart (r₃.surface.sites.planeInclusion w.1, w.2) = r₃.surface.parametrization x := hEq
        rwa [hw2] at h0
      have hx_eq := r₃.surface.embeddingOn_parametrization.injOn
        (r₃.surface.sites.plane_mem_surface (hr3_band_sub_chart w.1 (by linarith) hw1.le).1) hx_s hpl
      exact hx_nO ⟨w.1, ⟨by linarith, by linarith⟩, hx_eq⟩
    exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) hy_int (r₂.body hy2)
  obtain ⟨ρ_r3far, hρr3far_pos, hSep_r3far⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hR3far_cpt hR3far_disj_r2
  -- Also compact split of `fplusTowerBody (dec.h₂ i₁ i₂d)` away from `r₂.surface`!
  obtain ⟨K_hd_in, hKhdin_cpt, hKhdin_int, hKhdin_split⟩ :=
    fplus_towerBody_split (ha₂.sub i₂d)
      (lt_min (lt_min (by positivity : 0 < ε_gd / 2) (by positivity : 0 < η₃d / 2))
        (by positivity : 0 < ρ_tube0 / 2))
  have hKhdin_disj_r2 : Disjoint K_hd_in r₂.surface.image :=
    (ha₂.interior_disjoint i₂d).mono hKhdin_int r₂.body
  obtain ⟨ρ_hdin, hρhdin_pos, hSep_hdin⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hKhdin_cpt hKhdin_disj_r2
  -- Step 2: Choose `ρ_base > 0` below ALL thresholds (opaque via `obtain` so kernel never unfolds `Finset.min'`)!
  obtain ⟨ρ_base, hρ0, hρ_surf2, hρ_pi, hρ_pt, hρ_tube2, hρ_tube0, hρ_tube3, hρ_side, hρ_nK,
      hρ_b2w, hρ_Cη2, hρ_rad2, hρ_d_lt, hρ_s_lt, hρ_Obs_lt, hρ_sbd_lt, hρ_sbs_lt, hρ_r3far_lt,
      hρ_hdin_lt, hρ_far_lt, hρ_egd_lt, hρ_egs_lt⟩ :
      ∃ ρ_base : ℝ, 0 < ρ_base ∧ ρ_base < ρ_surf2 ∧ ρ_base < 1 / (2 * Real.pi) ∧
        ρ_base < δ_pt ∧ ρ_base < ρ_tube2 / 2 ∧ ρ_base < ρ_tube0 / 2 ∧ ρ_base < ρ_tube3 ∧
        ρ_base < ρ_side ∧ ρ_base < ρ_nK / 2 ∧ ρ_base < ρ_b2w ∧ ρ_base * C_η2 ≤ 1 / 4 ∧
        ρ_base < (1 - η₂ / 2) / 2 ∧ ρ_base < 8 * ρ_d_max ∧ ρ_base < 8 * ρ_s_max ∧
        ρ_base < 4 * ρ_Obs ∧ ρ_base < ρ_sbd ∧ ρ_base < ρ_sbs ∧ ρ_base < ρ_r3far ∧
        ρ_base < ρ_hdin ∧ ρ_base < 2 * ε_far ∧ ρ_base < ε_gd / 2 ∧ ρ_base < ε_gs / 2 := by
    let R_list : Finset ℝ :=
      {ρ_surf2, 1 / (2 * Real.pi), δ_pt, ρ_tube2 / 2, ρ_tube0 / 2, ρ_tube3, ρ_side, ρ_nK / 2, ρ_b2w,
       1 / (4 * C_η2), (1 - η₂ / 2) / 2, 8 * ρ_d_max, 8 * ρ_s_max, 4 * ρ_Obs, 4 * ρ_Os3,
       ρ_sbd, ρ_sbs, ρ_r3far, ρ_hdin, 2 * ε_far, ε_gd / 2, ε_gs / 2}
    have hR_ne : R_list.Nonempty := by simp [R_list]
    let ρ_max : ℝ := R_list.min' hR_ne
    have hρmax_pos : 0 < ρ_max := by
      dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
      simp only [R_list, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | positivity | linarith
    have hlt : ∀ x ∈ R_list, ρ_max / 2 < x := fun x hx => by
      have : ρ_max ≤ x := Finset.min'_le R_list x hx; linarith
    refine ⟨ρ_max / 2, half_pos hρmax_pos, hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), ?_, hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list])⟩
    have h1 : ρ_max / 2 < 1 / (4 * C_η2) := hlt _ (by simp [R_list])
    have h2 : (ρ_max / 2) * C_η2 < (1 / (4 * C_η2)) * C_η2 := mul_lt_mul_of_pos_right h1 hCη2_pos
    have h3 : (1 / (4 * C_η2)) * C_η2 = 1 / 4 := by field_simp [hCη2_pos.ne']
    linarith
  let ρ_tor : ℝ := ρ_base / 8
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hρtor_pos : 0 < ρ_tor := by positivity
  have hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi) := by
    dsimp only [ρ_tor]; have h1 : (1 / (2 * Real.pi)) / 8 = 1 / (16 * Real.pi) := by ring; linarith
  have hlam0 : 0 < lam_tor := by positivity
  have hlam1 : lam_tor ≤ 1 := by
    dsimp only [lam_tor]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρtor_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  -- Step 3: Build root boundary `b₂` and Stage-2 surface `S₂` + swap to `S₂'`.
  obtain ⟨_, hpol2_cd, _, hpol2_inj⟩ :=
    p1bStep3_polarCollarMap_contDiff_bij_inj hη₂_pos (by linarith) hρ0 (by norm_num)
      hCη2_pos hCη2_bd hρ_Cη2 hρ_rad2
  let b2_fun : attachingRegion → M := fun p =>
    T6.Φ (r₂.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1)))
  have hb2_mem : ∀ p : attachingRegion,
      p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1) ∈ e_b2.source ∧
      r₂.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1)) ∈ T6.W := fun p => by
    have hm := hρb2w_mem hη₂_pos hη₂_half hρ0 hρ_b2w (by norm_num) (TW := id) (fun _ => rfl) (fun _ => rfl) p
    exact ⟨hm.1, hm.2.2⟩
  have hb2_cont : Continuous b2_fun := by
    have hp_cont : Continuous (fun p : attachingRegion => p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1)) :=
      hpol2_cd.continuousOn.comp_continuous (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) fun p => by
        show |(euc4ToEuc2Prod (handleToEuc4 p.1)).2 1| < 3 / 2
        have hle := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
        simpa [handleToEuc4] using lt_of_le_of_lt hle (by norm_num)
    have hc_cont : Continuous (fun p : attachingRegion =>
        r₂.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1))) :=
      (hb2_eq ▸ e_b2.continuousOn).comp_continuous hp_cont fun p => (hb2_mem p).1
    exact T6.smooth.continuousOn.comp_continuous hc_cont fun p => (hb2_mem p).2
  have hb2_inj : Function.Injective b2_fun := fun p₁ p₂ hEq => by
    have h1 := T6.injective (hb2_mem p₁).2 (hb2_mem p₂).2 hEq
    have h2 := e_b2.injOn (hb2_mem p₁).1 (hb2_mem p₂).1 (by rw [congrFun hb2_eq, congrFun hb2_eq]; exact h1)
    have hbd_v (p : attachingRegion) : |(euc4ToEuc2Prod (handleToEuc4 p.1)).2 1| ≤ 3 / 2 := by
      have hle := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      simpa [handleToEuc4] using hle.trans (by norm_num)
    exact Subtype.ext (isEmbedding_handleToEuc4.injective (hpol2_inj (hbd_v p₁) (hbd_v p₂) h2))
  obtain ⟨b₂, hb2_eq_fun⟩ : ∃ b₂ : FramedDiskBoundary M OG.obstacleWExt, ∀ p, b₂.map p = b2_fun p :=
    ⟨{ map := ⟨b2_fun, hb2_cont⟩
       isEmbedding := by
         let _ : CompactSpace attachingRegion :=
           isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (r := 1)).preimage
             (continuous_subtype_val.comp continuous_fst)).isCompact
         exact (hb2_cont.isClosedEmbedding hb2_inj).isEmbedding
       disjoint_obstacle := Set.disjoint_left.mpr fun _ ⟨p, hp⟩ hObs =>
         Set.disjoint_left.mp hW_obs ⟨_, (hb2_mem p).2, hp⟩ hObs }, fun _ => rfl⟩
  obtain ⟨e₂, S₂, hG₂, hS2_W, hS2_tube, _, _, hS2_torNorm, hS2_basis, hS2_torEq, _, _⟩ :=
    hSurf2 ρ_base hρ0 hρ_surf2 (b := b₂) (TW := id) contDiff_id (fun _ => by rw [fderiv_id]; exact Function.bijective_id)
      Function.injective_id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (sgn := 1) (by norm_num) hb2_eq_fun
  let j₀ : Fin (Fintype.card r₂.surface.sites.sites) := e₂.symm i₂.1.1
  let j : Fin S₂.toThickened.genus := j₀.cast hG₂.symm
  have hej : e₂ j₀ = i₂.1.1 := e₂.apply_symm_apply i₂.1.1
  -- Swap `S₂` via opaque `routeB_swapAB_for_factor` so `S₂'` never unfolds `match i₂.1.2` in kernel `whnf`!
  obtain ⟨b₂', S₂', j', hS2'_thick, hS2'_tor_img, hS2'_basA, hS2'_basB, hS2'_ext, hS2'_torMap⟩ :=
    routeB_swapAB_for_factor S₂ j i₂.1.2
  have hS2'_tor_nK : Disjoint K_ext (S₂'.torusMap j' '' modelPuncturedTorus4D) := by
    rw [hS2'_tor_img, Set.disjoint_right]
    rintro _ ⟨z, hz, rfl⟩ hK
    rw [hS2_torEq j₀, hej] at hK
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, -⟩, rfl⟩
    set tw := p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap θ.1 φ.1 v.1)
    have htw1 : tw.1 ∈ puncturedTorus := p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq v
    have htw2 : ‖tw.2‖ ≤ ρ_tor := by
      dsimp only [tw, p1bStep3_oaiTorusPinchedMapSigned]
      rw [p1bStep3_oaiTorusPinchedMap_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)]
      simp only [p1bStep3_normalSign, one_mul, Complex.eta]
      rw [norm_smul, Real.norm_of_nonneg hρtor_pos.le, LinearIsometryEquiv.norm_map]
      nlinarith only [mem_closedBall_zero_iff.mp v.2, hρtor_pos]
    exact (hρnK_sub ⟨(r₂.surface.sites.torusInclusion i₂.1.1.1 tw.1, tw.2),
      ⟨⟨tw.1, htw1, rfl⟩, mem_closedBall_zero_iff.mpr (by dsimp [ρ_tor] at htw2; linarith)⟩, rfl⟩).2 hK
  -- Step 4: Build `G_A : SmoothModelGrope4D (S₂'.toThickened.basisA j') 3` and `S_B : SmoothModelSurfaceStage4D (S₂'.toThickened.basisB j')`!
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  let TW_n : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
  obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
    p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
  have hOut2_eq (o : r₂.Outlet) :
      (r₂.outletCircle o).chart = r₂.surface.chart ∘ r₂.surface.sites.outletChart o.1.1.1 o.1.2 1 := by
    rw [TowerStage.outletCircle, r₂.surface.outgoingBoundary_eq, r₂.freeFactorUntwisted o.1 o.2]
  let sgn_d : ℝ := match i₂.1.2 with | .second => 1 | .first => -1
  let sgn_s : ℝ := match i₂.1.2 with | .second => -1 | .first => 1
  have hsgn_d : |sgn_d| = 1 := by cases i₂.1.2 <;> norm_num [sgn_d]
  have hsgn_s : |sgn_s| = 1 := by cases i₂.1.2 <;> norm_num [sgn_s]
  -- Exact collar properties + germ agreement for BOTH `i₂d` (`isSelf = false`) and `i₂` (`isSelf = true`)!
  have hExtCol_props : ∀ (isSelf : Bool) (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o : r₂.Outlet := if isSelf then i₂ else i₂d
      let sg : ℝ := if isSelf then sgn_s else sgn_d
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sg (TW_n (handleToEuc4 p))
      let out := o.1.2.outletCoordinates w_pol
      ((if isSelf then r₃.surface.attachingBoundary.chart w_pol else (dec.h₂ i₁ i₂d).attachingBoundary.chart w_pol) =
        r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2)) ∧
      out.1 ∈ puncturedTorus ∧
      ‖out.2‖ < ρ_side ∧ ‖out.2‖ < ρ_tube2 ∧ ‖out.2‖ < ρ_tube0 ∧
      (o.1.2 = .first → 0 < out.2.re) ∧ (o.1.2 = .second → out.2.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖out.2‖) := by
    intro isSelf p hge o sg w_pol out
    have hu_lo : 1 - η_c / 8 ≤ ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1‖ := by
      rw [hTWn_norm]; simpa [handleToEuc4] using hge
    have hu_hi : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1‖ ≤ 1 := by
      rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hv_le : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).2‖ ≤ 1 := by
      rw [hTWn_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hsg : |sg| = 1 := by cases isSelf <;> [exact hsgn_d; exact hsgn_s]
    have hp := routeB_extPolarCollarMap_outlet_props hηc0 (by linarith) hδc0 hδc_η hρtor_pos hρtor_le
      hΛc0 hΛc2 hsg o.1.2 hu_lo hu_hi hv_le
    have hdist_ac : ∀ (ε_g : ℝ), η_c / 8 + 4 * ρ_tor < ε_g → w_pol ∈ Metric.thickening ε_g attachingCircle := by
      intro ε_g hlt
      have hrad1 : ‖(radialDirection w_pol.1).val‖ = 1 := unitSphere.unit _
      refine Metric.mem_thickening_iff.mpr ⟨((radialDirection w_pol.1).val, 0),
        attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
      have hsub : w_pol.1 - (radialDirection w_pol.1).val = (‖w_pol.1‖ - 1) • (radialDirection w_pol.1).val := by
        rw [sub_smul, one_smul, scale_radialDirection w_pol.1]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith [hp.2.2.2.2.1])]
      constructor <;> linarith [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1]
    have hgerm_eq : (if isSelf then r₃.surface.attachingBoundary.chart w_pol
        else (dec.h₂ i₁ i₂d).attachingBoundary.chart w_pol) =
        r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2) := by
      cases isSelf
      · dsimp only [o, sg, w_pol, out]
        have hV := hVgd_eq w_pol (hVgd'_mem (hεgd_thick (hdist_ac ε_gd (by dsimp [ρ_tor]; linarith))))
        rw [hV, hOut2_eq i₂d]
        simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, i₂d, p1bStep3_dualStage2Outlet]; rfl
      · dsimp only [o, sg, w_pol, out]
        have hV := hVgs_eq w_pol (hVgs'_mem (hεgs_thick (hdist_ac ε_gs (by dsimp [ρ_tor]; linarith))))
        rw [hV, hOut2_eq i₂]
        simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one]; rfl
    refine ⟨hgerm_eq, hδpt o.1.2 _ _ (lt_of_le_of_lt hp.2.2.2.1 (by dsimp [ρ_tor]; linarith)),
      by dsimp [ρ_tor] at *; linarith [hp.2.2.1],
      by dsimp [ρ_tor] at *; linarith [hp.2.2.1],
      by dsimp [ρ_tor] at *; linarith [hp.2.2.1],
      hp.1, hp.2.1, fun hlt => hp.2.2.2.2.2.2.2 (by rw [hTWn_norm]; simpa [handleToEuc4] using hlt)⟩
  -- Exact boundary matches on `S₂'.basisA j'` (`i₂d`) and `S₂'.basisB j'` (`i₂`)!
  have hbA_match : ∀ p : attachingRegion,
      (S₂'.toThickened.basisA j').map p =
        T6.Φ ((dec.h₂ i₁ i₂d).attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p.1)))) := fun p => by
    have hp1 : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p.1))).1‖ = 1 := by
      rw [hTWn_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p.2
    rw [routeB_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1]
    have hEq_g := (hExtCol_props false p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1
    dsimp only at hEq_g
    rw [routeB_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1] at hEq_g
    rw [hEq_g, p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p, hS2'_basA p]
    cases hf : i₂.1.2
    · have h1 := (hS2_basis j₀ η_c hηc0 p).2
      rw [h1, hej]; simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, sgn_d, HandleSites.outletChart]
    · have h1 := (hS2_basis j₀ η_c hηc0 p).1
      rw [h1, hej]; simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, sgn_d, HandleSites.outletChart]
  have hbB_match : ∀ p : attachingRegion,
      (S₂'.toThickened.basisB j').map p =
        T6.Φ (r₃.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p.1)))) := fun p => by
    have hp1 : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p.1))).1‖ = 1 := by
      rw [hTWn_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p.2
    rw [routeB_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1]
    have hEq_g := (hExtCol_props true p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1
    dsimp only at hEq_g
    rw [routeB_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1] at hEq_g
    rw [hEq_g, p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p, hS2'_basB p]
    cases hf : i₂.1.2
    · have h1 := (hS2_basis j₀ η_c hηc0 p).1
      rw [h1, hej]; simp [hf, sgn_s, HandleSites.outletChart]
    · have h1 := (hS2_basis j₀ η_c hηc0 p).2
      rw [h1, hej]; simp [hf, sgn_s, HandleSites.outletChart]
  obtain ⟨G_A, η_colA, hηcolA0, hηcolA_le, hGA_col_raw, hGA_Wcl, hGA_body, hGA_caps, hGA_open, hGA_rot_avoid⟩ :=
    hGA_build ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith) hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id hsgn_d hbA_match
  obtain ⟨_, _, S_B, _, hSB_W, hSB_tube, hSB_twoZone, _, _, _, ⟨η_colB, hηcolB0, hηcolB_le, hSB_col_raw⟩, _, _⟩ :=
    hSB_build ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith) hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id hsgn_s hbB_match
  -- Exact `extBasisModel4D` outer-collar agreement for `G_A` (`δ_A = 4 * η_colA`) and `S_B` (`δ_B = 4 * η_colB`)!
  let δ_A : ℝ := 4 * η_colA
  let δ_B : ℝ := 4 * η_colB
  have hδA0 : 0 < δ_A := by dsimp [δ_A]; positivity
  have hδA8 : δ_A ≤ 1 / 8 := by dsimp [δ_A]; linarith
  have hδB0 : 0 < δ_B := by dsimp [δ_B]; positivity
  have hδB8 : δ_B ≤ 1 / 8 := by dsimp [δ_B]; linarith
  have hS2'_ext_match : ∀ (side : Bool) (p : StandardHandle), 1 - δ_c / 4 ≤ ‖(p.1 : Euc2)‖ →
      S₂'.torusMap j' (extBasisModel4D side (collarLinMap Λ_c (handleToEuc4 p))) =
        T6.Φ ((if side then r₃.surface.attachingBoundary.chart else (dec.h₂ i₁ i₂d).attachingBoundary.chart)
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c (if side then sgn_s else sgn_d) (TW_n (handleToEuc4 p)))) := by
    intro side p hge
    have hp_lo : 1 - δ_c / 4 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by simpa [handleToEuc4] using hge
    have hp_hi : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 := by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hv0 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 0| ≤ 1 := by
      simpa [handleToEuc4] using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hv1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ 1 := by
      simpa [handleToEuc4] using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hcl_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ = 1 - Λ_c * (1 - ‖(p.1 : Euc2)‖) := by
      have hp1_pos : 0 < ‖(p.1 : Euc2)‖ := by linarith only [hge, hδc8]
      have h1mL_pos : 0 < 1 - Λ_c * (1 - ‖(p.1 : Euc2)‖) := by
        nlinarith only [mem_closedBall_zero_iff.mp p.1.2, hge, hδc8, hΛc0, hΛc2]
      rw [collarLinMap_norm_fst (by simpa [handleToEuc4] using hp1_pos)
        (by simpa [handleToEuc4] using h1mL_pos),
        handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hcl_lo : 0 < ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ := by
      rw [hcl_norm]; nlinarith only [mem_closedBall_zero_iff.mp p.1.2, hge, hδc8, hΛc0, hΛc2]
    have hcl_hi : ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ < 2 := by
      rw [hcl_norm]; nlinarith only [mem_closedBall_zero_iff.mp p.1.2, hge, hδc8, hΛc0, hΛc2]
    have hgerm := (hExtCol_props side p (by dsimp [δ_c] at hge; linarith)).1
    dsimp only at hgerm
    rw [hgerm]
    rw [hS2'_ext side hcl_lo hcl_hi, hS2_torEq j₀, hej]
    cases hf : i₂.1.2
    · rw [p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith) hδc0 hδc_η hδc8 hρtor_pos hρtor_le
          hΛc0 hΛc2 (by norm_num) (!side) hp_lo hp_hi hv0 hv1]
      cases side <;> simp [sgn_s, sgn_d, i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, TW_n]
    · rw [p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith) hδc0 hδc_η hδc8 hρtor_pos hρtor_le
          hΛc0 hΛc2 (by norm_num) side hp_lo hp_hi hv0 hv1]
      cases side <;> simp [sgn_s, sgn_d, i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, TW_n]
  have hGA_col : ∀ p : StandardHandle, 1 - δ_A / 4 ≤ ‖(p.1 : Euc2)‖ →
      G_A.stage.baseMap (handleToEuc4 p) =
        S₂'.torusMap j' (extBasisModel4D false (collarLinMap Λ_c (handleToEuc4 p))) := fun p hge => by
    rw [hGA_col_raw p (by dsimp [δ_A] at hge; linarith), hS2'_ext_match false p (by dsimp [δ_A] at hge; linarith)]
    rfl
  have hSB_col : ∀ p : StandardHandle, 1 - δ_B / 4 ≤ ‖(p.1 : Euc2)‖ →
      S_B.baseMap (handleToEuc4 p) =
        S₂'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (handleToEuc4 p))) := fun p hge => by
    rw [hSB_col_raw p (by dsimp [δ_B] at hge; linarith), hS2'_ext_match true p (by dsimp [δ_B] at hge; linarith)]
    rfl
  -- Step 5: Verify `hGA_inter_S2`, `hSB_inter_S2`, `hGA_disj_SB`, `hGA_openCaps_disj`, and `Z_core` avoidance!
  have hGA_inter_S2 : G_A.bodyCarrier ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisA j').map := by
    apply Subset.antisymm _ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier G_A) (S₂'.toThickened.basisA_subset j'))
    rintro y ⟨hy_b, hy_S⟩
    rw [hS2'_thick] at hy_S
    rcases hGA_body y hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbd)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS2_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hzx := T6.injective (hWcl_W (hKbd_sub hz).2) hz'W hEq.symm
      exact Set.disjoint_left.mp hSep_d hz (hzx ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, ht2, _, _, _, hexit⟩ := hExtCol_props false p hge
        dsimp only at heq ht ht2 hexit
        rw [heq] at hy_S
        have hle := hS2_torNorm j₀ _ _ ht (by rw [hej]; exact hy_S) ht2
        dsimp only [ρ_tor] at hexit; linarith [hexit hlt]
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (hbA_match ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩).symm⟩
  have hSB_twoZone_clean : ∀ y ∈ S_B.toThickened.thickening,
      y ∈ T6.Φ '' closure O_bs ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = T6.Φ (r₃.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p)))) := fun y hy => by
    rcases hSB_twoZone y hy with ⟨z, hz, rfl⟩ | hcol
    · left; refine ⟨z, subset_closure (hρObs_sub ?_), rfl⟩
      exact (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by dsimp [ρ_tor]; linarith)))) hz
    · exact Or.inr hcol
  have hSB_inter_S2 : S_B.toThickened.thickening ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisB j').map := by
    apply Subset.antisymm _ (subset_inter S_B.toThickened.bdry_subset (S₂'.toThickened.basisB_subset j'))
    rintro y ⟨hy_b, hy_S⟩
    rw [hS2'_thick] at hy_S
    rcases hSB_twoZone_clean y hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbs)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS2_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hzx := T6.injective (hUc0_W i₂ (hObs_cl_sub hz)) hz'W hEq.symm
      exact Set.disjoint_left.mp hSep_s hz (hzx ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, ht2, _, _, _, hexit⟩ := hExtCol_props true p hge
        dsimp only at heq ht ht2 hexit
        rw [heq] at hy_S
        have hle := hS2_torNorm j₀ _ _ ht (by rw [hej]; exact hy_S) ht2
        dsimp only [ρ_tor] at hexit; linarith [hexit hlt]
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (hbB_match ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩).symm⟩
  have hGA_disj_SB : Disjoint G_A.bodyCarrier S_B.toThickened.thickening := by
    rw [Set.disjoint_left]; intro y hyA hyB
    rcases hGA_body y hyA with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, rfl⟩
    · rcases hSB_twoZone_clean _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · have hzx := T6.injective (hWcl_W (hKbd_sub hz₁).2) (hUc0_W i₂ (hObs_cl_sub hz₂)) hEq.symm
        exact Set.disjoint_left.mp (hUc0_pw hi₂_ne) (hKbd_sub hz₁).1 (hzx ▸ hObs_cl_sub hz₂)
      · obtain ⟨heq, ht, hside, _, ht0, hpos, hneg, _⟩ := hExtCol_props true p₂ hge₂
        dsimp only at heq ht hside ht0 hpos hneg
        have hz2W : r₃.surface.attachingBoundary.chart _ ∈ T6.W := by
          rw [heq]; exact (htube2_sub ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).2
        have hzx := T6.injective (hWcl_W (hKbd_sub hz₁).2) hz2W hEq.symm
        rw [heq] at hzx
        exact hUc0_side i₂d i₂ hi₂_ne _ _ ht hside hpos hneg (hzx ▸ (hKbd_sub hz₁).1)
    · rcases hSB_twoZone_clean _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · obtain ⟨heq, ht, hside, _, ht0, hpos, hneg, _⟩ := hExtCol_props false p₁ hge₁
        dsimp only at heq ht hside ht0 hpos hneg
        have hz1W : (dec.h₂ i₁ i₂d).attachingBoundary.chart _ ∈ T6.W := by
          rw [heq]; exact (htube2_sub ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).2
        have hzx := T6.injective hz1W (hUc0_W i₂ (hObs_cl_sub hz₂)) hEq.symm
        rw [heq] at hzx
        exact hUc0_side i₂ i₂d hi₂_ne.symm _ _ ht hside hpos hneg (hzx ▸ hObs_cl_sub hz₂)
      · obtain ⟨heq₁, ht₁, _, _, ht0₁, hpos₁, hneg₁, _⟩ := hExtCol_props false p₁ hge₁
        obtain ⟨heq₂, ht₂, _, _, ht0₂, hpos₂, hneg₂, _⟩ := hExtCol_props true p₂ hge₂
        dsimp only at heq₁ ht₁ ht0₁ hpos₁ hneg₁ heq₂ ht₂ ht0₂ hpos₂ hneg₂
        have hs1 := htube2_sub ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht₁), mem_ball_zero_iff.mpr ht0₁⟩
        have hs2 := htube2_sub ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht₂), mem_ball_zero_iff.mpr ht0₂⟩
        have hzx := T6.injective (heq₁.symm ▸ hs1.2) (heq₂.symm ▸ hs2.2) hEq.symm
        rw [heq₁, heq₂] at hzx
        have hpair := e_r2.injOn hs1.1 hs2.1 (by rw [congrFun he_eq2, congrFun he_eq2]; exact hzx)
        have hre := congrArg (fun q : r₂.surface.sites.ambientSurface × ℂ => q.2.re) hpair
        dsimp only at hre
        cases hf : i₂.1.2
        · have h1 := hneg₁ (by simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf])
          have h2 := hpos₂ hf
          linarith
        · have h1 := hpos₁ (by simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf])
          have h2 := hneg₂ hf
          linarith
  have hGA_caps_disj_S2 : Disjoint G_A.capsCarrier S₂'.toThickened.thickening := by
    rw [hS2'_thick, Set.disjoint_left]; intro y hyC hyS
    rcases hGA_caps hyC with ⟨z, hz, rfl⟩
    have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
        r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbd)) :=
      image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
    rcases hS2_tube hyS with ⟨z', hz', hEq⟩
    have hz'W : z' ∈ T6.W := by
      rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
    have hzx := T6.injective (hWcl_W (hKbd_sub hz).2) hz'W hEq.symm
    exact Set.disjoint_left.mp hSep_d hz (hzx ▸ hsub hz')
  have hGA_openCaps_disj : Disjoint G_A.openCapsCarrier (S₂'.toThickened.thickening ∪ G_A.bodyCarrier) :=
    Disjoint.union_right (hGA_caps_disj_S2.mono_left (SmoothModelGrope4D.openCapsCarrier_subset_capsCarrier G_A))
      (Disjoint.union_left (disjoint_iUnion_left.mpr fun l => G_A.child_openCaps_disj_body (Sum.inl l))
        (disjoint_iUnion_left.mpr fun l => G_A.child_openCaps_disj_body (Sum.inr l)))
  have hGA_car_nK : Disjoint G_A.carrier K_ext := by
    rw [Set.disjoint_left]; rintro y (hb | hc) hK
    · exact (hGA_Wcl hb).2 hK
    · rcases hGA_caps hc with ⟨z, hz, rfl⟩; exact (hKbd_sub hz).2.2 hK
  have hGA_car_disj_r3 : Disjoint G_A.carrier (T6.Φ '' r₃.surface.image) := by
    have hr3_sub_h2 : r₃.surface.image ⊆ U_c0 i₂ ∪ r₂.surface.image := fun x hx => by
      by_cases hA : x ∈ (dec.h₂ i₁ i₂).attachingBoundary.support
      · exact Or.inr (r₂.body (r₂.nostrict (ha₂.entry_interiorSupport i₂ hA)))
      · exact Or.inl (hUc0_int i₂ ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body hx), hA⟩)
    rw [Set.disjoint_left]; intro y hy ⟨x, hx, hEqx⟩
    have hy_case : y ∈ T6.Φ '' K_bd ∨ ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = T6.Φ ((dec.h₂ i₁ i₂d).attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p)))) := by
      rcases hy with hb | hc
      · exact hGA_body y hb
      · exact Or.inl (hGA_caps hc)
    rcases hy_case with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · have hzx := T6.injective (hWcl_W (hKbd_sub hz).2) (hr₃_W hx) hEqx.symm
      rcases hr3_sub_h2 (hzx ▸ hx) with hU2 | hR2
      · exact Set.disjoint_left.mp (hUc0_pw hi₂_ne) (hKbd_sub hz).1 hU2
      · exact Set.disjoint_left.mp (hUc0_disj i₂d) (hKbd_sub hz).1 (r₂.body hR2)
    · obtain ⟨heq, ht, hside, _, ht0, hpos, hneg, _⟩ := hExtCol_props false p hge
      dsimp only at heq ht hside ht0 hpos hneg
      have hs1 := htube2_sub ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩
      have hzx := T6.injective (heq.symm ▸ hs1.2) (hr₃_W hx) hEqx.symm
      rw [heq] at hzx
      rcases hr3_sub_h2 (hzx ▸ hx) with hU2 | ⟨s, hs, hEqs⟩
      · exact hUc0_side i₂ i₂d hi₂_ne.symm _ _ ht hside hpos hneg hU2
      · have hs2 := htube2_sub ⟨hsurf2_sub hs, mem_ball_self hρt0_pos⟩
        have hpair := e_r2.injOn hs1.1 hs2.1 (by rw [congrFun he_eq2, congrFun he_eq2]; exact hEqs.symm)
        have hw0 : (i₂d.1.2.outletCoordinates _).2 = 0 := congrArg Prod.snd hpair
        cases hf : i₂d.1.2
        · have := hpos hf; rw [hw0] at this; simp at this
        · have := hneg hf; rw [hw0] at this; simp at this
  -- Step 6: 3-piece partition of `T6.Φ '' r₃.surface.image` (`R3_in ∪ S₂'.thickening ∪ S_B.coreSurface`)!
  have hSB_collar_r3 : ∀ u : Euc2, 1 - δ_B / 4 ≤ ‖u‖ → ‖u‖ ≤ 1 →
      have hu_pos : 0 < ‖u‖ := by linarith
      have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      let z_u : ℂ := (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
      z_u ∈ r₃.surface.sites.puncturedDisk ∧
      (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2)) ∧
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
        T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u)) := by
    intro u hu_lo hu_hi hu_pos hdir z_u
    have hrout_hi : 1 + Λ_c * (1 - ‖u‖) ≤ 2 := by nlinarith only [hΛc0, hΛc2, hu_lo, hu_hi, hδB8]
    have hrout_lo : 1 ≤ 1 + Λ_c * (1 - ‖u‖) := by nlinarith only [hΛc0, hu_hi]
    have h1m_pos : 0 < 1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖)) := by
      have : ρ_tor < 1 / 4 := by dsimp [ρ_tor]; linarith only [hρ_pi, hρ0, Real.two_le_pi]
      nlinarith only [hrout_hi, hρtor_pos, this]
    have hz_norm : ‖z_u‖ = 1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖)) := by
      dsimp only [z_u]; rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
    have hz_gt_far : 1 - ε_far < ‖z_u‖ := by
      rw [hz_norm]; dsimp only [ρ_tor]; nlinarith only [hrout_hi, hρ0, hρ_far_lt]
    have hz_le1 : ‖z_u‖ ≤ 1 := by rw [hz_norm]; nlinarith only [hrout_lo, hρtor_pos]
    obtain ⟨hz_pd, hz_rem, hz_chart⟩ := hr3_band_sub_chart z_u hz_gt_far hz_le1
    refine ⟨hz_pd, fun _ => hz_rem (by rw [hz_norm]; nlinarith only [hrout_lo, hρtor_pos]), ?_⟩
    let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hcol := hSB_col p_u hu_lo
    change S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
      S₂'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))) at hcol
    rw [hcol, hz_chart]
    have hcore := p1bStep3_sub1E_oaiTorusPinched_extBasis_core hρtor_pos hρtor_le hΛc0 hΛc2 i₂.1.2 (by linarith only [hu_lo, hδB8]) hu_hi
    have htor : S₂'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))) =
        T6.Φ (r₂.surface.chart (Prod.map (r₂.surface.sites.torusInclusion i₂.1.1.1) id
          (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1
            (match i₂.1.2 with
              | .second => extBasisModel4D true (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))
              | .first => torusSwapAB4D (extBasisModel4D true (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))))))) := by
      have hcl_n : ‖(euc4ToEuc2Prod (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))).1‖ = 1 - Λ_c * (1 - ‖u‖) := by
        rw [collarLinMap_norm_fst (by simpa using hu_pos)
          (by simpa using show (0 : ℝ) < 1 - Λ_c * (1 - ‖u‖) by nlinarith only [hΛc0, hΛc2, hu_lo, hu_hi, hδB8]),
          euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hS2'_ext true (by rw [hcl_n]; nlinarith only [hΛc0, hΛc2, hu_lo, hu_hi, hδB8])
        (by rw [hcl_n]; nlinarith only [hΛc0, hΛc2, hu_lo, hu_hi, hδB8])]
      cases hf : i₂.1.2
      · rw [← p1bStep3_sub1E_torusSwapAB4D_extBasisTrue_core hΛc0 hΛc2 (by linarith only [hu_lo, hδB8]) hu_hi, hS2_torEq j₀, hej]
      · rw [hS2_torEq j₀, hej]
    rw [htor, hcore]
    simp [HandleSites.outletChart, rotateNormal_one, z_u]
  obtain ⟨uInv, _, _, huInv_surj, huInv_open⟩ :=
    p1bStep3A_polarCollar_homeo_props hρtor_pos hρtor_le hΛc0 hΛc2 hδB0 hδB8
  let δ_band : ℝ := ρ_tor * (1 + Λ_c * (δ_B / 4))
  have hδb_lt_far : δ_band < ε_far := by
    dsimp only [δ_band, ρ_tor]; nlinarith only [hρ0, hρ_far_lt, hΛc0, hΛc2, hδB0, hδB8]
  let O_band_in : Set r₃.surface.sites.ambientSurface :=
    r₃.surface.sites.planeInclusion '' {z : ℂ | 1 - δ_band < ‖z‖ ∧ ‖z‖ < 1 + ε_far}
  have hObi_open : IsOpen O_band_in := by
    have hsub_ch : {z : ℂ | 1 - δ_band < ‖z‖ ∧ ‖z‖ < 1 + ε_far} ⊆ r₃.surface.sites.planeChartSource := by
      intro z ⟨hz_lo, _⟩
      rw [HandleSites.planeChartSource, r₃.surface.sites.remainingPlane_iff]; intro p hp hmem
      rw [ScaledDisk.mem_image_iff, closedDisk_mem] at hmem
      have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
        change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
        ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
      have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
      linarith [hη₃_sites p hp, p.radius_pos]
    exact r₃.surface.sites.diffeoOn_planeInclusion.isOpen_image
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)) hsub_ch
  let R3_in_c : Set complexTwoSpace := r₃.surface.parametrization '' (r₃.surface.sites.surface \ O_band_in)
  have hR3in_cpt_c : IsCompact R3_in_c :=
    (r₃.surface.sites.isCompact_surface.diff hObi_open).image_of_continuousOn
      (r₃.surface.continuousOn_parametrization.mono sdiff_subset)
  let R3_in : Set M := T6.Φ '' R3_in_c
  have hR3in_cl : IsClosed R3_in :=
    (hR3in_cpt_c.image_of_continuousOn (T6.smooth.continuousOn.mono (by
      rintro _ ⟨x, hx, rfl⟩; exact hr₃_W ⟨x, hx.1, rfl⟩))).isClosed
  have hR3in_disj_tor : Disjoint R3_in (S₂'.torusMap j' '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨x, ⟨hx_s, hx_nO⟩, rfl⟩, rfl⟩ hy_tor
    have hy_S2 : T6.Φ (r₃.surface.parametrization x) ∈ S₂.toThickened.thickening := by
      rw [← hS2'_thick, S₂'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j', hy_tor⟩)
    by_cases hx_far : x ∈ O_band_far
    · rcases hx_far with ⟨z, ⟨hz_lo, _⟩, rfl⟩
      have hz_le1 : ‖z‖ ≤ 1 := by
        have hmem := (r₃.surface.sites.planeInclusion_mem_surface_iff (by
          rw [HandleSites.planeChartSource, r₃.surface.sites.remainingPlane_iff]; intro p hp hmem
          rw [ScaledDisk.mem_image_iff, closedDisk_mem] at hmem
          have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
            change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
          rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
            ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
          have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
          linarith [hη₃_sites p hp, p.radius_pos])).mp hx_s
        exact mem_closedUnitDisk_iff.mp hmem
      have hz_n_in : ‖z‖ ≤ 1 - δ_band := by
        by_contra hgt; push Not at hgt; exact hx_nO ⟨z, ⟨hgt, by linarith⟩, rfl⟩
      have hch := (hr3_band_sub_chart z hz_lo hz_le1).2.2
      rw [hch, HandleSites.outletChart_base] at hy_S2
      have hgen_pt : i₂.1.2.coordinateCircle (radialDirection z) ∈ puncturedTorus :=
        axes_subset_puncturedTorus (coordinateCircle_axes i₂.1.2 (radialDirection z))
      have hnorm_w : ‖((i₂.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ = 1 - ‖z‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        cases i₂.1.2 <;> simp [TorusFactor.signedDistance, abs_of_nonneg (by linarith : 0 ≤ 1 - ‖z‖)]
      have hlt_tube : ‖((i₂.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ < ρ_tube2 := by rw [hnorm_w]; linarith
      have hle_tor := hS2_torNorm j₀ _ _ hgen_pt (by simpa [hej, HandleSites.generatingCircle] using hy_S2) hlt_tube
      rw [hnorm_w] at hle_tor
      have hgt_tor : ρ_tor < δ_band := by
        dsimp only [δ_band]; nlinarith only [hρtor_pos, hΛc0, hδB0]
      linarith
    · have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_r3far)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS2_tube hy_S2 with ⟨z', hz', hEq'⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hzx := T6.injective (hr₃_W ⟨x, hx_s, rfl⟩) hz'W hEq'.symm
      exact Set.disjoint_left.mp hSep_r3far ⟨x, ⟨hx_s, hx_far⟩, rfl⟩ (hzx ▸ hsub hz')
  have hr3_partition : T6.Φ '' r₃.surface.image ⊆ R3_in ∪ S₂'.toThickened.thickening ∪ S_B.toThickened.coreSurface := by
    rintro _ ⟨_, ⟨x, hx_s, rfl⟩, rfl⟩
    by_cases hx_in : x ∈ O_band_in
    · rcases hx_in with ⟨z, ⟨hz_lo, _⟩, rfl⟩
      have hz_le1 : ‖z‖ ≤ 1 := by
        have hmem := (r₃.surface.sites.planeInclusion_mem_surface_iff (by
          rw [HandleSites.planeChartSource, r₃.surface.sites.remainingPlane_iff]; intro p hp hmem
          rw [ScaledDisk.mem_image_iff, closedDisk_mem] at hmem
          have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
            change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
          rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
            ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
          have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
          linarith [hη₃_sites p hp, p.radius_pos])).mp hx_s
        exact mem_closedUnitDisk_iff.mp hmem
      by_cases hz_tor : 1 - ρ_tor ≤ ‖z‖
      · left; right; rw [hS2'_thick, S₂.thickening_eq]; right; refine mem_iUnion.mpr ⟨j, ?_⟩
        obtain ⟨z_m, hz_m, hz_eq⟩ := p1bStep3_sub1E_outlet_innerBand_mem_modelTorus hρtor_pos hρtor_le i₂.1.2 hz_tor hz_le1
        refine ⟨z_m, hz_m, ?_⟩
        rw [hS2_torEq j₀, hej, (hr3_band_sub_chart z (by linarith) hz_le1).2.2]
        simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, hz_eq]
      · push Not at hz_tor; right
        obtain ⟨hu_lo, hu_hi, hu_eq⟩ := huInv_surj z hz_lo hz_tor
        set u := uInv z
        have hu_ne : ‖u‖ ≠ 0 := by linarith
        have hcol := (hSB_collar_r3 u hu_lo.le hu_hi.le).2.2
        have hzu : (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
            (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
              ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
                rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ hu_ne])⟩)).val = z := by
          simpa [dite_eq_right hu_ne] using hu_eq
        rw [hzu] at hcol
        rw [← hcol, S_B.coreSurface_eq]; left
        let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hp_punc : p_u ∈ puncturedDiscBase S_B.toThickened.genus S_B.genus_pos := fun l => by
          by_contra hlt; push Not at hlt
          have := punctureBall_norm_lt_quarter S_B.genus_pos l hlt.le
          linarith
        exact ⟨handleToEuc4 p_u, ⟨p_u, ⟨hp_punc, rfl⟩, rfl⟩, rfl⟩
    · left; left; exact ⟨_, ⟨x, ⟨hx_s, hx_in⟩, rfl⟩, rfl⟩
  -- Step 7: Build `Z_core := T6.Φ '' fplusTowerBody (dec.h₂ i₁ i₂d) ∪ T6.Φ '' r₂.surface.image` and run `p1bStep3A_exterior_TMinus_coreAvoid`!
  let Z_core : Set M := T6.Φ '' fplusTowerBody (dec.h₂ i₁ i₂d) ∪ T6.Φ '' r₂.surface.image
  have hZcore_cl : IsClosed Z_core := by
    have h1 : IsCompact (fplusTowerBody (dec.h₂ i₁ i₂d)) := by
      have hbd : fplusTowerBody (dec.h₂ i₁ i₂d) =
          r₃d.support ∪ (⋃ i₃, (dec.r₄ i₁ i₂d i₃).support) ∪ (⋃ i₃, ⋃ i₄, (dec.r₅ i₁ i₂d i₃ i₄).support) := by
        ext x; simp only [dec.eq₃ i₁ i₂d, fplusTowerBody, mem_union, mem_iUnion]
        constructor
        · rintro (h3 | ⟨i₃, hi₃⟩)
          · exact Or.inl (Or.inl h3)
          · rw [dec.eq₄ i₁ i₂d i₃, fplusTowerBody] at hi₃
            rcases hi₃ with h4 | h4c
            · exact Or.inl (Or.inr ⟨i₃, h4⟩)
            · rcases mem_iUnion.mp h4c with ⟨i₄, hi₄⟩
              rw [dec.eq₅ i₁ i₂d i₃ i₄, fplusTowerBody] at hi₄
              rcases hi₄ with h5 | h5c
              · exact Or.inr ⟨i₃, i₄, h5⟩
              · rcases mem_iUnion.mp h5c with ⟨i₅, hi₅⟩
                rw [dec.eq₆ i₁ i₂d i₃ i₄ i₅, fplusTowerBody] at hi₅
                have ha5 : (Tower.attach (dec.r₅ i₁ i₂d i₃ i₄) (dec.h₅ i₁ i₂d i₃ i₄)).Admissible :=
                  dec.eq₅ i₁ i₂d i₃ i₄ ▸ (dec.eq₄ i₁ i₂d i₃ ▸ (dec.eq₃ i₁ i₂d ▸ ha₂.sub i₂d).sub i₃).sub i₄
                have hatt : x ∈ (dec.h₅ i₁ i₂d i₃ i₄ i₅).attachingBoundary.support := by
                  rw [dec.eq₆ i₁ i₂d i₃ i₄ i₅]; exact hi₅
                exact Or.inr ⟨i₃, i₄, (dec.r₅ i₁ i₂d i₃ i₄).nostrict (ha5.entry_interiorSupport i₅ hatt)⟩
        · rintro ((h3 | ⟨i₃, h4⟩) | ⟨i₃, i₄, h5⟩)
          · exact Or.inl h3
          · exact Or.inr ⟨i₃, by rw [dec.eq₄ i₁ i₂d i₃, fplusTowerBody]; exact Or.inl h4⟩
          · exact Or.inr ⟨i₃, by rw [dec.eq₄ i₁ i₂d i₃, fplusTowerBody]; exact Or.inr (mem_iUnion.mpr ⟨i₄, by
              rw [dec.eq₅ i₁ i₂d i₃ i₄, fplusTowerBody]; exact Or.inl h5⟩)⟩
      rw [hbd]
      haveI : Finite r₃d.Outlet := inferInstance
      haveI (i₃) : Finite (dec.r₄ i₁ i₂d i₃).Outlet := inferInstance
      exact ((r₃d.compact_support.union (isCompact_iUnion fun i₃ => (dec.r₄ i₁ i₂d i₃).compact_support)).union
        (isCompact_iUnion fun i₃ => isCompact_iUnion fun i₄ => (dec.r₅ i₁ i₂d i₃ i₄).compact_support))
    exact ((h1.image_of_continuousOn (T6.smooth.continuousOn.mono ((fplusTowerBody_subset_support _).trans hh2d_W))).union
      (r₂.surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₂_W))).isClosed
  let α_ext : ℝ := gropeShiftBound 3
  have hαext0 : 0 < α_ext := by dsimp [α_ext, gropeShiftBound]; positivity
  have hαext16 : α_ext ≤ 1 / 16 := (gropeShiftBound_le_200 3).trans (by norm_num)
  let ρ_ext : ℝ := min (Real.sin α_ext / 8) (1 / 32)
  have hρext0 : 0 < ρ_ext := by
    have hα_lt_pi : α_ext < Real.pi := by linarith [Real.two_le_pi]
    exact lt_min (by have := Real.sin_pos_of_pos_of_lt_pi hαext0 hα_lt_pi; positivity) (by norm_num)
  have hZcore_disj_proj : Disjoint Z_core
      (S₂'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
    have hKproj_sub_S2 : S₂'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆ S₂.toThickened.thickening := by
      rintro _ ⟨w, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
      rw [← hS2'_thick, S₂'.thickening_eq]; right; refine mem_iUnion.mpr ⟨j', w, ?_, rfl⟩
      rw [Function.comp_apply, p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hαext0 hαext16 hρext0 (min_le_left _ _) h1 h2 h3]
      let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
      let θ : BoundaryS1 := ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)])⟩
      let φ_a : ℝ := (1 / 8 : ℝ) * (2 * (‖u‖ - 1)) * (Real.sin α_ext + ρ_ext * v 1)
      let φ : BoundaryS1 := ⟨rotAngle2D φ_a torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      let wv : ClosedD2 := ⟨rotAngle2D (Real.pi * (1 - 2 * (‖u‖ - 1)) - (1 / 8 : ℝ) * ρ_ext * v 0) torusBaseE0,
        mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      refine ⟨((θ, φ), wv), ⟨?_, trivial⟩, rfl⟩
      have hφ_bd : |φ_a| ≤ 1 / 8 := by
        have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans h3
        have hsin : |Real.sin α_ext| ≤ 1 / 16 := Real.abs_sin_le_abs.trans (by rw [abs_of_pos hαext0]; exact hαext16)
        have h2u : |2 * (‖u‖ - 1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hsum : |Real.sin α_ext + ρ_ext * v 1| ≤ 1 := by
          calc |Real.sin α_ext + ρ_ext * v 1| ≤ |Real.sin α_ext| + |ρ_ext * v 1| := abs_add_le _ _
            _ ≤ 1 / 16 + (1 / 32) * 1 := by
                rw [abs_mul, abs_of_pos hρext0]
                have hρ32 : ρ_ext ≤ 1 / 32 := min_le_right _ _
                nlinarith only [hsin, hv1, hρext0, hρ32, abs_nonneg (v 1)]
            _ ≤ 1 := by norm_num
        dsimp only [φ_a]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        nlinarith only [h2u, hsum, abs_nonneg (2 * (‖u‖ - 1)), abs_nonneg (Real.sin α_ext + ρ_ext * v 1)]
      have hanti_dist : 1 / 4 ≤ ‖φ.1 - torusBaseE0‖ ^ 2 := by
        have hcos : 1 / 2 ≤ Real.cos φ_a := by
          have hc1 := Real.one_sub_sq_div_two_le_cos (x := φ_a)
          have h2 : φ_a ^ 2 ≤ (1 / 8) ^ 2 := by rw [← sq_abs]; nlinarith only [hφ_bd, abs_nonneg φ_a]
          linarith only [hc1, h2]
        have hsq : ‖φ.1 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos φ_a := by
          rw [euc2_norm_sq_expand]
          simp only [φ, rotAngle2D, torusAntiE0, torusBaseE0, PiLp.sub_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, mul_zero, mul_neg, mul_one, add_zero, sub_zero]
          have := Real.cos_sq_add_sin_sq φ_a; linear_combination this
        linarith only [hcos, hsq]
      change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
      linarith only [hanti_dist, sq_nonneg ‖θ.1 - torusBaseE0‖]
    have hRdual_split : ∀ y ∈ T6.Φ '' r₃d.surface.image,
        y ∉ S₂.toThickened.thickening ∨
        ∃ z_d : ℂ, 1 - ρ_tube0 < ‖z_d‖ ∧ ‖z_d‖ ≤ 1 ∧
          y = T6.Φ (r₂.surface.chart (r₂.surface.sites.outletChart i₂.1.1.1 (p1bStep3_swapFactor i₂.1.2) 1 (z_d, 0))) := by
      rintro _ ⟨x, hx, rfl⟩
      have hxb : x ∈ fplusTowerBody (dec.h₂ i₁ i₂d) := by
        rw [dec.eq₃ i₁ i₂d, fplusTowerBody]; exact Or.inl (r₃d.body hx)
      rcases hKhdin_split x hxb with hIn | ⟨z_d, hlo, hhi, hEq⟩
      · left; intro hyS
        have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
            r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_hdin)) :=
          image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
        rcases hS2_tube hyS with ⟨z', hz', hEq'⟩
        have hz'W : z' ∈ T6.W := by
          rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
        have hzx := T6.injective (hh2d_W ((fplusTowerBody_subset_support _) hxb)) hz'W hEq'.symm
        exact Set.disjoint_left.mp hSep_hdin hIn (hzx ▸ hsub hz')
      · right
        have h1 : 1 - ε_gd / 2 < ‖z_d‖ := by linarith [min_le_left (ε_gd / 2) (ρ_tube0 / 2)]
        have h2 : 1 - ρ_tube0 < ‖z_d‖ := by linarith [min_le_right (ε_gd / 2) (ρ_tube0 / 2)]
        have hrad1 : ‖(radialDirection z_d).val‖ = 1 := unitSphere.unit _
        have hz_V : (z_d, (0 : ℂ)) ∈ V_gd := hVgd'_mem (hεgd_thick (Metric.mem_thickening_iff.mpr
          ⟨((radialDirection z_d).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
            have hsub : z_d - (radialDirection z_d).val = (‖z_d‖ - 1) • (radialDirection z_d).val := by
              rw [sub_smul, one_smul, scale_radialDirection z_d]
            rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
            linarith⟩))
        have hEq2 := hVgd_eq (z_d, 0) hz_V
        rw [hOut2_eq i₂d] at hEq2
        exact ⟨z_d, h2, hhi, by rw [hEq, hEq2]; rfl⟩
    have hKproj_r3d := p1bStep3A_Kproj_disj_r3Dual r₂.surface r₃d.surface T6.injective
      he_eq2 hsurf2_sub htube2_sub i₂.1.1 i₂.1.2 S₂ j hρtor_pos hρtor_le
      (by dsimp [ρ_tor]; linarith) (fun z => by rw [hS2_torEq j₀, hej]) hRdual_split
      hαext0 hαext16 hρext0 (min_le_left _ _)
    refine Disjoint.union_left ?_ ?_
    · rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hyP
      rcases hKhdin_split x hx with hIn | ⟨z_d, hlo, hhi, hEq⟩
      · have hyS := hKproj_sub_S2 hyP
        have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
            r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_hdin)) :=
          image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
        rcases hS2_tube hyS with ⟨z', hz', hEq'⟩
        have hz'W : z' ∈ T6.W := by
          rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
        have hzx := T6.injective (hh2d_W ((fplusTowerBody_subset_support _) hx)) hz'W hEq'.symm
        exact Set.disjoint_left.mp hSep_hdin hIn (hzx ▸ hsub hz')
      · -- `x` is in the attaching collar of `dec.h₂ i₁ i₂d`, hence on `r₃d.surface.image`!
        have hx_r3d : x ∈ r₃d.surface.image := by
          have h1 : 1 - η₃d / 2 < ‖z_d‖ := by
            have hle : min (min (ε_gd / 2) (η₃d / 2)) (ρ_tube0 / 2) ≤ η₃d / 2 :=
              (min_le_left _ _).trans (min_le_right _ _)
            linarith
          have hz_pd : z_d ∈ r₃d.surface.sites.puncturedDisk := by
            refine ⟨mem_closedUnitDisk_iff.mpr hhi, ?_⟩
            rw [HandleSites.puncturedPlane, r₃d.surface.sites.remainingPlane_iff]
            intro p hp hmem
            rw [ScaledDisk.mem_image_iff, closedDisk_mem] at hmem
            have hinv : p.inverse.parametrize z_d = (p.radius⁻¹ : ℝ) • (z_d - p.center) := by
              change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z_d = _; rw [neg_smul, smul_sub]; abel
            rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
              ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
            have h3 : ‖z_d‖ - ‖p.center‖ ≤ ‖z_d - p.center‖ := norm_sub_norm_le z_d p.center
            linarith [hη₃d_sites p hp, p.radius_pos]
          rw [hEq, dec.eq₃ i₁ i₂d]
          exact ⟨r₃d.surface.sites.planeInclusion z_d, r₃d.surface.sites.plane_mem_surface hz_pd, rfl⟩
        exact Set.disjoint_left.mp hKproj_r3d ⟨x, hx_r3d, rfl⟩ hyP
    · -- `Disjoint (T6.Φ '' r₂.surface.image) (S₂'.torusMap j' '' K_proj)`: every point of `K_proj` has `‖w‖ = ρ_tor > 0`!
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨w, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, hEq⟩
      rw [Function.comp_apply, p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hαext0 hαext16 hρext0 (min_le_left _ _) h1 h2 h3] at hEq
      let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
      let θ : Euc2 := ‖u‖⁻¹ • u
      let φ_a : ℝ := (1 / 8 : ℝ) * (2 * (‖u‖ - 1)) * (Real.sin α_ext + ρ_ext * v 1)
      let φ : Euc2 := rotAngle2D φ_a torusAntiE0
      let wv : Euc2 := rotAngle2D (Real.pi * (1 - 2 * (‖u‖ - 1)) - (1 / 8 : ℝ) * ρ_ext * v 0) torusBaseE0
      have hθ1 : ‖θ‖ = 1 := by dsimp [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
      have hφ1 : ‖φ‖ = 1 := by dsimp [φ]; rw [norm_rotAngle2D, norm_torusAntiE0]
      have hwv1 : ‖wv‖ = 1 := by dsimp [wv]; rw [norm_rotAngle2D, norm_torusBaseE0]
      have hS2_eq : ∃ (t : twoTorus) (wc : ℂ), t ∈ puncturedTorus ∧ ‖wc‖ = ρ_tor ∧
          S₂'.torusMap j' (torusThickMap θ φ wv) = T6.Φ (r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 t, wc)) := by
        have hwv0 : |wv 0| < 2 := lt_of_le_of_lt ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le wv 0).trans hwv1.le) (by norm_num)
        have hwv1' : |wv 1| < 2 := lt_of_le_of_lt ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le wv 1).trans hwv1.le) (by norm_num)
        have hq_pt : (⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩) ∈ torusPunctured2D := by
          have hφ_bd : |φ_a| ≤ 1 / 8 := by
            have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans h3
            have hsin : |Real.sin α_ext| ≤ 1 / 16 := Real.abs_sin_le_abs.trans (by rw [abs_of_pos hαext0]; exact hαext16)
            have h2u : |2 * (‖u‖ - 1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            have hsum : |Real.sin α_ext + ρ_ext * v 1| ≤ 1 := by
              calc |Real.sin α_ext + ρ_ext * v 1| ≤ |Real.sin α_ext| + |ρ_ext * v 1| := abs_add_le _ _
                _ ≤ 1 / 16 + (1 / 32) * 1 := by
                    rw [abs_mul, abs_of_pos hρext0]
                    have hρ32 : ρ_ext ≤ 1 / 32 := min_le_right _ _
                    nlinarith only [hsin, hv1, hρext0, hρ32, abs_nonneg (v 1)]
                _ ≤ 1 := by norm_num
            dsimp only [φ_a]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
            nlinarith only [h2u, hsum, abs_nonneg (2 * (‖u‖ - 1)), abs_nonneg (Real.sin α_ext + ρ_ext * v 1)]
          have hcos : 1 / 2 ≤ Real.cos φ_a := by
            have hc1 := Real.one_sub_sq_div_two_le_cos (x := φ_a)
            have h2 : φ_a ^ 2 ≤ (1 / 8) ^ 2 := by rw [← sq_abs]; nlinarith only [hφ_bd, abs_nonneg φ_a]
            linarith only [hc1, h2]
          have hsq : ‖φ - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos φ_a := by
            rw [euc2_norm_sq_expand]
            simp only [φ, rotAngle2D, torusAntiE0, torusBaseE0, PiLp.sub_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, mul_zero, mul_neg, mul_one, add_zero, sub_zero]
            linear_combination Real.cos_sq_add_sin_sq φ_a
          change (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2
          linarith only [hcos, hsq, sq_nonneg ‖θ - torusBaseE0‖]
        rw [hS2'_torMap θ φ wv hθ1 hφ1 hwv1.le]
        cases hf : i₂.1.2
        · rw [hS2_torEq j₀, hej]
          let wv' : ClosedD2 := ⟨-wv, mem_closedBall_zero_iff.mpr (by rw [norm_neg]; exact hwv1.le)⟩
          have hwv'1 : ‖wv'.1‖ = 1 := by dsimp [wv']; rw [norm_neg]; exact hwv1
          have hq' : (⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩, ⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩) ∈ torusPunctured2D := by
            change (1 / 16 : ℝ) ≤ ‖φ - torusBaseE0‖ ^ 2 + ‖θ - torusBaseE0‖ ^ 2
            change (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 at hq_pt; linarith only [hq_pt]
          refine ⟨(p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap φ θ wv'.1)).1,
            (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap φ θ wv'.1)).2,
            p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq' wv', ?_, rfl⟩
          dsimp only [p1bStep3_oaiTorusPinchedMapSigned]
          rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hφ1 hθ1 hwv'1.le]
          simp only [p1bStep3_normalSign, one_mul, Complex.eta]
          rw [norm_smul, Real.norm_of_nonneg hρtor_pos.le, LinearIsometryEquiv.norm_map, hwv'1, mul_one]
        · rw [hS2_torEq j₀, hej]
          refine ⟨(p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap θ φ wv)).1,
            (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap θ φ wv)).2,
            p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq_pt ⟨wv, mem_closedBall_zero_iff.mpr hwv1.le⟩, ?_, rfl⟩
          dsimp only [p1bStep3_oaiTorusPinchedMapSigned]
          rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hθ1 hφ1 hwv1.le]
          simp only [p1bStep3_normalSign, one_mul, Complex.eta]
          rw [norm_smul, Real.norm_of_nonneg hρtor_pos.le, LinearIsometryEquiv.norm_map, hwv1, mul_one]
      obtain ⟨t, wc, ht, hwc_norm, htor_eq⟩ := hS2_eq
      rw [htor_eq] at hEq
      have hs1 := htube2_sub ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht),
        mem_ball_zero_iff.mpr (by rw [hwc_norm]; dsimp [ρ_tor]; linarith)⟩
      have hs2 := htube2_sub ⟨hsurf2_sub hs, mem_ball_self hρt0_pos⟩
      have h1 := T6.injective hs1.2 hs2.2 hEq
      have h2 := e_r2.injOn hs1.1 hs2.1 (by rw [congrFun he_eq2, congrFun he_eq2]; exact h1)
      have hw0 : wc = 0 := congrArg Prod.snd h2
      rw [hw0, norm_zero] at hwc_norm; linarith
  have hZcore_rot_disj : ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
      {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 3)
      (hρs : ρ_ext ≤ |Real.sin β| / 8),
      have hρ32 : ρ_ext ≤ 1 / 32 := min_le_right _ _
      Disjoint ((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).1.carrier Z_core := by
    intro c hc0 hc β hβ0 hβ hρs hρ32
    refine Disjoint.union_right (hGA_rot_avoid hc0 hc hβ0 hβ hρext0 hρs) ?_
    -- `((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot ...).1.carrier` avoids `T6.Φ '' r₂.surface.image`!
    rw [Set.disjoint_left]; intro y hy ⟨_, ⟨s, hs, rfl⟩, hEq_s⟩
    have hy_cut : y ∈ (G_A.shrinkOuterCollar hc0 hc).1.carrier := by
      rcases hy with hb | hc'
      · exact Or.inl ((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).2.1 hb
      · exact Or.inr ((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).2.2.1 hc'
    have hy_GA : y ∈ G_A.carrier := by
      rcases hy_cut with hb | hc'
      · exact Or.inl ((G_A.shrinkOuterCollar hc0 hc).2.1 hb).1
      · exact Or.inr ((G_A.shrinkOuterCollar hc0 hc).2.2.1 ▸ hc')
    have hy_not_bdy : y ∉ Set.range (S₂'.toThickened.basisA j').map := by
      rcases hy_cut with hb | hc'
      · exact ((G_A.shrinkOuterCollar hc0 hc).2.1 hb).2
      · rw [(G_A.shrinkOuterCollar hc0 hc).2.2.1] at hc'
        exact fun hbd => Set.disjoint_left.mp hGA_caps_disj_S2 hc' (S₂'.toThickened.basisA_subset j' hbd)
    have hy_case : y ∈ T6.Φ '' K_bd ∨ ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = T6.Φ ((dec.h₂ i₁ i₂d).attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p)))) := by
      rcases hy_GA with hb | hc'
      · exact hGA_body y hb
      · exact Or.inl (hGA_caps hc')
    rcases hy_case with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · have hzx := T6.injective (hWcl_W (hKbd_sub hz).2) (hr₂_W ⟨s, hs, rfl⟩) hEq_s.symm
      exact Set.disjoint_left.mp (hUc0_disj i₂d) (hKbd_sub hz).1 (r₂.body (hzx ▸ ⟨s, hs, rfl⟩))
    · obtain ⟨heq, ht, _, _, ht0, hpos, hneg, _⟩ := hExtCol_props false p hge
      dsimp only at heq ht ht0 hpos hneg
      have hs1 := htube2_sub ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩
      have hs2 := htube2_sub ⟨hsurf2_sub hs, mem_ball_self hρt0_pos⟩
      have h1 := T6.injective (heq.symm ▸ hs1.2) hs2.2 hEq_s.symm
      rw [heq] at h1
      have h2 := e_r2.injOn hs1.1 hs2.1 (by rw [congrFun he_eq2, congrFun he_eq2]; exact h1)
      have hw0 : (i₂d.1.2.outletCoordinates _).2 = 0 := congrArg Prod.snd h2
      cases hf : i₂d.1.2
      · have := hpos hf; rw [hw0] at this; simp at this
      · have := hneg hf; rw [hw0] at this; simp at this
  -- Run `p1bStep3A_exterior_TMinus_coreAvoid` (`a = 2`, height 3)!
  let V_amb : Set M := (T6.Φ '' T6.W) \ (G_A.capsCarrier ∪ R3_in)
  have hVamb_o : IsOpen V_amb :=
    T6.openV.sdiff ((SmoothModelGrope4D.isCompact_capsCarrier G_A).isClosed.union hR3in_cl)
  have hVamb_tor : S₂'.torusMap j' '' modelPuncturedTorus4D ⊆ V_amb := fun y hy => by
    have hS : y ∈ S₂'.toThickened.thickening := by rw [S₂'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j', hy⟩)
    refine ⟨hS2_W (hS2'_thick ▸ hS), ?_⟩
    rintro (hGA | hR3)
    · exact Set.disjoint_left.mp hGA_caps_disj_S2 hGA hS
    · exact Set.disjoint_left.mp hR3in_disj_tor hR3 hy
  obtain ⟨ε_ext, δ_B', b_ext, T_ext, D_ext, hε0, _, hε8, hδB'0, hδB'4, hεΛ,
      hText_body_sub, hText_caps_sub, hText_open_sub, hText_body_Z, hText_caps_Z,
      hText_disj_S2, hText_disj_SB, hText_inter_D, hDext_injOn, hDext_sub, hDext_Z, _,
      hDext_formula, hDext_hits⟩ :=
    p1bStep3A_exterior_TMinus_coreAvoid (a := 2) S₂' j' G_A S_B
      hδA0 hδA8 hΛc0 hΛc2 hδB0 hδB8 hΛc0 hΛc2 hGA_col hSB_col
      hGA_inter_S2 hSB_inter_S2 hGA_disj_SB hGA_openCaps_disj
      (ε_max := 1 / 8) (by norm_num) hαext0 le_rfl hρext0 (min_le_left _ _)
      V_amb hVamb_o hVamb_tor (hW_obs.mono_left sdiff_subset)
      (Set.disjoint_left.mpr fun _ h ho => h.2 (Or.inl (SmoothModelGrope4D.openCapsCarrier_subset_capsCarrier G_A ho)))
      K_ext hKext_cl hS2'_tor_nK Z_core hZcore_cl hZcore_disj_proj hZcore_rot_disj
  -- Step 8: Delegate Steps 8–10 to `routeB_body5Clear_finish_dualSpheres`!
  let K_avoid : Set M := K_ext ∪ Z_core
  have hKavoid_cl : IsClosed K_avoid := hKext_cl.union hZcore_cl
  have hText_car_clean : T_ext.carrier ⊆ (T6.Φ '' T6.W) \ (K_avoid ∪ S₂'.toThickened.thickening ∪ T6.Φ '' r₃.surface.image) := by
    rintro y (hb | hc)
    · have hW : y ∈ T6.Φ '' T6.W := by
        rcases hText_body_sub hb with hGA | ⟨hV, _⟩
        · exact image_mono hWcl_W (hGA_Wcl hGA)
        · exact hV.1
      have hnK : y ∉ K_ext := by
        rcases hText_body_sub hb with hGA | ⟨_, hnot⟩
        · exact Set.disjoint_left.mp hGA_car_nK (Or.inl hGA)
        · exact fun h => hnot (Or.inl (Or.inr h))
      have hnZ : y ∉ Z_core := Set.disjoint_left.mp hText_body_Z hb
      have hnS2 : y ∉ S₂'.toThickened.thickening := Set.disjoint_left.mp hText_disj_S2 hb
      have hnR3 : y ∉ T6.Φ '' r₃.surface.image := fun hr3 => by
        rcases hr3_partition hr3 with (hR3 | hS2) | hSB
        · rcases hText_body_sub hb with hGA | ⟨hV, _⟩
          · exact Set.disjoint_left.mp hGA_car_disj_r3 (Or.inl hGA) hr3
          · exact hV.2 (Or.inr hR3)
        · exact hnS2 hS2
        · exact Set.disjoint_left.mp hText_disj_SB hb (S_B.toThickened.coreSurface_subset_thickening hSB)
      exact ⟨hW, fun h => h.elim (fun h1 => h1.elim (fun h2 => h2.elim hnK hnZ) hnS2) hnR3⟩
    · have hGA := hText_caps_sub hc
      have hW : y ∈ T6.Φ '' T6.W := by
        rcases hGA_caps hGA with ⟨z, hz, rfl⟩; exact ⟨z, hWcl_W (hKbd_sub hz).2, rfl⟩
      exact ⟨hW, fun h => h.elim (fun h1 => h1.elim
        (fun h2 => h2.elim (Set.disjoint_left.mp hGA_car_nK (Or.inr hGA)) (Set.disjoint_left.mp hText_caps_Z hc))
        (Set.disjoint_left.mp hGA_caps_disj_S2 hGA))
        (Set.disjoint_left.mp hGA_car_disj_r3 (Or.inr hGA))⟩
  have hText_U32 : T_ext.carrier \ Set.range b_ext.map ⊆
      (T6.Φ '' T6.W) \ (K_avoid ∪ S₂'.toThickened.thickening ∪ T6.Φ '' r₃.surface.image ∪ Set.range D_ext.disc.framing) := by
    rintro y ⟨hy, hnb⟩
    have hc := hText_car_clean hy
    refine ⟨hc.1, fun hbad => ?_⟩
    rcases hbad with h1 | hD
    · exact hc.2 h1
    · rcases hy with hb | hc'
      · exact hnb (hText_inter_D ▸ ⟨hb, hD⟩)
      · exact (hDext_sub hD).1.2 (Or.inl (hText_caps_sub hc'))
  have hDext_clean : Set.range D_ext.disc.framing ⊆ (T6.Φ '' T6.W) \ (K_avoid ∪ S₂'.toThickened.thickening) := fun y hy => by
    have h1 := hDext_sub hy
    exact ⟨h1.1.1, fun h => h.elim (fun h2 => h2.elim (fun hK => h1.2 (Or.inl (Or.inr hK))) (Set.disjoint_left.mp hDext_Z hy))
      (fun hS => h1.2 (Or.inl (Or.inl hS)))⟩
  have hDext_inj : Function.Injective D_ext.disc.framing := fun p₁ p₂ h => hDext_injOn (mem_univ _) (mem_univ _) h
  have hDext_R3 : ∀ y ∈ Set.range D_ext.disc.framing, y ∈ T6.Φ '' r₃.surface.image → y ∈ S_B.toThickened.coreSurface := fun y hD hw => by
    rcases hr3_partition hw with (hR3 | hS2) | hSB
    · exact ((hDext_sub hD).1.2 (Or.inr hR3)).elim
    · exact ((hDext_sub hD).2 (Or.inl (Or.inl hS2))).elim
    · exact hSB
  have hCore_in : ∀ u : Euc2, 1 - δ_B' < ‖u‖ → ‖u‖ < 1 →
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W) \ K_avoid := fun u hu_lo hu_hi => by
    have hu_loB : 1 - δ_B / 4 ≤ ‖u‖ := by linarith only [hu_lo, hδB'4]
    obtain ⟨hz_pd, _, hcol⟩ := hSB_collar_r3 u hu_loB hu_hi.le
    rw [hcol]
    set z_u : ℂ := (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
        ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [hu_lo, hδB'4, hδB8]),
            inv_mul_cancel₀ (by linarith only [hu_lo, hδB'4, hδB8])])⟩)).val
    have hamp_le2 : 1 + Λ_c * (1 - ‖u‖) ≤ 2 := by nlinarith only [hΛc0, hΛc2, hu_lo, hu_hi, hδB'4, hδB8]
    have h1m_pos : 0 < 1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖)) := by
      have : ρ_tor < 1 / 4 := by dsimp [ρ_tor]; linarith only [hρ_pi, hρ0, Real.two_le_pi]
      nlinarith only [hamp_le2, hρtor_pos, this]
    have hz_norm : ‖z_u‖ = 1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖)) := by
      dsimp only [z_u]; rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
    have hz_gt_far : 1 - ε_far < ‖z_u‖ := by
      rw [hz_norm]; dsimp only [ρ_tor]; nlinarith only [hamp_le2, hρ0, hρ_far_lt]
    have hz_lt1 : ‖z_u‖ < 1 := by rw [hz_norm]; nlinarith only [hρtor_pos, hΛc0, hu_hi]
    have hpt_W : r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) ∈ T6.W :=
      hr₃_W ⟨r₃.surface.sites.planeInclusion z_u, r₃.surface.sites.plane_mem_surface hz_pd, rfl⟩
    refine ⟨⟨_, hpt_W, rfl⟩, fun hbad => ?_⟩
    rcases hbad with hK | hZ
    · have hch := (hr3_band_sub_chart z_u hz_gt_far hz_lt1.le).2.2
      rw [hch, HandleSites.outletChart_base] at hK
      have hwn : ‖((i₂.1.2.signedDistance (1 - ‖z_u‖) : ℝ) : ℂ)‖ ≤ ρ_nK := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have : |i₂.1.2.signedDistance (1 - ‖z_u‖)| = 1 - ‖z_u‖ := by
          cases i₂.1.2 <;> simp [TorusFactor.signedDistance, abs_of_nonneg (by linarith only [hz_lt1] : 0 ≤ 1 - ‖z_u‖)]
        rw [this, hz_norm]; dsimp only [ρ_tor]; nlinarith only [hamp_le2, hρ0, hρ_nK]
      exact (hρnK_sub ⟨(r₂.surface.sites.generatingCircle i₂.1.1.1 i₂.1.2 (radialDirection z_u), _),
        ⟨⟨i₂.1.2.coordinateCircle (radialDirection z_u),
          axes_subset_puncturedTorus (coordinateCircle_axes _ _), rfl⟩, mem_closedBall_zero_iff.mpr hwn⟩, rfl⟩).2 hK
    · have hint : r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) ∈ (dec.h₂ i₁ i₂).interiorSupport := by
        refine ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body ⟨_, r₃.surface.sites.plane_mem_surface hz_pd, rfl⟩), fun hb => ?_⟩
        rw [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at hb
        rcases hb with ⟨w, hw, hEq⟩; rcases attachingCircle_iff.mp hw with ⟨hw1, hw2⟩
        have hpl : r₃.surface.parametrization (r₃.surface.sites.planeInclusion w.1) =
            r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) := by
          have h0 : r₃.surface.chart (r₃.surface.sites.planeInclusion w.1, w.2) = _ := hEq; rwa [hw2] at h0
        have heq_p := r₃.surface.embeddingOn_parametrization.injOn
          (r₃.surface.sites.plane_mem_surface (hr3_band_sub_chart w.1 (by linarith only [hw1, hεfar_pos]) hw1.le).1)
          (r₃.surface.sites.plane_mem_surface hz_pd) hpl
        have heq_z := r₃.surface.sites.diffeoOn_planeInclusion.injOn
          (r₃.surface.sites.puncturedDisk_subset_chart (hr3_band_sub_chart w.1 (by linarith only [hw1, hεfar_pos]) hw1.le).1)
          (r₃.surface.sites.puncturedDisk_subset_chart hz_pd) heq_p
        rw [← heq_z, hw1] at hz_lt1; exact lt_irrefl _ hz_lt1
      rcases hZ with ⟨x, hx, hEq⟩ | ⟨x, hx, hEq⟩
      · have hzx := T6.injective (hh2d_W (fplusTowerBody_subset_support _ hx)) hpt_W hEq
        exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hi₂_ne.symm) hint
          (hzx ▸ fplusTowerBody_subset_support _ hx)
      · have hzx := T6.injective (hr₂_W hx) hpt_W hEq
        exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) hint (hzx ▸ r₂.body hx)
  have hOff_core : ∀ (u_p v_p : Euc2), 1 - δ_B' < ‖u_p‖ → ‖u_p‖ < 1 → ‖v_p‖ ≤ 1 → v_p ≠ 0 →
      S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) ∉ T6.Φ '' r₃.surface.image := by
    rintro u_p v_p hup_lo hup_hi hvp_le hvp_ne ⟨_, ⟨s, hs, rfl⟩, hEq_s⟩
    let p_in : StandardHandle := (⟨u_p, mem_closedBall_zero_iff.mpr hup_hi.le⟩, ⟨v_p, mem_closedBall_zero_iff.mpr hvp_le⟩)
    have hraw := hSB_col_raw p_in (by dsimp [p_in, δ_B] at *; linarith only [hup_lo, hδB'4])
    change S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) = _ at hraw
    rw [hraw] at hEq_s
    set z_tw := TW_n (handleToEuc4 p_in)
    set w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s z_tw
    have hztw_n : ‖(euc4ToEuc2Prod z_tw).1‖ = ‖u_p‖ := by rw [hTWn_norm]; rfl
    have hztw_v : (euc4ToEuc2Prod z_tw).2 = v_p := by rw [hTWn_snd]; rfl
    have hw2_ne : w_pol.2 ≠ 0 := by
      by_cases hv1 : v_p 1 = 0
      · have hv0 : v_p 0 ≠ 0 := fun h0 => hvp_ne (by ext i; fin_cases i <;> assumption)
        intro h0
        have hre : w_pol.2.re = 0 := congrArg Complex.re h0
        have hre_eq : w_pol.2.re = (ρ_tor / 8) * v_p 0 := by
          dsimp only [w_pol]
          rw [p1bStep3A_extPolarCollarMap_eq_outer hηc0 hδc0 hδc_η hδc8 (by rw [hztw_n]; dsimp [δ_B] at *; linarith only [hup_lo, hδB'4, hηB_le])]
          rw [hztw_v]
        rw [hre_eq] at hre; exact mul_ne_zero (by positivity) hv0 hre
      · intro h0
        have him : w_pol.2.im = 0 := congrArg Complex.im h0
        have hiff := p1bStep3A_extPolarCollarMap_im_eq_zero_iff hηc0 hδc0 hρtor_pos hΛc0 hΛc2 hsgn_s
          (z := z_tw) (by rw [hztw_n]; linarith only [hup_lo, hδB'4, hδB8])
          (by rw [hztw_v]; exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_p 1).trans hvp_le).trans (by norm_num))
        exact hv1 (hztw_v ▸ hiff.mp him)
    have hprop := routeB_extPolarCollarMap_outlet_props hηc0 (by linarith only [hηc_4]) hδc0 hδc_η hρtor_pos hρtor_le
      hΛc0 hΛc2 hsgn_s i₂.1.2 (by rw [hztw_n]; dsimp [δ_B, δ_c] at *; linarith only [hup_lo, hδB'4, hηB_le, hδc_η])
      (by rw [hztw_n]; exact hup_hi.le) (by rw [hztw_v]; exact hvp_le)
    have hw1_pd : w_pol.1 ∈ r₃.surface.sites.puncturedDisk :=
      (hr3_band_sub_chart w_pol.1 (by dsimp [ρ_tor] at *; linarith only [hprop.2.2.2.2.2.1, hηc_4, hηc_η3, hεfar_η3, hρ_far_lt, hρ0, hηc_egs, hεfar_gs, hηc_tube2, hεfar_t2, hεfar_4]) hprop.2.2.2.2.1).1
    have hw2_lt : ‖w_pol.2‖ < ρ_tube3 := by
      dsimp [ρ_tor] at *; linarith only [hprop.2.2.2.2.2.2.1, hρ_tube3, hρ0]
    have hs1 := htube3_sub ⟨hsurf3_sub (r₃.surface.sites.plane_mem_surface hw1_pd), mem_ball_zero_iff.mpr hw2_lt⟩
    have hs2 := htube3_sub ⟨hsurf3_sub hs, mem_ball_self hρt3_pos⟩
    have h1 := T6.injective hs1.2 hs2.2 hEq_s.symm
    have h2 := e_r3.injOn hs1.1 hs2.1 (by rw [congrFun he_eq3, congrFun he_eq3]; exact h1)
    exact hw2_ne (congrArg Prod.snd h2)
  have hK_eq : K_avoid = K_ext ∪ T6.Φ '' fplusTowerBody (dec.h₂ i₁ i₂d) ∪ T6.Φ '' r₂.surface.image := by
    dsimp only [K_avoid, Z_core]; rw [union_assoc]
  rw [← hK_eq]
  exact routeB_body5Clear_finish_dualSpheres T6 r₃.surface hr₃_W hW_obs hKavoid_cl S₂' j' S_B
    hε0 hαext0 hρext0 (min_le_right _ _) hΛc0 hδB0 hδB'0 hδB'4 hδB8 hεΛ hlam0 hlam1
    T_ext D_ext hText_car_clean hText_U32 hDext_inj hDext_clean hDext_R3 hDext_formula hDext_hits
    hSB_collar_r3 huInv_open hCore_in hOff_core N

end Body5ClearDualFactory

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3A_routeB_body5Clear_stage3_dualSpheres
