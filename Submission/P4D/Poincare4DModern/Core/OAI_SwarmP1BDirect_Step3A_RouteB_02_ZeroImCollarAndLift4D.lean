import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage0Prep4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_GropeCollar4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_ExteriorHit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Corrected Route B Module 02: Zero-Im Collar Bridge & Inductive Lift

Provides the exact `w.im = 0 ↔ v₁ = 0` collar standardization bridge and zero-imaginary-part
OAI tower → `SmoothModelGrope4D` lifting engine shared across Phases 1, 2, and 3:
1. **`p1bStep3A_extPolarCollarMap`**: explicit closed-form `C^∞` transition map from
   `p1bStep3_polarCollarMap η ρ sgn` (`‖u‖ ≤ 1 - δ / 2`) to `extBasisModel4D side ∘ collarLinMap Λ`
   (`1 - δ / 4 ≤ ‖u‖ ≤ 1`) with `cos² + sin² = 1` positive Jacobian determinant, `StrictAntiOn`
   global injectivity along constant-`w.im` slices, and exact `w.im = 0 ↔ v₁ = 0` equivalence!
2. **`p1bStep3A_oaiStage_stdCollar_zeroIm`**: upgrades any `p1bStep3_oaiStage_to_smoothModelSurface`
   child stage attached along `S_par.torusMap j` via `SmoothModelSurfaceStage4D.replaceOuterBase`,
   matching `S_par.torusMap j ∘ extBasisModel4D side ∘ collarLinMap Λ` on `1 - δ / 4 ≤ ‖u‖ ≤ 1`
   while proving that EVERY nonzero-shift `subStage α ρ` (`α ≠ 0`, `ρ ≤ |sin α| / 8`) is 100%
   disjoint from `Φ '' r.surface.image` and every child attaching collar!
3. **`p1bStep3A_extBasis_zero_on_oaiSurface`**: proves that `extLinkingAnnulus4D` meridian hits
   `S_par.torusMap j (extBasisModel4D side (collarLinMap Λ (u, 0)))` land **identically** on the
   actual OAI surface `Φ '' r_ch.surface.image` (inside its punctured-disk plane region), with exact
   4D transversality!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Closed-Form `w.im = 0 ↔ v₁ = 0` Collar Transition (`p1bStep3A_extPolarCollarMap`) -/

section ExtPolarCollarMap

/-- Smooth monotone cutoff `χ₂(δ, r)` equal to `0` on `r ≤ 1 - δ / 2` and `1` on `r ≥ 1 - δ / 4`. -/
def p1bStep3A_extChi (δ r : ℝ) : ℝ :=
  Real.smoothTransition ((4 / δ) * (r - (1 - δ / 2)))

lemma p1bStep3A_extChi_contDiff (δ : ℝ) : ContDiff ℝ ∞ (p1bStep3A_extChi δ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

lemma p1bStep3A_extChi_mem_Icc (δ r : ℝ) : p1bStep3A_extChi δ r ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma p1bStep3A_extChi_zero {δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ 1 - δ / 2) :
    p1bStep3A_extChi δ r = 0 :=
  Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))

lemma p1bStep3A_extChi_one {δ r : ℝ} (hδ : 0 < δ) (hr : 1 - δ / 4 ≤ r) :
    p1bStep3A_extChi δ r = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have h1 : δ / 4 ≤ r - (1 - δ / 2) := by linarith
    have h2 : (4 / δ) * (δ / 4) ≤ (4 / δ) * (r - (1 - δ / 2)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (4 / δ) * (δ / 4) = 1 := by field_simp [hδ.ne']
    linarith)

lemma p1bStep3A_extChi_mono {δ : ℝ} (hδ : 0 < δ) : Monotone (p1bStep3A_extChi δ) := by
  intro r₁ r₂ hle
  exact Real.smoothTransition.monotone
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

lemma p1bStep3A_extChi_deriv_nonneg {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    0 ≤ deriv (p1bStep3A_extChi δ) r :=
  (p1bStep3A_extChi_mono hδ).deriv_nonneg

lemma p1bStep3A_extChi_deriv_zero_of_ge {δ r : ℝ} (hδ : 0 < δ) (hr : 1 - δ / 4 < r) :
    deriv (p1bStep3A_extChi δ) r = 0 := by
  have hev : p1bStep3A_extChi δ =ᶠ[𝓝 r] fun _ => 1 :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun s hs => p1bStep3A_extChi_one hδ hs.le
  rw [hev.deriv_eq, deriv_const]

/-- Radial amplitude factor `a(δ, Λ, r) = 1 + χ₂(δ, r) * Λ * (1 - r)`. -/
def p1bStep3A_extAmp (δ Λ r : ℝ) : ℝ :=
  1 + p1bStep3A_extChi δ r * Λ * (1 - r)

/-- Outer 2D radial-normal transition `(r, v₁) ↦ (R(r, v₁), W_im(r, v₁))` for `r ≥ 1 - δ`
(where `p1bStep3_collarChi η r = 1`), matching `p1bStep3_radNorm2D η ρ sgn` on `r ≤ 1 - δ / 2`
and `extBasisModel4D side ∘ collarLinMap Λ` on `r ≥ 1 - δ / 4`! -/
def p1bStep3A_extRadNorm2D (δ ρ Λ sgn r v₁ : ℝ) : ℝ × ℝ :=
  ((1 - p1bStep3A_extChi δ r) * r + p1bStep3A_extChi δ r -
      ρ * p1bStep3A_extAmp δ Λ r * Real.cos (v₁ / 8),
   sgn * (ρ * p1bStep3A_extAmp δ Λ r * Real.sin (v₁ / 8)))

private lemma p1bStep3A_cos_eighth_ge {v : ℝ} (hv : |v| ≤ 3 / 2) : 7 / 8 ≤ Real.cos (v / 8) := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := v / 8)
  have hv2 : v ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [← sq_abs v]; nlinarith [abs_nonneg v]
  nlinarith

private lemma p1bStep3A_sin_eighth_eq_zero_iff {v : ℝ} (hv : |v| ≤ 3 / 2) :
    Real.sin (v / 8) = 0 ↔ v = 0 := by
  constructor
  · intro h
    have habs : |v / 8| < Real.pi := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith [Real.two_le_pi]
    have hsin := Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [(abs_lt.mp habs).1]) (abs_lt.mp habs).2
    have hv8 : v / 8 = 0 := hsin.mp h
    linarith
  · rintro rfl; simp

private lemma p1bStep3A_sin_eighth_inj {v₁ v₂ : ℝ} (h1 : |v₁| ≤ 3 / 2) (h2 : |v₂| ≤ 3 / 2)
    (heq : Real.sin (v₁ / 8) = Real.sin (v₂ / 8)) : v₁ = v₂ := by
  have hlt1 : |v₁ / 8| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [Real.two_le_pi]
  have hlt2 : |v₂ / 8| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [Real.two_le_pi]
  have hmem1 : v₁ / 8 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [(abs_lt.mp hlt1).1], by linarith [(abs_lt.mp hlt1).2]⟩
  have hmem2 : v₂ / 8 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [(abs_lt.mp hlt2).1], by linarith [(abs_lt.mp hlt2).2]⟩
  have h := Real.strictMonoOn_sin.injOn hmem1 hmem2 heq
  linarith

lemma p1bStep3A_extRadNorm2D_eq_polar {η δ ρ Λ sgn r v₁ : ℝ}
    (hη0 : 0 < η) (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8)
    (hr_lo : 1 - δ ≤ r) (hr_hi : r ≤ 1 - δ / 2) :
    p1bStep3A_extRadNorm2D δ ρ Λ sgn r v₁ = p1bStep3_radNorm2D η ρ sgn r v₁ := by
  have hchi1 : p1bStep3_collarChi η r = 1 := p1bStep3_collarChi_one hη0 (by linarith)
  have hchi2 : p1bStep3A_extChi δ r = 0 := p1bStep3A_extChi_zero hδ0 hr_hi
  unfold p1bStep3A_extRadNorm2D p1bStep3A_extAmp p1bStep3_radNorm2D
  rw [hchi1, hchi2]
  simp only [sub_zero, one_mul, add_zero, zero_mul, sub_self, mul_one, zero_add]

lemma p1bStep3A_extRadNorm2D_eq_ext {δ ρ Λ sgn r v₁ : ℝ}
    (hδ0 : 0 < δ) (hr_lo : 1 - δ / 4 ≤ r) :
    p1bStep3A_extRadNorm2D δ ρ Λ sgn r v₁ =
      (1 - ρ * (1 + Λ * (1 - r)) * Real.cos (v₁ / 8),
       sgn * (ρ * (1 + Λ * (1 - r)) * Real.sin (v₁ / 8))) := by
  have hchi2 : p1bStep3A_extChi δ r = 1 := p1bStep3A_extChi_one hδ0 hr_lo
  unfold p1bStep3A_extRadNorm2D p1bStep3A_extAmp
  rw [hchi2]
  simp only [sub_self, zero_mul, zero_add, one_mul]

lemma p1bStep3A_extRadNorm2D_amp_pos {δ Λ r : ℝ} (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2)
    (hr_hi : r ≤ 1 + 1 / 2) : 1 / 2 ≤ p1bStep3A_extAmp δ Λ r := by
  have hc := p1bStep3A_extChi_mem_Icc δ r
  unfold p1bStep3A_extAmp
  by_cases h1 : r ≤ 1
  · have hnn : 0 ≤ p1bStep3A_extChi δ r * Λ * (1 - r) :=
      mul_nonneg (mul_nonneg hc.1 hΛ0.le) (by linarith)
    linarith
  · have hχΛ : p1bStep3A_extChi δ r * Λ ≤ 1 / 2 := by nlinarith [hc.1, hc.2, hΛ0, hΛ2]
    have hprod : -(1 / 2 : ℝ) * (r - 1) ≤ p1bStep3A_extChi δ r * Λ * (1 - r) := by
      nlinarith [hc.1, hΛ0, hχΛ, h1]
    linarith

set_option maxHeartbeats 800000 in
/-- Core 2D diffeomorphism + `StrictAntiOn` global injectivity theorem for `p1bStep3A_extRadNorm2D`
using the `cos² + sin² = 1` determinant identity and strict monotonicity of `1 - R` along fixed `W_im`! -/
lemma p1bStep3A_extRadNorm2D_props {δ ρ Λ sgn : ℝ}
    (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hρ0 : 0 < ρ) (hρ16 : ρ ≤ 1 / 16)
    (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) (hsgn : |sgn| = 1) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => p1bStep3A_extRadNorm2D δ ρ Λ sgn p.1 p.2) ∧
    (∀ r v₁ : ℝ, 1 - δ ≤ r → r ≤ 1 + 1 / 4 → |v₁| ≤ 3 / 2 →
      Function.Bijective (fderiv ℝ (fun p : ℝ × ℝ => p1bStep3A_extRadNorm2D δ ρ Λ sgn p.1 p.2) (r, v₁))) ∧
    (∀ r₁ r₂ v₁ v₂ : ℝ, 1 - δ ≤ r₁ → r₁ ≤ 1 → 1 - δ ≤ r₂ → r₂ ≤ 1 →
      |v₁| ≤ 3 / 2 → |v₂| ≤ 3 / 2 →
      p1bStep3A_extRadNorm2D δ ρ Λ sgn r₁ v₁ = p1bStep3A_extRadNorm2D δ ρ Λ sgn r₂ v₂ →
      r₁ = r₂ ∧ v₁ = v₂) := by
  have hsgn_ne : sgn ≠ 0 := by intro h; rw [h, abs_zero] at hsgn; norm_num at hsgn
  have hF_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p1bStep3A_extRadNorm2D δ ρ Λ sgn p.1 p.2) := by
    have hchi : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p1bStep3A_extChi δ p.1) :=
      (p1bStep3A_extChi_contDiff δ).comp contDiff_fst
    have hamp : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p1bStep3A_extAmp δ Λ p.1) :=
      contDiff_const.add ((hchi.mul contDiff_const).mul (contDiff_const.sub contDiff_fst))
    have hcos : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos (p.2 / 8)) :=
      Real.contDiff_cos.comp (contDiff_snd.div_const 8)
    have hsin : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.sin (p.2 / 8)) :=
      Real.contDiff_sin.comp (contDiff_snd.div_const 8)
    exact ((((contDiff_const.sub hchi).mul contDiff_fst).add hchi).sub
      ((contDiff_const.mul hamp).mul hcos)).prodMk
      (contDiff_const.mul ((contDiff_const.mul hamp).mul hsin))
  refine ⟨hF_cd, ?_, ?_⟩
  · -- Part 1: Bijective `fderiv` via `cos² + sin² = 1`!
    intro r v₁ hr_lo hr_hi hv₁
    set χ := p1bStep3A_extChi δ r
    set χ' := deriv (p1bStep3A_extChi δ) r
    set amp := p1bStep3A_extAmp δ Λ r
    set c := Real.cos (v₁ / 8)
    set s := Real.sin (v₁ / 8)
    have hχ_Icc := p1bStep3A_extChi_mem_Icc δ r
    have hχ'_nn : 0 ≤ χ' := p1bStep3A_extChi_deriv_nonneg hδ0 r
    have hamp_pos : 1 / 2 ≤ amp := p1bStep3A_extRadNorm2D_amp_pos hΛ0 hΛ2 (by linarith)
    have hc_ge : 7 / 8 ≤ c := p1bStep3A_cos_eighth_ge hv₁
    have hcd_chi : DifferentiableAt ℝ (p1bStep3A_extChi δ) r :=
      (p1bStep3A_extChi_contDiff δ).differentiable (by simp) r
    have hchi_hd : HasFDerivAt (fun p : ℝ × ℝ => p1bStep3A_extChi δ p.1)
        (χ' • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, v₁) :=
      hcd_chi.hasDerivAt.comp_hasFDerivAt (h₂ := p1bStep3A_extChi δ) (r, v₁) (hasFDerivAt_fst (p := (r, v₁)))
    have hamp_hd : HasFDerivAt (fun p : ℝ × ℝ => p1bStep3A_extAmp δ Λ p.1)
        ((Λ * (χ' * (1 - r) - χ)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, v₁) := by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => p1bStep3A_extChi δ p.1 * Λ)
          ((χ' * Λ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, v₁) := by
        simpa [mul_comm, smul_smul] using hchi_hd.mul_const Λ
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => 1 - p.1) ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, v₁) := by
        refine ((hasFDerivAt_const (1 : ℝ) (r, v₁)).sub
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r, v₁)))).congr_fderiv ?_
        apply ContinuousLinearMap.ext; rintro ⟨dr, dv⟩; simp
      have hprod := (hasFDerivAt_const (1 : ℝ) (r, v₁)).add (h1.mul h2)
      refine hprod.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨dr, dv⟩; simp [χ, χ']; ring
    have hcos_hd : HasFDerivAt (fun p : ℝ × ℝ => Real.cos (p.2 / 8))
        ((-s / 8) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, v₁) := by
      have h0 := (Real.hasDerivAt_cos (v₁ / 8)).comp v₁ ((hasDerivAt_id v₁).div_const 8)
      have hd0 : HasDerivAt (fun x : ℝ => Real.cos (x / 8)) (-s / 8) v₁ :=
        h0.congr_deriv (by dsimp [s]; ring)
      exact hd0.comp_hasFDerivAt (h₂ := fun x : ℝ => Real.cos (x / 8)) (r, v₁) (hasFDerivAt_snd (p := (r, v₁)))
    have hsin_hd : HasFDerivAt (fun p : ℝ × ℝ => Real.sin (p.2 / 8))
        ((c / 8) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, v₁) := by
      have h0 := (Real.hasDerivAt_sin (v₁ / 8)).comp v₁ ((hasDerivAt_id v₁).div_const 8)
      have hd0 : HasDerivAt (fun x : ℝ => Real.sin (x / 8)) (c / 8) v₁ :=
        h0.congr_deriv (by dsimp [c]; ring)
      exact hd0.comp_hasFDerivAt (h₂ := fun x : ℝ => Real.sin (x / 8)) (r, v₁) (hasFDerivAt_snd (p := (r, v₁)))
    let a11 : ℝ := (1 - χ) + χ' * (1 - r) - ρ * Λ * (χ' * (1 - r) - χ) * c
    let a12 : ℝ := ρ * amp * (s / 8)
    let a21 : ℝ := sgn * (ρ * Λ * (χ' * (1 - r) - χ) * s)
    let a22 : ℝ := sgn * (ρ * amp * (c / 8))
    have hF1 : HasFDerivAt (fun p : ℝ × ℝ => (p1bStep3A_extRadNorm2D δ ρ Λ sgn p.1 p.2).1)
        (a11 • ContinuousLinearMap.fst ℝ ℝ ℝ + a12 • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, v₁) := by
      have hpart1 : HasFDerivAt (fun p : ℝ × ℝ => (1 - p1bStep3A_extChi δ p.1) * p.1 + p1bStep3A_extChi δ p.1)
          (((1 - χ) + χ' * (1 - r)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, v₁) := by
        have h := (((hasFDerivAt_const (1 : ℝ) (r, v₁)).sub hchi_hd).mul (hasFDerivAt_fst (p := (r, v₁)))).add hchi_hd
        refine h.congr_fderiv ?_
        apply ContinuousLinearMap.ext; rintro ⟨dr, dv⟩; simp [χ, χ']; ring
      have hpart2 : HasFDerivAt (fun p : ℝ × ℝ => ρ * p1bStep3A_extAmp δ Λ p.1 * Real.cos (p.2 / 8))
          ((ρ * Λ * (χ' * (1 - r) - χ) * c) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (-(ρ * amp * (s / 8))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, v₁) := by
        have h := (hamp_hd.const_mul ρ).mul hcos_hd
        refine h.congr_fderiv ?_
        apply ContinuousLinearMap.ext; rintro ⟨dr, dv⟩; simp [amp, c, s]; ring
      refine (hpart1.sub hpart2).congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨dr, dv⟩; simp [a11, a12]; ring
    have hF2 : HasFDerivAt (fun p : ℝ × ℝ => (p1bStep3A_extRadNorm2D δ ρ Λ sgn p.1 p.2).2)
        (a21 • ContinuousLinearMap.fst ℝ ℝ ℝ + a22 • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, v₁) := by
      have h := ((hamp_hd.const_mul ρ).mul hsin_hd).const_mul sgn
      refine h.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨dr, dv⟩; simp [a21, a22, amp, c, s]; ring
    have hF_fd := (hF1.prodMk hF2).fderiv
    have hdet_eq : a11 * a22 - a12 * a21 =
        sgn * (ρ * amp / 8) * ((1 - χ) * c + χ * (ρ * Λ) + χ' * (1 - r) * (c - ρ * Λ)) := by
      have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (v₁ / 8)
      dsimp only [a11, a12, a21, a22]
      calc ((1 - χ) + χ' * (1 - r) - ρ * Λ * (χ' * (1 - r) - χ) * c) * (sgn * (ρ * amp * (c / 8))) -
            ρ * amp * (s / 8) * (sgn * (ρ * Λ * (χ' * (1 - r) - χ) * s))
          = sgn * (ρ * amp / 8) *
              ((1 - χ) * c + χ * (ρ * Λ) * (c ^ 2 + s ^ 2) + χ' * (1 - r) * (c - ρ * Λ * (c ^ 2 + s ^ 2))) := by ring
        _ = sgn * (ρ * amp / 8) * ((1 - χ) * c + χ * (ρ * Λ) + χ' * (1 - r) * (c - ρ * Λ)) := by rw [hcs]; ring
    have hfac_pos : 0 < (1 - χ) * c + χ * (ρ * Λ) + χ' * (1 - r) * (c - ρ * Λ) := by
      have hχ'r_nn : 0 ≤ χ' * (1 - r) := by
        by_cases h1 : r ≤ 1
        · exact mul_nonneg hχ'_nn (by linarith)
        · have h0 : χ' = 0 := p1bStep3A_extChi_deriv_zero_of_ge hδ0 (by linarith)
          rw [h0, zero_mul]
      have hcρΛ : 0 ≤ c - ρ * Λ := by nlinarith
      have h3 : 0 ≤ χ' * (1 - r) * (c - ρ * Λ) := mul_nonneg hχ'r_nn hcρΛ
      have h12 : 0 < (1 - χ) * c + χ * (ρ * Λ) := by
        by_cases hχ0 : χ ≤ 1 / 2
        · nlinarith [hχ_Icc.1, hχ_Icc.2, hc_ge, hρ0, hΛ0]
        · nlinarith [hχ_Icc.1, hχ_Icc.2, hc_ge, hρ0, hΛ0]
      linarith
    have hdet_ne : a11 * a22 - a12 * a21 ≠ 0 := by
      rw [hdet_eq]
      exact mul_ne_zero (mul_ne_zero hsgn_ne (by positivity)) hfac_pos.ne'
    have hinj : Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => p1bStep3A_extRadNorm2D δ ρ Λ sgn p.1 p.2) (r, v₁)) := by
      rw [injective_iff_map_eq_zero, hF_fd]
      rintro ⟨dr, dv⟩ hzero
      have h1 : a11 * dr + a12 * dv = 0 := by simpa using congrArg Prod.fst hzero
      have h2 : a21 * dr + a22 * dv = 0 := by simpa using congrArg Prod.snd hzero
      have hdr : (a11 * a22 - a12 * a21) * dr = 0 := by linear_combination a22 * h1 - a12 * h2
      have hdv : (a11 * a22 - a12 * a21) * dv = 0 := by linear_combination -a21 * h1 + a11 * h2
      exact Prod.ext ((mul_eq_zero.mp hdr).resolve_left hdet_ne) ((mul_eq_zero.mp hdv).resolve_left hdet_ne)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  · -- Part 2: Global injectivity on `[1 - δ, 1] × [-3/2, 3/2]` via `StrictAntiOn` along fixed `y = sgn⁻¹ * W_im`!
    intro r₁ r₂ v₁ v₂ hr1_lo hr1_hi hr2_lo hr2_hi hv1 hv2 hEq
    have hR : (p1bStep3A_extRadNorm2D δ ρ Λ sgn r₁ v₁).1 = (p1bStep3A_extRadNorm2D δ ρ Λ sgn r₂ v₂).1 :=
      congrArg Prod.fst hEq
    have hW : (p1bStep3A_extRadNorm2D δ ρ Λ sgn r₁ v₁).2 = (p1bStep3A_extRadNorm2D δ ρ Λ sgn r₂ v₂).2 :=
      congrArg Prod.snd hEq
    set y : ℝ := ρ * p1bStep3A_extAmp δ Λ r₁ * Real.sin (v₁ / 8)
    have hy2 : ρ * p1bStep3A_extAmp δ Λ r₂ * Real.sin (v₂ / 8) = y :=
      (mul_left_cancel₀ hsgn_ne hW).symm
    have hR_eq : ∀ r v, 1 - δ ≤ r → r ≤ 1 → |v| ≤ 3 / 2 →
        ρ * p1bStep3A_extAmp δ Λ r * Real.sin (v / 8) = y →
        1 - (p1bStep3A_extRadNorm2D δ ρ Λ sgn r v).1 =
          (1 - p1bStep3A_extChi δ r) * (1 - r) + Real.sqrt ((ρ * p1bStep3A_extAmp δ Λ r) ^ 2 - y ^ 2) := by
      intro r v _ hr_hi hv hyr
      have hamp_pos : 0 < ρ * p1bStep3A_extAmp δ Λ r := by
        have := p1bStep3A_extRadNorm2D_amp_pos (δ := δ) (r := r) hΛ0 hΛ2 (by linarith); positivity
      have hc_nn : 0 ≤ Real.cos (v / 8) := by linarith [p1bStep3A_cos_eighth_ge hv]
      have hsq : (ρ * p1bStep3A_extAmp δ Λ r) ^ 2 - y ^ 2 = (ρ * p1bStep3A_extAmp δ Λ r * Real.cos (v / 8)) ^ 2 := by
        rw [← hyr]; have hcs := Real.cos_sq_add_sin_sq (v / 8)
        linear_combination -(ρ * p1bStep3A_extAmp δ Λ r) ^ 2 * hcs
      rw [hsq, Real.sqrt_sq (mul_nonneg hamp_pos.le hc_nn)]
      unfold p1bStep3A_extRadNorm2D; ring
    have hr_eq : r₁ = r₂ := by
      by_contra hne
      -- Show `x(r) := (1 - χ₂(r))(1 - r) + √((ρ a(r))² - y²)` is strictly antitone on `[1 - δ, 1]`!
      have hy_bd : |y| ≤ (3 / 16 : ℝ) * ρ * p1bStep3A_extAmp δ Λ r₁ := by
        have hamp1 : 0 < p1bStep3A_extAmp δ Λ r₁ := by
          linarith [p1bStep3A_extRadNorm2D_amp_pos (δ := δ) (r := r₁) hΛ0 hΛ2 (by linarith)]
        have hsin_le : |Real.sin (v₁ / 8)| ≤ 3 / 16 := by
          calc |Real.sin (v₁ / 8)| ≤ |v₁ / 8| := Real.abs_sin_le_abs
            _ = |v₁| / 8 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
            _ ≤ 3 / 16 := by linarith
        dsimp only [y]
        rw [abs_mul, abs_mul, abs_of_pos hρ0, abs_of_pos hamp1]
        have hρa : 0 < ρ * p1bStep3A_extAmp δ Λ r₁ := mul_pos hρ0 hamp1
        nlinarith [hρa, hsin_le]
      have hamp_le1 : ∀ r ∈ Icc (1 - δ) 1, 1 ≤ p1bStep3A_extAmp δ Λ r ∧ p1bStep3A_extAmp δ Λ r ≤ 1 + Λ * δ := by
        intro r hr; unfold p1bStep3A_extAmp
        have hc := p1bStep3A_extChi_mem_Icc δ r
        have hnn : 0 ≤ p1bStep3A_extChi δ r * Λ := mul_nonneg hc.1 hΛ0.le
        have hleΛ : p1bStep3A_extChi δ r * Λ ≤ Λ := by nlinarith [hc.2, hΛ0]
        exact ⟨by nlinarith [hnn, hr.2], by nlinarith [hnn, hleΛ, hr.1, hr.2]⟩
      have hrad_pos : ∀ r ∈ Icc (1 - δ) 1, ((7 / 8 : ℝ) * (ρ * p1bStep3A_extAmp δ Λ r)) ^ 2 ≤
          (ρ * p1bStep3A_extAmp δ Λ r) ^ 2 - y ^ 2 := by
        intro r hr
        have ha1 := hamp_le1 r₁ ⟨hr1_lo, hr1_hi⟩
        have har := hamp_le1 r hr
        have hy_le : |y| ≤ (1 / 4 : ℝ) * (ρ * p1bStep3A_extAmp δ Λ r) := by
          have h1 : Λ * δ ≤ 1 / 16 := by nlinarith [hΛ0, hΛ2, hδ0, hδ8]
          have h2 : (3 / 16 : ℝ) * ρ * p1bStep3A_extAmp δ Λ r₁ ≤ (3 / 16) * ρ * (1 + Λ * δ) := by
            nlinarith [ha1.2, hρ0]
          have h3 : (3 / 16 : ℝ) * ρ * (1 + Λ * δ) ≤ (1 / 4) * ρ := by nlinarith [h1, hρ0]
          have h4 : (1 / 4 : ℝ) * ρ ≤ (1 / 4) * (ρ * p1bStep3A_extAmp δ Λ r) := by nlinarith [har.1, hρ0]
          linarith
        have hy2_le : y ^ 2 ≤ ((1 / 4 : ℝ) * (ρ * p1bStep3A_extAmp δ Λ r)) ^ 2 := by
          rw [← sq_abs y]; nlinarith [abs_nonneg y, hy_le, hρ0, har.1]
        nlinarith [hρ0, har.1]
      let xfun : ℝ → ℝ := fun r =>
        (1 - p1bStep3A_extChi δ r) * (1 - r) + Real.sqrt ((ρ * p1bStep3A_extAmp δ Λ r) ^ 2 - y ^ 2)
      have hx_deriv_neg : ∀ r ∈ Icc (1 - δ) 1, ∃ d : ℝ, d < 0 ∧ HasDerivAt xfun d r := by
        intro r hr
        set χ := p1bStep3A_extChi δ r
        set χ' := deriv (p1bStep3A_extChi δ) r
        set amp := p1bStep3A_extAmp δ Λ r
        have hχ := p1bStep3A_extChi_mem_Icc δ r
        have hχ' := p1bStep3A_extChi_deriv_nonneg hδ0 r
        have har := hamp_le1 r hr
        have hamp_pos' : 0 < amp := by linarith [har.1]
        have hrad_ge := hrad_pos r hr
        have hrad_strict : 0 < (ρ * amp) ^ 2 - y ^ 2 := by
          have : 0 < ((7 / 8 : ℝ) * (ρ * amp)) ^ 2 := by positivity
          linarith
        have hsqrt_ge : (7 / 8 : ℝ) * (ρ * amp) ≤ Real.sqrt ((ρ * amp) ^ 2 - y ^ 2) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ (7 / 8 : ℝ) * (ρ * amp))]
          exact Real.sqrt_le_sqrt hrad_ge
        have hsqrt_pos : 0 < Real.sqrt ((ρ * amp) ^ 2 - y ^ 2) := Real.sqrt_pos.mpr hrad_strict
        have hcd_chi : HasDerivAt (p1bStep3A_extChi δ) χ' r :=
          ((p1bStep3A_extChi_contDiff δ).differentiable (by simp) r).hasDerivAt
        have hamp_d : HasDerivAt (p1bStep3A_extAmp δ Λ) (Λ * (χ' * (1 - r) - χ)) r := by
          have h := (hasDerivAt_const r (1 : ℝ)).add ((hcd_chi.mul_const Λ).mul ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)))
          refine h.congr_deriv ?_; simp [χ, χ']; ring
        have hrad_d : HasDerivAt (fun t => (ρ * p1bStep3A_extAmp δ Λ t) ^ 2 - y ^ 2)
            (2 * (ρ * amp) * (ρ * (Λ * (χ' * (1 - r) - χ)))) r := by
          have h := ((hamp_d.const_mul ρ).pow 2).sub_const (y ^ 2)
          refine h.congr_deriv ?_; dsimp [amp]; ring
        have hsq_d : HasDerivAt (fun t => Real.sqrt ((ρ * p1bStep3A_extAmp δ Λ t) ^ 2 - y ^ 2))
            ((ρ * amp) * (ρ * (Λ * (χ' * (1 - r) - χ))) / Real.sqrt ((ρ * amp) ^ 2 - y ^ 2)) r := by
          have h := (Real.hasDerivAt_sqrt hrad_strict.ne').comp r hrad_d
          refine h.congr_deriv ?_; field_simp [hsqrt_pos.ne']
        have hlin_d : HasDerivAt (fun t => (1 - p1bStep3A_extChi δ t) * (1 - t))
            (-(1 - χ) - χ' * (1 - r)) r := by
          have h := ((hasDerivAt_const r (1 : ℝ)).sub hcd_chi).mul ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r))
          refine h.congr_deriv ?_; simp [χ, χ']; ring
        set q : ℝ := (ρ * amp) / Real.sqrt ((ρ * amp) ^ 2 - y ^ 2)
        have hq_pos : 0 < q := by dsimp [q]; positivity
        have hq_le : q ≤ 8 / 7 := by
          dsimp [q]; rw [div_le_iff₀ hsqrt_pos]; linarith
        have hd_val : (-(1 - χ) - χ' * (1 - r)) +
            (ρ * amp) * (ρ * (Λ * (χ' * (1 - r) - χ))) / Real.sqrt ((ρ * amp) ^ 2 - y ^ 2) =
            -(1 - χ) - (q * ρ * Λ) * χ - (1 - q * ρ * Λ) * (χ' * (1 - r)) := by
          dsimp [q]; field_simp [hsqrt_pos.ne']; ring
        refine ⟨_, ?_, hlin_d.add hsq_d⟩
        rw [hd_val]
        have hρΛ : ρ * Λ ≤ 1 / 32 := by nlinarith [hρ0, hρ16, hΛ0, hΛ2]
        have hqρΛ_lt : q * ρ * Λ < 1 := by
          have h1 : q * (ρ * Λ) ≤ (8 / 7) * (1 / 32) := by nlinarith [hq_pos, hq_le, hρΛ, hρ0, hΛ0]
          linarith
        have h3 : 0 ≤ (1 - q * ρ * Λ) * (χ' * (1 - r)) :=
          mul_nonneg (by linarith) (mul_nonneg hχ' (by linarith [hr.2]))
        have h12 : 0 < (1 - χ) + (q * ρ * Λ) * χ := by
          have hqρΛ_pos : 0 < q * ρ * Λ := by positivity
          by_cases hχhalf : χ ≤ 1 / 2
          · nlinarith [hχ.1, hχ.2, hqρΛ_pos]
          · nlinarith [hχ.1, hχ.2, hqρΛ_pos]
        linarith
      have hx_anti : StrictAntiOn xfun (Icc (1 - δ) 1) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc (1 - δ) 1) ?_ ?_
        · exact fun r hr => (hx_deriv_neg r hr).choose_spec.2.continuousAt.continuousWithinAt
        · intro r hr
          obtain ⟨d, hd_neg, hd⟩ := hx_deriv_neg r (interior_subset hr)
          rwa [hd.deriv]
      have hx_eq : xfun r₁ = xfun r₂ := by
        dsimp only [xfun]
        rw [← hR_eq r₁ v₁ hr1_lo hr1_hi hv1 rfl, ← hR_eq r₂ v₂ hr2_lo hr2_hi hv2 hy2, hR]
      exact hne (hx_anti.injOn ⟨hr1_lo, hr1_hi⟩ ⟨hr2_lo, hr2_hi⟩ hx_eq)
    subst hr_eq
    have hamp_pos : 0 < ρ * p1bStep3A_extAmp δ Λ r₁ := by
      have := p1bStep3A_extRadNorm2D_amp_pos (δ := δ) (r := r₁) hΛ0 hΛ2 (by linarith); positivity
    have hsin_eq : Real.sin (v₁ / 8) = Real.sin (v₂ / 8) :=
      mul_left_cancel₀ hamp_pos.ne' hy2.symm
    exact ⟨rfl, p1bStep3A_sin_eighth_inj hv1 hv2 hsin_eq⟩

/-- Full 4D collar transition map `p1bStep3A_extPolarCollarMap η δ ρ Λ sgn : Euc4 → complexTwoSpace`:
equals `p1bStep3_polarCollarMap η ρ sgn` on `‖u‖ ≤ 1 - δ / 2`, transitions via
`p1bStep3A_extRadNorm2D` on `1 - δ / 2 < ‖u‖`, and matches `extBasisModel4D ∘ collarLinMap Λ`
on `1 - δ / 4 ≤ ‖u‖ ≤ 1`! -/
def p1bStep3A_extPolarCollarMap (η δ ρ Λ sgn : ℝ) (z : Euc4) : complexTwoSpace :=
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  if ‖u‖ ≤ 1 - δ / 2 then
    p1bStep3_polarCollarMap η ρ sgn z
  else
    let rn := p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u‖ (v 1)
    ((rn.1 / ‖u‖) • euc2ToComplex_A9 u, ⟨(ρ / 8) * v 0, rn.2⟩)

lemma p1bStep3A_extPolarCollarMap_eq_polar {η δ ρ Λ sgn : ℝ} {z : Euc4}
    (hu : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ / 2) :
    p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z = p1bStep3_polarCollarMap η ρ sgn z := by
  unfold p1bStep3A_extPolarCollarMap; exact ite_eq_left hu

lemma p1bStep3A_extPolarCollarMap_eq_outer {η δ ρ Λ sgn : ℝ}
    (hη0 : 0 < η) (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (_hδ8 : δ ≤ 1 / 8)
    {z : Euc4} (hu : 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖) :
    let u := (euc4ToEuc2Prod z).1
    let v := (euc4ToEuc2Prod z).2
    let rn := p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u‖ (v 1)
    p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z = ((rn.1 / ‖u‖) • euc2ToComplex_A9 u, ⟨(ρ / 8) * v 0, rn.2⟩) := by
  by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ / 2
  · rw [p1bStep3A_extPolarCollarMap_eq_polar hle]
    have hgt : 1 - η / 2 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
    rw [p1bStep3_polarCollarMap_eq_outer hgt]
    have hEq := p1bStep3A_extRadNorm2D_eq_polar (Λ := Λ) (sgn := sgn) (ρ := ρ)
      (v₁ := (euc4ToEuc2Prod z).2 1) hη0 hδ0 hδ_η hu hle
    simp only [hEq]
  · unfold p1bStep3A_extPolarCollarMap; exact ite_eq_right hle

/-- Exact `w.im = 0 ↔ v₁ = 0` equivalence everywhere on `‖u‖ ≤ 1 + 1/4, |v₁| ≤ 3/2`! -/
lemma p1bStep3A_extPolarCollarMap_im_eq_zero_iff {η δ ρ Λ sgn : ℝ}
    (_hη0 : 0 < η) (_hδ0 : 0 < δ) (hρ0 : 0 < ρ) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) (hsgn : |sgn| = 1)
    {z : Euc4} (hu : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 1 / 4) (hv1 : |(euc4ToEuc2Prod z).2 1| ≤ 3 / 2) :
    (p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z).2.im = 0 ↔ (euc4ToEuc2Prod z).2 1 = 0 := by
  have hsgn_ne : sgn ≠ 0 := by intro h; rw [h, abs_zero] at hsgn; norm_num at hsgn
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  by_cases hle : ‖u‖ ≤ 1 - δ / 2
  · rw [p1bStep3A_extPolarCollarMap_eq_polar hle]
    by_cases hin : ‖u‖ ≤ 1 - η / 2
    · rw [p1bStep3_polarCollarMap_eq_inner hin]
      change sgn * ((ρ / 8) * v 1) = 0 ↔ v 1 = 0
      simp [hsgn_ne, (by positivity : ρ / 8 ≠ 0)]
    · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hin)]
      change sgn * ((1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
        p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8)) = 0 ↔ v 1 = 0
      constructor
      · intro h0
        have h1 := mul_left_cancel₀ hsgn_ne (h0.trans (mul_zero sgn).symm)
        have hc := p1bStep3_collarChi_mem_Icc η ‖u‖
        by_contra hvne
        rcases lt_or_gt_of_ne hvne with hlt | hgt
        · have hsin_neg : Real.sin (v 1 / 8) < 0 :=
            Real.sin_neg_of_neg_of_neg_pi_lt (x := v 1 / 8) (by linarith)
              (by linarith [(abs_le.mp hv1).1, Real.two_le_pi])
          have hsum_neg : (1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
              p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8) < 0 := by
            by_cases hc0 : p1bStep3_collarChi η ‖u‖ = 0
            · rw [hc0]; nlinarith [hρ0, hlt]
            · have hcpos : 0 < p1bStep3_collarChi η ‖u‖ := lt_of_le_of_ne hc.1 (Ne.symm hc0)
              have ht1 : (1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith [hc.2]) (by positivity)) hlt.le
              have ht2 : p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8) < 0 :=
                mul_neg_of_pos_of_neg (mul_pos hcpos hρ0) hsin_neg
              linarith
          linarith
        · have hsin_pos : 0 < Real.sin (v 1 / 8) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_le.mp hv1).2, Real.two_le_pi])
          have hsum_pos : 0 < (1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 +
              p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8) := by
            by_cases hc0 : p1bStep3_collarChi η ‖u‖ = 0
            · rw [hc0]; nlinarith [hρ0, hgt]
            · have hcpos : 0 < p1bStep3_collarChi η ‖u‖ := lt_of_le_of_ne hc.1 (Ne.symm hc0)
              have ht1 : 0 ≤ (1 - p1bStep3_collarChi η ‖u‖) * (ρ / 8) * v 1 :=
                mul_nonneg (mul_nonneg (by linarith [hc.2]) (by positivity)) hgt.le
              have ht2 : 0 < p1bStep3_collarChi η ‖u‖ * ρ * Real.sin (v 1 / 8) :=
                mul_pos (mul_pos hcpos hρ0) hsin_pos
              linarith
          linarith
      · intro hv0; rw [hv0]; simp
  · unfold p1bStep3A_extPolarCollarMap; rw [ite_eq_right hle]
    change sgn * (ρ * p1bStep3A_extAmp δ Λ ‖u‖ * Real.sin (v 1 / 8)) = 0 ↔ v 1 = 0
    have hamp_pos : 0 < ρ * p1bStep3A_extAmp δ Λ ‖u‖ := by
      have := p1bStep3A_extRadNorm2D_amp_pos (δ := δ) (r := ‖u‖) hΛ0 hΛ2 (by linarith); positivity
    constructor
    · intro h0
      have h1 := mul_left_cancel₀ hsgn_ne (h0.trans (mul_zero sgn).symm)
      have h2 := (mul_eq_zero.mp h1).resolve_left hamp_pos.ne'
      exact (p1bStep3A_sin_eighth_eq_zero_iff hv1).mp h2
    · intro hv0; rw [hv0]; simp

/-- Exact agreement on `1 - δ / 4 ≤ ‖u‖ ≤ 1` between `p1bStep3_oaiTorusPinchedMapSigned ∘ extBasisModel4D side ∘ collarLinMap Λ`
and `f.outletCoordinates ∘ p1bStep3A_extPolarCollarMap η δ ρ Λ sgn_ch ∘ TW_n`! -/
lemma p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq
    {η δ ρ Λ sgn_par : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hδ8 : δ ≤ 1 / 8)
    (hρ0 : 0 < ρ) (hρ_le : ρ ≤ 1 / (16 * Real.pi)) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2)
    (_hsgn : |sgn_par| = 1) (side : Bool)
    {z : Euc4} (hu_lo : 1 - δ / 4 ≤ ‖(euc4ToEuc2Prod z).1‖) (hu_hi : ‖(euc4ToEuc2Prod z).1‖ ≤ 1)
    (hv0 : |(euc4ToEuc2Prod z).2 0| ≤ 1) (_hv1 : |(euc4ToEuc2Prod z).2 1| ≤ 1) :
    let lam := 2 * Real.pi * ρ
    let TW := p1bStep3_collarTwistEuc4 η (p1bStep3_pinchBridgeLift lam)
    let f : TorusFactor := if side then .second else .first
    let sgn_ch : ℝ := if side then -sgn_par else sgn_par
    p1bStep3_oaiTorusPinchedMapSigned lam ρ sgn_par (extBasisModel4D side (collarLinMap Λ z)) =
      f.outletCoordinates (p1bStep3A_extPolarCollarMap η δ ρ Λ sgn_ch (TW z)) := by
  intro lam TW f sgn_ch
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  have hu_pos : 0 < ‖u‖ := by linarith
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by
    dsimp [lam]
    have h1 : 2 * Real.pi * ρ ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρ_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  have hρ_lt16 : ρ < 1 / 16 := lt_of_le_of_lt hρ_le (by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.two_le_pi])
  let dir : Euc2 := ‖u‖⁻¹ • u
  have hdir1 : ‖dir‖ = 1 := by
    dsimp [dir]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  let u_pinch : unitCircle :=
    p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨dir, mem_sphere_zero_iff_norm.mpr hdir1⟩)
  let r_cl : ℝ := 1 - Λ * (1 - ‖u‖)
  have hrcl_pos : 0 < r_cl := by dsimp [r_cl]; nlinarith
  have hcl_eq : collarLinMap Λ z = euc2ProdToEuc4 (r_cl • dir, v) := by
    unfold collarLinMap; dsimp only [r_cl, dir, u, v]; rw [smul_smul]
  have hnorm_cl : ‖r_cl • dir‖ = r_cl := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrcl_pos, hdir1, mul_one]
  let amp : ℝ := 1 + Λ * (1 - ‖u‖)
  have hamp_eq : 2 - r_cl = amp := by dsimp [r_cl, amp]; ring
  have hamp_pos : 0 < amp := by dsimp [amp]; nlinarith
  have hamp_le2 : amp ≤ 2 := by dsimp [amp]; nlinarith
  let cross : Euc2 := rotAngle2D (v 0 / 8) torusAntiE0
  have hcross1 : ‖cross‖ = 1 := by dsimp [cross]; rw [norm_rotAngle2D, p1bStep3_norm_torusAntiE0]
  have hrot_cross : p1bStep3_pinchBridgeCircle lam
      (unitCircleEquivBoundaryS1_A9.symm ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩) =
      circleParam ((ρ / 8) * v 0) := by
    have hv0_bd : |(1 / 8 : ℝ) * v 0| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
    have hlam_v0 : |lam * ((1 / 8 : ℝ) * v 0)| < Real.pi / 2 := by
      have h1 : |lam * ((1 / 8 : ℝ) * v 0)| ≤ (1 / 8) * (1 / 4) := by
        rw [abs_mul, abs_of_pos hlam0]
        have hlam8 : lam ≤ 1 / 8 := by
          dsimp [lam]
          have ha : 2 * Real.pi * ρ ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hρ_le (by positivity)
          have hb : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
          linarith
        exact mul_le_mul hlam8 hv0_bd (abs_nonneg _) (by norm_num)
      linarith [Real.two_le_pi]
    apply oaiCircleBridge_A9_bijective.1
    rw [p1bStep3_oaiCircleBridge_apply_pinchBridge]
    have hre_pos : 0 < (circleParam ((ρ / 8) * v 0)).val.re := by
      rw [circleParam_val, Complex.exp_ofReal_mul_I_re]
      refine Real.cos_pos_of_mem_Ioo (abs_lt.mp ?_)
      have harg : 2 * Real.pi * ((ρ / 8) * v 0) = lam * ((1 / 8 : ℝ) * v 0) := by dsimp [lam]; ring
      rw [harg]; exact hlam_v0
    rw [oaiCircleBridge_A9_eq_neg_of_re_pos hre_pos]
    apply unitCircleEquivBoundaryS1_A9.injective
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    apply Subtype.ext; dsimp only [cross]
    rw [show v 0 / 8 = (1 / 8 : ℝ) * v 0 by ring, circlePinchMap_rotAntiE0 lam hv0_bd, rotAngle2D_torusAntiE0]
    have harg : lam * ((1 / 8 : ℝ) * v 0) = 2 * Real.pi * ((ρ / 8) * v 0) := by dsimp [lam]; ring
    rw [harg]
    ext i; fin_cases i
    · change -Real.cos _ = -((circleParam _).val.re); rw [circleParam_val, Complex.exp_ofReal_mul_I_re]
    · change -Real.sin _ = -((circleParam _).val.im); rw [circleParam_val, Complex.exp_ofReal_mul_I_im]
  -- Evaluate `TW z` on `1 - η / 8 ≤ ‖u‖`:
  have hTW_norm : ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖u‖ := by
    obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
    exact (p1bStep3_collarTwistEuc4_props hη0 hη1 hH_cd hH_pos hH_per).2.2.2.1 z
  have hTW_snd : (euc4ToEuc2Prod (TW z)).2 = v := rfl
  have hTW_fst : euc2ToComplex_A9 (euc4ToEuc2Prod (TW z)).1 = (‖u‖ : ℂ) * u_pinch.val := by
    change euc2ToComplex_A9 (euc2ToComplex_A9.symm (p1bStep3_collarTwist η (p1bStep3_pinchBridgeLift lam) (euc2ToComplex_A9 u))) = _
    rw [LinearIsometryEquiv.apply_symm_apply,
      p1bStep3_collarTwist_eq_circle hη0 hη1 (p1bStep3_pinchBridgeCircle_circleParam lam)
        (by rw [LinearIsometryEquiv.norm_map]; linarith),
      LinearIsometryEquiv.norm_map]
    congr 2
    dsimp only [u_pinch]
    congr 1
    apply Subtype.ext
    have hrad : radialDirection (euc2ToComplex_A9 u) = radialDirection (euc2ToComplex_A9 dir) := by
      have hsc : euc2ToComplex_A9 u = ‖u‖ • euc2ToComplex_A9 dir := by
        dsimp [dir]
        simp only [map_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hu_pos.ne', Complex.ofReal_one, one_mul]
      rw [hsc, radialDirection_smul hu_pos]
    rw [hrad, p1bStep3_radialDirection_euc2ToComplex (mem_sphere_zero_iff_norm.mpr hdir1)]
  -- Evaluate RHS (`f.outletCoordinates (extPolarCollarMap (TW z))`):
  have hRHS_ext : p1bStep3A_extPolarCollarMap η δ ρ Λ sgn_ch (TW z) =
      ((1 - ρ * amp * Real.cos (v 1 / 8)) • u_pinch.val,
       ⟨(ρ / 8) * v 0, sgn_ch * (ρ * amp * Real.sin (v 1 / 8))⟩) := by
    rw [p1bStep3A_extPolarCollarMap_eq_outer hη0 hδ0 hδ_η hδ8 (by rw [hTW_norm]; linarith)]
    rw [hTW_norm, hTW_snd, p1bStep3A_extRadNorm2D_eq_ext hδ0 hu_lo]
    refine Prod.ext ?_ rfl
    rw [hTW_fst, Complex.real_smul, Complex.real_smul, ← mul_assoc]
    congr 1
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hu_pos.ne']
  have h1m_pos : 0 < 1 - ρ * amp * Real.cos (v 1 / 8) := by
    have hcos := Real.cos_le_one (v 1 / 8)
    have hρa : ρ * amp ≤ 1 / 8 := by nlinarith [hρ0, hρ_lt16, hamp_pos, hamp_le2]
    have hsub : ρ * amp * Real.cos (v 1 / 8) ≤ ρ * amp :=
      mul_le_of_le_one_right (mul_nonneg hρ0.le hamp_pos.le) hcos
    linarith
  have hnorm_rhs1 : ‖(1 - ρ * amp * Real.cos (v 1 / 8)) • u_pinch.val‖ = 1 - ρ * amp * Real.cos (v 1 / 8) := by
    rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit u_pinch, mul_one]
  have hrad_rhs1 : radialDirection ((1 - ρ * amp * Real.cos (v 1 / 8)) • u_pinch.val) = u_pinch := by
    rw [radialDirection_smul h1m_pos, radialDirection_at u_pinch]
  -- Evaluate LHS (`oaiTorusPinchedMapSigned (extBasisModel4D side (collarLinMap Λ z))`):
  rw [hRHS_ext, hcl_eq]
  cases side
  · -- `side = false` (`f = .first`, `sgn_ch = sgn_par`):
    simp only [extBasisModel4D, euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_cl, Bool.false_eq_true, ↓reduceIte,
      f, sgn_ch]
    rw [smul_smul, inv_mul_cancel₀ hrcl_pos.ne', one_smul, hamp_eq]
    have hv_norm_lt : ‖amp • rotAngle2D (v 1 / 8) torusBaseE0‖ < 2 := by
      rw [norm_smul, Real.norm_of_nonneg hamp_pos.le, norm_rotAngle2D, p1bStep3_norm_torusBaseE0, mul_one]
      dsimp [amp]; nlinarith
    have hinv := torusThickMap_wide_inv_ext hdir1 hcross1 hv_norm_lt
    unfold p1bStep3_oaiTorusPinchedMapSigned p1bStep3_oaiTorusPinchedMap p1bStep3_normalSign
    rw [hinv.2.1, hinv.2.2.1, hinv.2.2.2]
    dsimp only
    rw [dite_eq_left hdir1, dite_eq_left hcross1]
    change ((u_pinch, _), _) = TorusFactor.first.outletCoordinates _
    rw [hrot_cross]
    unfold TorusFactor.outletCoordinates TorusFactor.permute TorusFactor.signedDistance
    dsimp only [id_eq]
    rw [hrad_rhs1, hnorm_rhs1]
    refine Prod.ext rfl ?_
    apply Complex.ext
    · simp [toComplex, euc2ToComplex_A9, rotAngle2D_torusBaseE0]; ring
    · simp [toComplex, euc2ToComplex_A9, rotAngle2D_torusBaseE0]; exact Or.inl (by ring)
  · -- `side = true` (`f = .second`, `sgn_ch = -sgn_par`):
    simp only [extBasisModel4D, euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_cl, ↓reduceIte, f, sgn_ch]
    rw [smul_smul, inv_mul_cancel₀ hrcl_pos.ne', one_smul, hamp_eq]
    have hv_norm_lt : ‖amp • rotAngle2D (v 1 / 8) torusAntiE0‖ < 2 := by
      rw [norm_smul, Real.norm_of_nonneg hamp_pos.le, norm_rotAngle2D, p1bStep3_norm_torusAntiE0, mul_one]
      dsimp [amp]; nlinarith
    have hinv := torusThickMap_wide_inv_ext hcross1 hdir1 hv_norm_lt
    unfold p1bStep3_oaiTorusPinchedMapSigned p1bStep3_oaiTorusPinchedMap p1bStep3_normalSign
    rw [hinv.2.1, hinv.2.2.1, hinv.2.2.2]
    dsimp only
    rw [dite_eq_left hcross1, dite_eq_left hdir1]
    change ((_, u_pinch), _) = TorusFactor.second.outletCoordinates _
    rw [hrot_cross]
    unfold TorusFactor.outletCoordinates TorusFactor.permute TorusFactor.signedDistance
    dsimp only [Prod.swap]
    rw [hrad_rhs1, hnorm_rhs1]
    refine Prod.ext rfl ?_
    apply Complex.ext
    · simp [toComplex, euc2ToComplex_A9, rotAngle2D_torusAntiE0]; ring
    · simp [toComplex, euc2ToComplex_A9, rotAngle2D_torusAntiE0]; exact Or.inl (by ring)

private lemma p1bStep3A_hasFDerivAt_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun w : E => ‖w‖) ((‖x‖⁻¹ : ℝ) • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : HasFDerivAt (fun w : E => @inner ℝ _ _ w w) ((2 : ℝ) • innerSL ℝ x) x := by
    refine ((hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)).congr_fderiv ?_
    ext v; simp [real_inner_comm v x]; ring
  have hpos_i : 0 < @inner ℝ _ _ x x := by rw [real_inner_self_eq_norm_sq]; exact pow_pos hpos 2
  have hsqrt := (Real.hasDerivAt_sqrt hpos_i.ne').comp_hasFDerivAt
    (f := fun w : E => @inner ℝ _ _ w w) x hsq
  have heq_n : (Real.sqrt ∘ fun w : E => @inner ℝ _ _ w w) = fun w : E => ‖w‖ := funext fun w => by
    change Real.sqrt (@inner ℝ _ _ w w) = ‖w‖
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
  rw [heq_n] at hsqrt
  refine hsqrt.congr_fderiv ?_; ext v
  simp only [smul_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq hpos.le, smul_eq_mul]
  field_simp [hpos.ne']

set_option maxHeartbeats 800000 in
/-- Smoothness, bijective derivative, and global injectivity of `p1bStep3A_extPolarCollarMap`
on `{‖u‖ < 1 + 1/4, |v₁| < 3/2}` (and injectivity on `{‖u‖ ≤ 1, |v₁| ≤ 3/2}`)! -/
lemma p1bStep3A_extPolarCollarMap_contDiff_bij_inj {η δ ρ Λ sgn C : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8)
    (hρ0 : 0 < ρ) (hρ_δ : ρ < δ / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) (hsgn : |sgn| = 1)
    (hC_pos : 0 < C) (hC_bd : ∀ r : ℝ, |deriv (p1bStep3_collarChi η) r| ≤ C)
    (hρC : ρ * C ≤ 1 / 4) :
    let U : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 + 1 / 4 ∧ |(euc4ToEuc2Prod z).2 1| < 3 / 2}
    IsOpen U ∧
    ContDiffOn ℝ ∞ (p1bStep3A_extPolarCollarMap η δ ρ Λ sgn) U ∧
    (∀ z ∈ U, Function.Bijective (fderiv ℝ (p1bStep3A_extPolarCollarMap η δ ρ Λ sgn) z)) ∧
    InjOn (p1bStep3A_extPolarCollarMap η δ ρ Λ sgn)
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ |(euc4ToEuc2Prod z).2 1| ≤ 3 / 2} := by
  intro U
  have hδ8 : δ ≤ 1 / 8 := by linarith
  have hρ16 : ρ ≤ 1 / 16 := by linarith
  have hρ_rad : ρ < (1 - η / 2) / 2 := by linarith
  have hsgn_ne : sgn ≠ 0 := by intro h; rw [h, abs_zero] at hsgn; norm_num at hsgn
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
      (isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous))
        continuous_const)
  obtain ⟨hUp_open, hp_cd, hp_bij, hp_inj⟩ :=
    p1bStep3_polarCollarMap_contDiff_bij_inj hη0 (by linarith) hρ0 hsgn hC_pos hC_bd hρC hρ_rad
  obtain ⟨hRN_cd, hRN_bij, hRN_inj⟩ :=
    p1bStep3A_extRadNorm2D_props hδ0 hδ8 hρ0 hρ16 hΛ0 hΛ2 hsgn
  have hrn_pos : ∀ r v₁, 1 - δ ≤ r → r ≤ 1 + 1 / 4 → |v₁| ≤ 3 / 2 →
      0 < (p1bStep3A_extRadNorm2D δ ρ Λ sgn r v₁).1 := by
    intro r v₁ hr_lo hr_hi _
    have hc := p1bStep3A_extChi_mem_Icc δ r
    have hamp : p1bStep3A_extAmp δ Λ r ≤ 2 := by
      unfold p1bStep3A_extAmp
      have hχΛ : p1bStep3A_extChi δ r * Λ ≤ 1 / 2 := by nlinarith [hc.1, hc.2, hΛ0, hΛ2]
      have hnn : 0 ≤ p1bStep3A_extChi δ r * Λ := mul_nonneg hc.1 hΛ0.le
      nlinarith [hχΛ, hnn, hr_lo, hr_hi, hδ8]
    have hcos := Real.cos_le_one (v₁ / 8)
    have hamp_nn : 0 ≤ p1bStep3A_extAmp δ Λ r := by
      linarith [p1bStep3A_extRadNorm2D_amp_pos (δ := δ) (r := r) hΛ0 hΛ2 (by linarith)]
    change 0 < (1 - p1bStep3A_extChi δ r) * r + p1bStep3A_extChi δ r -
      ρ * p1bStep3A_extAmp δ Λ r * Real.cos (v₁ / 8)
    have hbase : 1 - δ ≤ (1 - p1bStep3A_extChi δ r) * r + p1bStep3A_extChi δ r := by
      nlinarith [hc.1, hc.2, hr_lo, hδ8]
    have hρa : ρ * p1bStep3A_extAmp δ Λ r ≤ 1 / 8 := by nlinarith [hρ0, hρ16, hamp, hamp_nn]
    have hsub : ρ * p1bStep3A_extAmp δ Λ r * Real.cos (v₁ / 8) ≤ ρ * p1bStep3A_extAmp δ Λ r :=
      mul_le_of_le_one_right (mul_nonneg hρ0.le hamp_nn) hcos
    linarith [hδ8]
  have hsm_bij : ∀ z ∈ U, ContDiffAt ℝ ∞ (p1bStep3A_extPolarCollarMap η δ ρ Λ sgn) z ∧
      Function.Bijective (fderiv ℝ (p1bStep3A_extPolarCollarMap η δ ρ Λ sgn) z) := by
    intro z hz
    by_cases hin : ‖(euc4ToEuc2Prod z).1‖ < 1 - δ / 2
    · have hopen : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 1 - δ / 2} :=
        isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const
      have hev : p1bStep3A_extPolarCollarMap η δ ρ Λ sgn =ᶠ[𝓝 z] p1bStep3_polarCollarMap η ρ sgn :=
        Filter.eventually_of_mem (hopen.mem_nhds hin) fun q hq => p1bStep3A_extPolarCollarMap_eq_polar hq.le
      have hzUp : z ∈ {q : Euc4 | |(euc4ToEuc2Prod q).2 1| < 3 / 2} := hz.2
      exact ⟨(hp_cd.contDiffAt (hUp_open.mem_nhds hzUp)).congr_of_eventuallyEq hev,
        by rw [hev.fderiv_eq]; exact hp_bij z hzUp⟩
    · have hgt : 1 - δ < ‖(euc4ToEuc2Prod z).1‖ := by linarith [not_lt.mp hin]
      let F2 : ℝ × ℝ → ℝ × ℝ := fun p => p1bStep3A_extRadNorm2D δ ρ Λ sgn p.1 p.2
      let G : Euc4 → complexTwoSpace := fun q =>
        let u := (euc4ToEuc2Prod q).1
        let v := (euc4ToEuc2Prod q).2
        let rn := F2 (‖u‖, v 1)
        ((rn.1 / ‖u‖) • euc2ToComplex_A9 u, ⟨(ρ / 8) * v 0, rn.2⟩)
      have hopen : IsOpen {q : Euc4 | 1 - δ < ‖(euc4ToEuc2Prod q).1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
      have hev : p1bStep3A_extPolarCollarMap η δ ρ Λ sgn =ᶠ[𝓝 z] G :=
        Filter.eventually_of_mem (hopen.mem_nhds hgt) fun q hq =>
          p1bStep3A_extPolarCollarMap_eq_outer hη0 hδ0 hδ_η hδ8 hq.le
      have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      have hu_ne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp hpos.ne'
      have hnorm_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) z :=
        (contDiffAt_norm ℝ hu_ne).comp z euc4FstCLM.contDiff.contDiffAt
      have hv0_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 0) z :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffAt
      have hv1_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 1) z :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffAt
      have hF2_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)) z :=
        hRN_cd.contDiffAt.comp z (hnorm_cd.prodMk hv1_cd)
      have hG_cd : ContDiffAt ℝ ∞ G z := by
        have h1 : ContDiffAt ℝ ∞ (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 /
            ‖(euc4ToEuc2Prod q).1‖) z :=
          (contDiffAt_fst.comp z hF2_cd).div hnorm_cd hpos.ne'
        have h1c : ContDiffAt ℝ ∞ (fun q : Euc4 => (G q).1) z :=
          h1.smul (euc2ToComplex_A9.toContinuousLinearEquiv.contDiff.comp euc4FstCLM.contDiff).contDiffAt
        have h2c : ContDiffAt ℝ ∞ (fun q : Euc4 => (G q).2) z := by
          have hEq2 : (fun q : Euc4 => (G q).2) = fun q =>
              Complex.ofRealCLM ((ρ / 8) * (euc4ToEuc2Prod q).2 0) +
                Complex.ofRealCLM (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).2 * Complex.I := by
            funext q; apply Complex.ext <;> simp [G]
          rw [hEq2]
          exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_const.mul hv0_cd)).add
            ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_snd.comp z hF2_cd)).mul contDiffAt_const)
        exact h1c.prodMk h2c
      refine ⟨hG_cd.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq]
      have hG_diff : DifferentiableAt ℝ G z := hG_cd.differentiableAt (by simp)
      set u₀ := (euc4ToEuc2Prod z).1; set v₀ := (euc4ToEuc2Prod z).2; set r₀ := ‖u₀‖
      have hrn1_pos : 0 < (F2 (r₀, v₀ 1)).1 := hrn_pos r₀ (v₀ 1) hgt.le hz.1.le hz.2.le
      have hF2_bij_z : Function.Bijective (fderiv ℝ F2 (r₀, v₀ 1)) := hRN_bij r₀ (v₀ 1) hgt.le hz.1.le hz.2.le
      have hinj_lin : Function.Injective (fderiv ℝ G z) := by
        rw [injective_iff_map_eq_zero]; intro w hw
        set wu := (euc4ToEuc2Prod w).1; set wv := (euc4ToEuc2Prod w).2
        have hre_hd : HasFDerivAt (fun q : Euc4 => (G q).2.re)
            ((ρ / 8) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)) z := by
          have : (fun q : Euc4 => (G q).2.re) = fun q => (ρ / 8) * (euc4ToEuc2Prod q).2 0 := rfl
          rw [this]; exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).hasFDerivAt.const_mul (ρ / 8)
        have hre_comp : HasFDerivAt (fun q : Euc4 => (G q).2.re)
            ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).comp (fderiv ℝ G z)) z :=
          (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp z hG_diff.hasFDerivAt
        have hwv0 : wv 0 = 0 := by
          have h0 := congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) (hre_hd.unique hre_comp)
          simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, hw, map_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_left (by positivity)
        have hnorm_hd : HasFDerivAt (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖)
            ((r₀⁻¹ • innerSL ℝ u₀).comp euc4FstCLM) z := by
          have hn := p1bStep3A_hasFDerivAt_norm hu_ne
          have hcomp := hn.comp z euc4FstCLM.hasFDerivAt
          refine hcomp.congr_fderiv ?_; ext q; simp [r₀, u₀, innerSL_apply_apply]
        have hpair_hd : HasFDerivAt (fun q : Euc4 => (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1))
            (((r₀⁻¹ • innerSL ℝ u₀).comp euc4FstCLM).prod ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) z :=
          hnorm_hd.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM).hasFDerivAt
        have hF2_comp_hd : HasFDerivAt (fun q : Euc4 => F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1))
            ((fderiv ℝ F2 (r₀, v₀ 1)).comp
              (((r₀⁻¹ • innerSL ℝ u₀).comp euc4FstCLM).prod ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))) z := by
          have hF2_d : HasFDerivAt F2 (fderiv ℝ F2 (r₀, v₀ 1)) (r₀, v₀ 1) :=
            (hRN_cd.differentiable (by simp) (r₀, v₀ 1)).hasFDerivAt
          exact hF2_d.comp z hpair_hd
        have hF2_fst_eq : (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1) =ᶠ[𝓝 z]
            fun q => ‖(G q).1‖ := by
          have hopen2 : IsOpen {q : Euc4 | 1 - δ < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < 1 + 1 / 4 ∧
              |(euc4ToEuc2Prod q).2 1| < 3 / 2} :=
            (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter hU_open
          filter_upwards [hopen2.mem_nhds ⟨hgt, hz⟩] with q hq
          have hpq : 0 < ‖(euc4ToEuc2Prod q).1‖ := by linarith [hq.1]
          have hfq : 0 < (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 :=
            hrn_pos _ _ hq.1.le hq.2.1.le hq.2.2.le
          dsimp only [G]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hfq.le hpq.le),
            LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hpq.ne']
        have hG1_ne : (G z).1 ≠ 0 := by
          rw [← norm_ne_zero_iff, ← hF2_fst_eq.eq_of_nhds]; exact hrn1_pos.ne'
        have hnormG1_hd : HasFDerivAt (fun q : Euc4 => ‖(G q).1‖)
            (((‖(G z).1‖⁻¹ : ℝ) • innerSL ℝ (G z).1).comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (fderiv ℝ G z))) z :=
          (p1bStep3A_hasFDerivAt_norm hG1_ne).comp z
            ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp z hG_diff.hasFDerivAt)
        have hF2_1_hd : HasFDerivAt (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1)
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((fderiv ℝ F2 (r₀, v₀ 1)).comp
              (((r₀⁻¹ • innerSL ℝ u₀).comp euc4FstCLM).prod
                ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)))) z :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hF2_comp_hd
        have hF2_1_zero : ((fderiv ℝ F2 (r₀, v₀ 1)) (@inner ℝ _ _ u₀ wu / r₀, wv 1)).1 = 0 := by
          have h1 := hF2_1_hd.congr_of_eventuallyEq hF2_fst_eq.symm
          have h0 := congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) (h1.unique hnormG1_hd)
          have hfst_w : euc4FstCLM w = wu := rfl
          have hsnd_w : euc4SndCLM w = wv := rfl
          simpa [u₀, r₀, wu, wv, hw, hfst_w, hsnd_w, innerSL_apply_apply, div_eq_inv_mul] using h0
        have hF2_2_zero : ((fderiv ℝ F2 (r₀, v₀ 1)) (@inner ℝ _ _ u₀ wu / r₀, wv 1)).2 = 0 := by
          have h1 : HasFDerivAt (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).2) _ z :=
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hF2_comp_hd
          have h2 : HasFDerivAt (fun q : Euc4 => (G q).2.im)
              ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).comp (fderiv ℝ G z)) z :=
            (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp z hG_diff.hasFDerivAt
          have h0 := congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) (h1.unique h2)
          have hfst_w : euc4FstCLM w = wu := rfl
          have hsnd_w : euc4SndCLM w = wv := rfl
          simpa [u₀, r₀, wu, wv, hw, hfst_w, hsnd_w, innerSL_apply_apply, div_eq_inv_mul] using h0
        have hker : (@inner ℝ _ _ u₀ wu / r₀, wv 1) = (0, 0) :=
          hF2_bij_z.1 ((Prod.ext hF2_1_zero hF2_2_zero).trans (map_zero _).symm)
        have hdr0 : @inner ℝ _ _ u₀ wu / r₀ = 0 := congrArg Prod.fst hker
        have hwv1 : wv 1 = 0 := congrArg Prod.snd hker
        have hinv_d : HasDerivAt (fun t : ℝ => t⁻¹) (-(r₀ ^ 2)⁻¹) r₀ := hasDerivAt_inv hpos.ne'
        have hinv_hd : HasFDerivAt (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖⁻¹)
            ((-(r₀ ^ 2)⁻¹ : ℝ) • ((r₀⁻¹ • innerSL ℝ u₀).comp euc4FstCLM)) z :=
          hinv_d.comp_hasFDerivAt z hnorm_hd
        have hdiv_hd : HasFDerivAt (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 /
            ‖(euc4ToEuc2Prod q).1‖)
            ((F2 (r₀, v₀ 1)).1 • ((-(r₀ ^ 2)⁻¹ : ℝ) • ((r₀⁻¹ • innerSL ℝ u₀).comp euc4FstCLM)) +
              r₀⁻¹ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((fderiv ℝ F2 (r₀, v₀ 1)).comp
                (((r₀⁻¹ • innerSL ℝ u₀).comp euc4FstCLM).prod
                  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))))) z := by
          convert hF2_1_hd.mul hinv_hd using 1
          ext q; exact div_eq_mul_inv _ _
        have hsc_hd : HasFDerivAt (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 /
            ‖(euc4ToEuc2Prod q).1‖)
            (fderiv ℝ (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 /
              ‖(euc4ToEuc2Prod q).1‖) z) z :=
          hdiv_hd.differentiableAt.hasFDerivAt
        have hsc_zero : fderiv ℝ (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 /
            ‖(euc4ToEuc2Prod q).1‖) z w = 0 := by
          rw [hdiv_hd.fderiv]
          have h2 : r₀⁻¹ * @inner ℝ _ _ u₀ (euc4FstCLM w) = 0 := by
            change r₀⁻¹ * @inner ℝ _ _ u₀ wu = 0; rw [← div_eq_inv_mul]; exact hdr0
          have hwv1' : (euc4SndCLM w) 1 = 0 := hwv1
          simp [h2, hwv1']; exact Or.inr (by change ((fderiv ℝ F2 (r₀, v₀ 1)) 0).1 = 0; simp)
        have hG1_hd := hsc_hd.smul (euc2ToComplex_A9.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4FstCLM).hasFDerivAt
        have hG1_comp : HasFDerivAt (fun q : Euc4 => (G q).1) ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (fderiv ℝ G z)) z :=
          (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp z hG_diff.hasFDerivAt
        have hwu : wu = 0 := by
          have h0 := congrArg (fun L : Euc4 →L[ℝ] ℂ => L w) (hG1_hd.unique hG1_comp)
          simp [hsc_zero, hw] at h0
          rcases h0 with (hF0 | hu0) | hw0
          · exact absurd hF0 hrn1_pos.ne'
          · exact absurd hu0 hu_ne
          · exact hw0
        have hwv : wv = 0 := by ext i; fin_cases i <;> simp [hwv0, hwv1]
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
        change euc2ProdToEuc4 (wu, wv) = 0; rw [hwu, hwv]
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      exact ⟨hinj_lin, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [complexTwoSpace])).mp hinj_lin⟩
  -- Global injectivity on `{‖u‖ ≤ 1, |v₁| ≤ 3/2}` in 3 clean cases:
  have hinj_all : InjOn (p1bStep3A_extPolarCollarMap η δ ρ Λ sgn)
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ |(euc4ToEuc2Prod z).2 1| ≤ 3 / 2} := by
    intro z₁ hz₁ z₂ hz₂ hEq
    set u₁ := (euc4ToEuc2Prod z₁).1; set v₁ := (euc4ToEuc2Prod z₁).2
    set u₂ := (euc4ToEuc2Prod z₂).1; set v₂ := (euc4ToEuc2Prod z₂).2
    by_cases h1 : ‖u₁‖ ≤ 1 - δ / 2
    · by_cases h2 : ‖u₂‖ ≤ 1 - δ / 2
      · rw [p1bStep3A_extPolarCollarMap_eq_polar h1, p1bStep3A_extPolarCollarMap_eq_polar h2] at hEq
        exact hp_inj hz₁.2 hz₂.2 hEq
      · by_cases h1ge : 1 - δ ≤ ‖u₁‖
        · -- Both in `[1 - δ, 1]`!
          have h2ge : 1 - δ ≤ ‖u₂‖ := by linarith [not_le.mp h2]
          rw [p1bStep3A_extPolarCollarMap_eq_outer hη0 hδ0 hδ_η hδ8 h1ge,
            p1bStep3A_extPolarCollarMap_eq_outer hη0 hδ0 hδ_η hδ8 h2ge] at hEq
          have hv0 : v₁ 0 = v₂ 0 := mul_left_cancel₀ (by positivity : ρ / 8 ≠ 0) (congrArg (fun p : complexTwoSpace => p.2.re) hEq)
          have hn1 : ‖((p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₁‖ (v₁ 1)).1 / ‖u₁‖) • euc2ToComplex_A9 u₁‖ =
              (p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₁‖ (v₁ 1)).1 := by
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hrn_pos _ _ h1ge (by linarith [hz₁.1]) hz₁.2).le (norm_nonneg _)),
              LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖u₁‖ ≠ 0)]
          have hn2 : ‖((p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₂‖ (v₂ 1)).1 / ‖u₂‖) • euc2ToComplex_A9 u₂‖ =
              (p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₂‖ (v₂ 1)).1 := by
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hrn_pos _ _ h2ge (by linarith [hz₂.1]) hz₂.2).le (norm_nonneg _)),
              LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖u₂‖ ≠ 0)]
          have hpair : p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₁‖ (v₁ 1) = p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₂‖ (v₂ 1) :=
            Prod.ext (hn1.symm.trans ((congrArg (fun p : complexTwoSpace => ‖p.1‖) hEq).trans hn2))
              (congrArg (fun p : complexTwoSpace => p.2.im) hEq)
          obtain ⟨hnEq, hv1⟩ := hRN_inj ‖u₁‖ ‖u₂‖ (v₁ 1) (v₂ 1) h1ge hz₁.1 h2ge hz₂.1 hz₁.2 hz₂.2 hpair
          have h1c := congrArg Prod.fst hEq
          dsimp only at h1c
          rw [← hnEq, ← hv1] at h1c
          have huEq : u₁ = u₂ := euc2ToComplex_A9.injective
            (smul_right_injective ℂ (div_pos (hrn_pos _ _ h1ge (by linarith [hz₁.1]) hz₁.2) (by linarith)).ne' h1c)
          have hvEq : v₁ = v₂ := by ext i; fin_cases i <;> assumption
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext huEq hvEq]
        · -- Impossible: `‖u₁‖ < 1 - δ` while `1 - δ / 2 < ‖u₂‖` → `‖fst z₁‖ < ‖fst z₂‖`!
          exfalso
          have h1lt : ‖u₁‖ < 1 - δ := lt_of_not_ge h1ge
          have h2gt : 1 - δ / 2 < ‖u₂‖ := lt_of_not_ge h2
          have hnorm1_le : ‖(p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z₁).1‖ < 1 - δ := by
            rw [p1bStep3A_extPolarCollarMap_eq_polar h1]
            by_cases hin : ‖u₁‖ ≤ 1 - η / 2
            · rw [p1bStep3_polarCollarMap_eq_inner hin, LinearIsometryEquiv.norm_map]; exact h1lt
            · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hin)]
              have hc := p1bStep3_collarChi_mem_Icc η ‖u₁‖
              have hcg := p1bStep3A_cos_eighth_ge hz₁.2
              have hrn1_pos' : 0 < (p1bStep3_radNorm2D η ρ sgn ‖u₁‖ (v₁ 1)).1 := by
                change 0 < ‖u₁‖ - ρ * p1bStep3_collarChi η ‖u₁‖ * Real.cos (v₁ 1 / 8)
                have hρχ : ρ * p1bStep3_collarChi η ‖u₁‖ ≤ ρ := by nlinarith [hc.2, hρ0]
                have hsub : ρ * p1bStep3_collarChi η ‖u₁‖ * Real.cos (v₁ 1 / 8) ≤ ρ := by
                  nlinarith [mul_nonneg hρ0.le hc.1, hρχ, Real.cos_le_one (v₁ 1 / 8)]
                linarith [not_le.mp hin, hη1, hρ16]
              rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrn1_pos'.le (norm_nonneg _)),
                LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖u₁‖ ≠ 0)]
              change ‖u₁‖ - ρ * p1bStep3_collarChi η ‖u₁‖ * Real.cos (v₁ 1 / 8) < 1 - δ
              have hnn : 0 ≤ ρ * p1bStep3_collarChi η ‖u₁‖ * Real.cos (v₁ 1 / 8) :=
                mul_nonneg (mul_nonneg hρ0.le hc.1) (by linarith [hcg])
              linarith [h1lt]
          have hnorm2_ge : 1 - δ < ‖(p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z₂).1‖ := by
            rw [p1bStep3A_extPolarCollarMap_eq_outer hη0 hδ0 hδ_η hδ8 (by linarith)]
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hrn_pos _ _ (by linarith) (by linarith [hz₂.1]) hz₂.2).le (norm_nonneg _)),
              LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖u₂‖ ≠ 0)]
            have hc := p1bStep3A_extChi_mem_Icc δ ‖u₂‖
            have hamp : p1bStep3A_extAmp δ Λ ‖u₂‖ ≤ 2 := by
              unfold p1bStep3A_extAmp
              have hχΛ : p1bStep3A_extChi δ ‖u₂‖ * Λ ≤ 1 / 2 := by nlinarith [hc.1, hc.2, hΛ0, hΛ2]
              have hnn : 0 ≤ p1bStep3A_extChi δ ‖u₂‖ * Λ := mul_nonneg hc.1 hΛ0.le
              nlinarith [hχΛ, hnn, h2gt, hz₂.1, hδ8]
            have hamp_nn : 0 ≤ p1bStep3A_extAmp δ Λ ‖u₂‖ := by
              linarith [p1bStep3A_extRadNorm2D_amp_pos (δ := δ) (r := ‖u₂‖) hΛ0 hΛ2 (by linarith [hz₂.1])]
            change 1 - δ < (1 - p1bStep3A_extChi δ ‖u₂‖) * ‖u₂‖ + p1bStep3A_extChi δ ‖u₂‖ -
              ρ * p1bStep3A_extAmp δ Λ ‖u₂‖ * Real.cos (v₂ 1 / 8)
            have hbase : 1 - δ / 2 < (1 - p1bStep3A_extChi δ ‖u₂‖) * ‖u₂‖ + p1bStep3A_extChi δ ‖u₂‖ := by
              have heq : (1 - p1bStep3A_extChi δ ‖u₂‖) * ‖u₂‖ + p1bStep3A_extChi δ ‖u₂‖ =
                  ‖u₂‖ + p1bStep3A_extChi δ ‖u₂‖ * (1 - ‖u₂‖) := by ring
              have hnn : 0 ≤ p1bStep3A_extChi δ ‖u₂‖ * (1 - ‖u₂‖) := mul_nonneg hc.1 (by linarith [hz₂.1])
              linarith [h2gt]
            have hρa : ρ * p1bStep3A_extAmp δ Λ ‖u₂‖ < δ / 4 := by nlinarith [hρ0, hρ_δ, hamp, hamp_nn]
            have hsub : ρ * p1bStep3A_extAmp δ Λ ‖u₂‖ * Real.cos (v₂ 1 / 8) ≤ ρ * p1bStep3A_extAmp δ Λ ‖u₂‖ :=
              mul_le_of_le_one_right (mul_nonneg hρ0.le hamp_nn) (Real.cos_le_one _)
            linarith [hδ0]
          rw [hEq] at hnorm1_le; linarith
    · by_cases h2 : ‖u₂‖ ≤ 1 - δ / 2
      · by_cases h2ge : 1 - δ ≤ ‖u₂‖
        · have h1ge : 1 - δ ≤ ‖u₁‖ := by linarith [not_le.mp h1]
          rw [p1bStep3A_extPolarCollarMap_eq_outer hη0 hδ0 hδ_η hδ8 h1ge,
            p1bStep3A_extPolarCollarMap_eq_outer hη0 hδ0 hδ_η hδ8 h2ge] at hEq
          have hv0 : v₁ 0 = v₂ 0 := mul_left_cancel₀ (by positivity : ρ / 8 ≠ 0) (congrArg (fun p : complexTwoSpace => p.2.re) hEq)
          have hn1 : ‖((p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₁‖ (v₁ 1)).1 / ‖u₁‖) • euc2ToComplex_A9 u₁‖ =
              (p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₁‖ (v₁ 1)).1 := by
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hrn_pos _ _ h1ge (by linarith [hz₁.1]) hz₁.2).le (norm_nonneg _)),
              LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖u₁‖ ≠ 0)]
          have hn2 : ‖((p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₂‖ (v₂ 1)).1 / ‖u₂‖) • euc2ToComplex_A9 u₂‖ =
              (p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₂‖ (v₂ 1)).1 := by
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hrn_pos _ _ h2ge (by linarith [hz₂.1]) hz₂.2).le (norm_nonneg _)),
              LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖u₂‖ ≠ 0)]
          have hpair : p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₁‖ (v₁ 1) = p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₂‖ (v₂ 1) :=
            Prod.ext (hn1.symm.trans ((congrArg (fun p : complexTwoSpace => ‖p.1‖) hEq).trans hn2))
              (congrArg (fun p : complexTwoSpace => p.2.im) hEq)
          obtain ⟨hnEq, hv1⟩ := hRN_inj ‖u₁‖ ‖u₂‖ (v₁ 1) (v₂ 1) h1ge hz₁.1 h2ge hz₂.1 hz₁.2 hz₂.2 hpair
          have h1c := congrArg Prod.fst hEq; dsimp only at h1c; rw [← hnEq, ← hv1] at h1c
          have huEq : u₁ = u₂ := euc2ToComplex_A9.injective
            (smul_right_injective ℂ (div_pos (hrn_pos _ _ h1ge (by linarith [hz₁.1]) hz₁.2) (by linarith)).ne' h1c)
          have hvEq : v₁ = v₂ := by ext i; fin_cases i <;> assumption
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext huEq hvEq]
        · exfalso
          have h2lt : ‖u₂‖ < 1 - δ := lt_of_not_ge h2ge
          have h1gt : 1 - δ / 2 < ‖u₁‖ := lt_of_not_ge h1
          have hnorm2_le : ‖(p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z₂).1‖ < 1 - δ := by
            rw [p1bStep3A_extPolarCollarMap_eq_polar h2]
            by_cases hin : ‖u₂‖ ≤ 1 - η / 2
            · rw [p1bStep3_polarCollarMap_eq_inner hin, LinearIsometryEquiv.norm_map]; exact h2lt
            · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hin)]
              have hc := p1bStep3_collarChi_mem_Icc η ‖u₂‖
              have hcg := p1bStep3A_cos_eighth_ge hz₂.2
              have hrn2_pos' : 0 < (p1bStep3_radNorm2D η ρ sgn ‖u₂‖ (v₂ 1)).1 := by
                change 0 < ‖u₂‖ - ρ * p1bStep3_collarChi η ‖u₂‖ * Real.cos (v₂ 1 / 8)
                have hρχ : ρ * p1bStep3_collarChi η ‖u₂‖ ≤ ρ := by nlinarith [hc.2, hρ0]
                have hsub : ρ * p1bStep3_collarChi η ‖u₂‖ * Real.cos (v₂ 1 / 8) ≤ ρ := by
                  nlinarith [mul_nonneg hρ0.le hc.1, hρχ, Real.cos_le_one (v₂ 1 / 8)]
                linarith [not_le.mp hin, hη1, hρ16]
              rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrn2_pos'.le (norm_nonneg _)),
                LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖u₂‖ ≠ 0)]
              change ‖u₂‖ - ρ * p1bStep3_collarChi η ‖u₂‖ * Real.cos (v₂ 1 / 8) < 1 - δ
              have hnn : 0 ≤ ρ * p1bStep3_collarChi η ‖u₂‖ * Real.cos (v₂ 1 / 8) :=
                mul_nonneg (mul_nonneg hρ0.le hc.1) (by linarith [hcg])
              linarith [h2lt]
          have hnorm1_ge : 1 - δ < ‖(p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z₁).1‖ := by
            rw [p1bStep3A_extPolarCollarMap_eq_outer hη0 hδ0 hδ_η hδ8 (by linarith)]
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hrn_pos _ _ (by linarith) (by linarith [hz₁.1]) hz₁.2).le (norm_nonneg _)),
              LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖u₁‖ ≠ 0)]
            have hc := p1bStep3A_extChi_mem_Icc δ ‖u₁‖
            have hamp : p1bStep3A_extAmp δ Λ ‖u₁‖ ≤ 2 := by
              unfold p1bStep3A_extAmp
              have hχΛ : p1bStep3A_extChi δ ‖u₁‖ * Λ ≤ 1 / 2 := by nlinarith [hc.1, hc.2, hΛ0, hΛ2]
              have hnn : 0 ≤ p1bStep3A_extChi δ ‖u₁‖ * Λ := mul_nonneg hc.1 hΛ0.le
              nlinarith [hχΛ, hnn, h1gt, hz₁.1, hδ8]
            have hamp_nn : 0 ≤ p1bStep3A_extAmp δ Λ ‖u₁‖ := by
              linarith [p1bStep3A_extRadNorm2D_amp_pos (δ := δ) (r := ‖u₁‖) hΛ0 hΛ2 (by linarith [hz₁.1])]
            change 1 - δ < (1 - p1bStep3A_extChi δ ‖u₁‖) * ‖u₁‖ + p1bStep3A_extChi δ ‖u₁‖ -
              ρ * p1bStep3A_extAmp δ Λ ‖u₁‖ * Real.cos (v₁ 1 / 8)
            have hbase : 1 - δ / 2 < (1 - p1bStep3A_extChi δ ‖u₁‖) * ‖u₁‖ + p1bStep3A_extChi δ ‖u₁‖ := by
              have heq : (1 - p1bStep3A_extChi δ ‖u₁‖) * ‖u₁‖ + p1bStep3A_extChi δ ‖u₁‖ =
                  ‖u₁‖ + p1bStep3A_extChi δ ‖u₁‖ * (1 - ‖u₁‖) := by ring
              have hnn : 0 ≤ p1bStep3A_extChi δ ‖u₁‖ * (1 - ‖u₁‖) := mul_nonneg hc.1 (by linarith [hz₁.1])
              linarith [h1gt]
            have hρa : ρ * p1bStep3A_extAmp δ Λ ‖u₁‖ < δ / 4 := by nlinarith [hρ0, hρ_δ, hamp, hamp_nn]
            have hsub : ρ * p1bStep3A_extAmp δ Λ ‖u₁‖ * Real.cos (v₁ 1 / 8) ≤ ρ * p1bStep3A_extAmp δ Λ ‖u₁‖ :=
              mul_le_of_le_one_right (mul_nonneg hρ0.le hamp_nn) (Real.cos_le_one _)
            linarith [hδ0]
          rw [hEq] at hnorm1_ge; linarith
      · have h1ge : 1 - δ ≤ ‖u₁‖ := by linarith [not_le.mp h1]
        have h2ge : 1 - δ ≤ ‖u₂‖ := by linarith [not_le.mp h2]
        rw [p1bStep3A_extPolarCollarMap_eq_outer hη0 hδ0 hδ_η hδ8 h1ge,
          p1bStep3A_extPolarCollarMap_eq_outer hη0 hδ0 hδ_η hδ8 h2ge] at hEq
        have hv0 : v₁ 0 = v₂ 0 := mul_left_cancel₀ (by positivity : ρ / 8 ≠ 0) (congrArg (fun p : complexTwoSpace => p.2.re) hEq)
        have hn1 : ‖((p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₁‖ (v₁ 1)).1 / ‖u₁‖) • euc2ToComplex_A9 u₁‖ =
            (p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₁‖ (v₁ 1)).1 := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hrn_pos _ _ h1ge (by linarith [hz₁.1]) hz₁.2).le (norm_nonneg _)),
            LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖u₁‖ ≠ 0)]
        have hn2 : ‖((p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₂‖ (v₂ 1)).1 / ‖u₂‖) • euc2ToComplex_A9 u₂‖ =
            (p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₂‖ (v₂ 1)).1 := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hrn_pos _ _ h2ge (by linarith [hz₂.1]) hz₂.2).le (norm_nonneg _)),
            LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖u₂‖ ≠ 0)]
        have hpair : p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₁‖ (v₁ 1) = p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u₂‖ (v₂ 1) :=
          Prod.ext (hn1.symm.trans ((congrArg (fun p : complexTwoSpace => ‖p.1‖) hEq).trans hn2))
            (congrArg (fun p : complexTwoSpace => p.2.im) hEq)
        obtain ⟨hnEq, hv1⟩ := hRN_inj ‖u₁‖ ‖u₂‖ (v₁ 1) (v₂ 1) h1ge hz₁.1 h2ge hz₂.1 hz₁.2 hz₂.2 hpair
        have h1c := congrArg Prod.fst hEq; dsimp only at h1c; rw [← hnEq, ← hv1] at h1c
        have huEq : u₁ = u₂ := euc2ToComplex_A9.injective
          (smul_right_injective ℂ (div_pos (hrn_pos _ _ h1ge (by linarith [hz₁.1]) hz₁.2) (by linarith)).ne' h1c)
        have hvEq : v₁ = v₂ := by ext i; fin_cases i <;> assumption
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext huEq hvEq]
  exact ⟨hU_open, fun z hz => (hsm_bij z hz).1.contDiffWithinAt, fun z hz => (hsm_bij z hz).2, hinj_all⟩

end ExtPolarCollarMap

/-! ## Section 2 — `w.im = 0 ↔ v₁ = 0` Stage Collar Standardization & Nonzero-Shift Avoidance -/

section StageZeroIm

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: in any `normalStripBlendMap α ρ u v` or `normalStripMap α ρ v` with `α ≠ 0`, `|α| ≤ 1/16`,
`0 < ρ ≤ |sin α| / 8`, the second coordinate is strictly nonzero (`v' 1 ≠ 0`)! -/
lemma p1bStep3A_normalStrip_snd_ne_zero {α ρ : ℝ} (hα0 : α ≠ 0) (hα16 : |α| ≤ 1 / 16)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ |Real.sin α| / 8) {u v : Euc 2} (hv : ‖v‖ ≤ 1) :
    (normalStripMap α ρ v) 1 ≠ 0 ∧ (normalStripBlendMap α ρ u v) 1 ≠ 0 := by
  have hsin_ne : Real.sin α ≠ 0 := by
    intro h0
    have hlt : |α| < Real.pi := by linarith [Real.two_le_pi]
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [(abs_lt.mp hlt).1]) (abs_lt.mp hlt).2).mp h0
    exact hα0 this
  have hsin_pos : 0 < |Real.sin α| := abs_pos.mpr hsin_ne
  have hρ32 : ρ ≤ 1 / 32 := by
    have : |Real.sin α| ≤ 1 / 16 := Real.abs_sin_le_abs.trans hα16
    linarith
  have h1 : |(normalStripMap α ρ v) 1 - Real.sin α| ≤ 2 * ρ := by
    have h := normalStripBlendMap_y_in_band hα16 hρ0 hρ32 (u := 0) hv
    rwa [normalStripBlendMap_eq_strip (by simp)] at h
  have h2 := normalStripBlendMap_y_in_band hα16 hρ0 hρ32 (u := u) hv
  constructor
  · intro hz; rw [hz, zero_sub, abs_neg] at h1; linarith
  · intro hz; rw [hz, zero_sub, abs_neg] at h2; linarith

/-- **Zero-Im Avoidance for Any Stage from `p1bStep3_oaiStage_to_smoothModelSurface` (or its
`p1bStep3A_extPolarCollarMap` Collar Upgrade)**:
For ANY `r : FramedSurface` lifted to `S` whose `baseMap` uses `p1bStep3A_extPolarCollarMap` (with
`TW` fixing `v`) and whose `torusMap j` uses `p1bStep3_oaiTorusPinchedMapSigned`, EVERY nonzero-shift
`S.subStage α ρ` (`α ≠ 0`, `ρ ≤ |sin α| / 8`) is 100% disjoint from `Φ '' r.image` AND from EVERY
point `Φ (r.chart (s, w))` with `w.im = 0` and `‖w‖ < ρ_tube`! -/
theorem p1bStep3A_subStage_disj_zeroImSlice
    {K : Set M} {b : FramedDiskBoundary M K}
    (r : FramedSurface)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (_hWo : IsOpen W) (hΦ_inj : InjOn Φ W) (_hr_W : r.image ⊆ W)
    {e_r : OpenPartialHomeomorph (r.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf : Set r.sites.ambientSurface} {ρ_tube : ℝ}
    (he_eq : ⇑e_r = r.chart)
    (hsurf_sub : r.sites.surface ⊆ U_surf)
    (htube_sub : U_surf ×ˢ ball (0 : ℂ) ρ_tube ⊆ e_r.source ∩ r.chart ⁻¹' W)
    (S : SmoothModelSurfaceStage4D b)
    {η δ ρ_base Λ sgn : ℝ}
    (hη0 : 0 < η) (hδ0 : 0 < δ) (hρ0 : 0 < ρ_base) (hρ_tube : 2 * ρ_base < ρ_tube)
    (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) (hsgn : |sgn| = 1)
    {TW : Euc4 → Euc4} (hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
    (hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
    (hS_base : ∀ p : StandardHandle, p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos →
      ∃ u' : ClosedD2, euc2ToComplex_A9 u'.1 ∈ r.sites.planeChartSource ∧
        let q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', p.2)))
        q.1 ∈ r.sites.puncturedDisk ∧ ‖q.2‖ ≤ 2 * ρ_base ∧
        S.baseMap (handleToEuc4 p) = Φ (r.chart (r.sites.thickenedBase q)))
    (hS_tor : ∀ (j : Fin S.toThickened.genus) (z : Euc4), z ∈ modelPuncturedTorus4D →
      ∃ (s_t : r.sites.sites) (t : twoTorus),
        t ∈ puncturedTorus ∧
        let v := torusThickInvV z
        let w : ℂ := ⟨(ρ_base / 8) * v 0, sgn * ((ρ_base / 8) * v 1)⟩
        ‖w‖ ≤ ρ_base / 4 ∧
        S.torusMap j z = Φ (r.chart (r.sites.torusInclusion s_t.1 t, w)))
    {α ρ_s : ℝ} (hα0 : α ≠ 0) (hα200 : |α| ≤ 1 / 200)
    (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin α| / 8) :
    let hρs32 : ρ_s ≤ 1 / 32 := by
      have : |Real.sin α| ≤ 1 / 200 := Real.abs_sin_le_abs.trans hα200; linarith
    Disjoint (S.subStage hα200 hρs0 hρs32).toThickened.thickening
      (Φ '' (r.chart '' {x : r.sites.ambientSurface × ℂ | x.1 ∈ U_surf ∧ ‖x.2‖ < ρ_tube ∧ x.2.im = 0})) := by
  intro hρs32
  have hα16 : |α| ≤ 1 / 16 := hα200.trans (by norm_num)
  have hsgn_ne : sgn ≠ 0 := by intro h; rw [h, abs_zero] at hsgn; norm_num at hsgn
  rw [Set.disjoint_left]
  rintro y hyS ⟨_, ⟨⟨a, w⟩, ⟨haU, hw_lt, hw_im⟩, rfl⟩, hEq⟩
  have hmem_aw : (a, w) ∈ e_r.source ∩ r.chart ⁻¹' W := htube_sub ⟨haU, mem_ball_zero_iff.mpr hw_lt⟩
  rw [(S.subStage hα200 hρs0 hρs32).thickening_eq] at hyS
  rcases hyS with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyTor
  · -- Base part: `S.baseMap (baseStripMap4D α ρ_s (handleToEuc4 p))`
    let v' : ClosedD2 := ⟨normalStripBlendMap α ρ_s p.1.1 p.2.1,
      mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα16 hρs0 hρs32 (mem_closedBall_zero_iff.mp p.2.2))⟩
    have hp' : (p.1, v') ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := hp
    obtain ⟨u', -, hq_pd, hq_norm, hbase_eq⟩ := hS_base (p.1, v') hp'
    set q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', v')))
    have hbase_arg : baseStripMap4D α ρ_s (handleToEuc4 p) = handleToEuc4 (p.1, v') := by
      simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']
    change Φ (r.chart (a, w)) = S.baseMap (baseStripMap4D α ρ_s (handleToEuc4 p)) at hEq
    rw [hbase_arg, hbase_eq] at hEq
    have hmem_q : r.sites.thickenedBase q ∈ e_r.source ∩ r.chart ⁻¹' W :=
      htube_sub ⟨hsurf_sub (r.sites.plane_mem_surface hq_pd), mem_ball_zero_iff.mpr (by change ‖q.2‖ < ρ_tube; linarith)⟩
    have hchart_eq : r.chart (r.sites.thickenedBase q) = r.chart (a, w) :=
      hΦ_inj hmem_q.2 hmem_aw.2 hEq.symm
    have hpair_eq : r.sites.thickenedBase q = (a, w) :=
      e_r.injOn hmem_q.1 hmem_aw.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hchart_eq)
    have hq_im0 : q.2.im = 0 := (congrArg (fun x : r.sites.ambientSurface × ℂ => x.2.im) hpair_eq).trans hw_im
    have hTW_u : ‖(euc4ToEuc2Prod (TW (handleToEuc4 (u', v')))).1‖ ≤ 1 + 1 / 4 := by
      rw [hTW_norm]; simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp u'.2).trans (by norm_num)
    have hv1_bd : |(euc4ToEuc2Prod (TW (handleToEuc4 (u', v')))).2 1| ≤ 3 / 2 := by
      rw [hTW_snd]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 1).trans (mem_closedBall_zero_iff.mp v'.2)).trans (by norm_num)
    have hv1_zero : (euc4ToEuc2Prod (TW (handleToEuc4 (u', v')))).2 1 = 0 :=
      (p1bStep3A_extPolarCollarMap_im_eq_zero_iff hη0 hδ0 hρ0 hΛ0 hΛ2 hsgn hTW_u hv1_bd).mp hq_im0
    rw [hTW_snd] at hv1_zero
    exact (p1bStep3A_normalStrip_snd_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)).2
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v'] using hv1_zero)
  · -- Torus part: `S.torusMap j (torusStripMap α ρ_s z)`
    rcases mem_iUnion.mp hyTor with ⟨j, z, hz, rfl⟩
    have hz_mem : torusStripMap α ρ_s z ∈ modelPuncturedTorus4D :=
      torusStripMap_maps_modelPuncturedTorus4D hα16 hρs0 hρs32 ⟨z, hz, rfl⟩
    obtain ⟨s_t, t, ht_pt, hw_le, htor_eq⟩ := hS_tor j (torusStripMap α ρ_s z) hz_mem
    change Φ (r.chart (a, w)) = S.torusMap j (torusStripMap α ρ_s z) at hEq
    rw [htor_eq] at hEq
    set v_s := torusThickInvV (torusStripMap α ρ_s z)
    set w_t : ℂ := ⟨(ρ_base / 8) * v_s 0, sgn * ((ρ_base / 8) * v_s 1)⟩
    have hmem_t : (r.sites.torusInclusion s_t.1 t, w_t) ∈ e_r.source ∩ r.chart ⁻¹' W :=
      htube_sub ⟨hsurf_sub (r.sites.torus_mem_surface s_t.2 t ht_pt), mem_ball_zero_iff.mpr (by linarith)⟩
    have hchart_eq : r.chart (r.sites.torusInclusion s_t.1 t, w_t) = r.chart (a, w) :=
      hΦ_inj hmem_t.2 hmem_aw.2 hEq.symm
    have hpair_eq : (r.sites.torusInclusion s_t.1 t, w_t) = (a, w) :=
      e_r.injOn hmem_t.1 hmem_aw.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hchart_eq)
    have him0 : sgn * ((ρ_base / 8) * v_s 1) = 0 :=
      (congrArg (fun x : r.sites.ambientSurface × ℂ => x.2.im) hpair_eq).trans hw_im
    have hv_s1_zero : v_s 1 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp him0).resolve_left hsgn_ne)).resolve_left (by positivity)
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
    have hθ1 : ‖(θ : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφ1 : ‖(φ : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hv1 : ‖(v : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hinv0 := torusThickMap_wide_inv_ext hθ1 hφ1 (hv1.trans_lt (by norm_num))
    have hvs_eq : v_s = normalStripMap α ρ_s v.1 := by
      dsimp only [v_s, torusStripMap]
      rw [hinv0.2.1, hinv0.2.2.1, hinv0.2.2.2]
      have hp1 : ‖circlePinchMap (thetaPinchScale ρ_s v.1) θ.1‖ = 1 :=
        (norm_circlePinchMap _ _).trans hθ1
      have hp2 : ‖circlePinchMap (phiPinchScale ρ_s v.1) φ.1‖ = 1 :=
        (norm_circlePinchMap _ _).trans hφ1
      have hvn : ‖normalStripMap α ρ_s v.1‖ < 2 :=
        (normalStripMap_maps_closedD2 hα16 hρs0 hρs32 hv1).trans_lt (by norm_num)
      exact (torusThickMap_wide_inv_ext hp1 hp2 hvn).2.2.2
    rw [hvs_eq] at hv_s1_zero
    exact (p1bStep3A_normalStrip_snd_ne_zero hα0 hα16 hρs0 hρs hv1 (u := 0)).1 hv_s1_zero

/-- Corollary: `S.rotNegPiDivTwo.subStage α ρ_s` ALSO avoids the entire zero-imaginary slice
`w.im = 0` (since `rotNegPiDivTwo` ONLY applies `collarRotMap (-π/2)` on `baseMap` where
`‖collarRotMap _ (u, v').2‖ = ‖v'‖ > 0` for `α ≠ 0`, and leaves `torusMap` unchanged)! -/
theorem p1bStep3A_rotSubStage_disj_oaiImage
    {K : Set M} {b : FramedDiskBoundary M K}
    (r : FramedSurface)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W) (hΦ_inj : InjOn Φ W) (hr_W : r.image ⊆ W)
    {e_r : OpenPartialHomeomorph (r.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf : Set r.sites.ambientSurface} {ρ_tube : ℝ}
    (he_eq : ⇑e_r = r.chart)
    (hsurf_sub : r.sites.surface ⊆ U_surf)
    (htube_sub : U_surf ×ˢ ball (0 : ℂ) ρ_tube ⊆ e_r.source ∩ r.chart ⁻¹' W)
    (S : SmoothModelSurfaceStage4D b)
    {η δ ρ_base Λ sgn : ℝ}
    (hη0 : 0 < η) (hδ0 : 0 < δ) (hρ0 : 0 < ρ_base) (hρ_tube : 2 * ρ_base < ρ_tube)
    (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) (hsgn : |sgn| = 1)
    {TW : Euc4 → Euc4} (hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
    (hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
    (hS_base : ∀ p : StandardHandle, p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos →
      ∃ u' : ClosedD2, euc2ToComplex_A9 u'.1 ∈ r.sites.planeChartSource ∧
        let q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', p.2)))
        q.1 ∈ r.sites.puncturedDisk ∧ ‖q.2‖ ≤ 2 * ρ_base ∧
        S.baseMap (handleToEuc4 p) = Φ (r.chart (r.sites.thickenedBase q)))
    (hS_tor : ∀ (j : Fin S.toThickened.genus) (z : Euc4), z ∈ modelPuncturedTorus4D →
      ∃ (s_t : r.sites.sites) (t : twoTorus),
        t ∈ puncturedTorus ∧
        let v := torusThickInvV z
        let w : ℂ := ⟨(ρ_base / 8) * v 0, sgn * ((ρ_base / 8) * v 1)⟩
        ‖w‖ ≤ ρ_base / 4 ∧
        S.torusMap j z = Φ (r.chart (r.sites.torusInclusion s_t.1 t, w)))
    {α ρ_s : ℝ} (hα0 : α ≠ 0) (hα200 : |α| ≤ 1 / 200)
    (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin α| / 8) :
    let hρs32 : ρ_s ≤ 1 / 32 := by
      have : |Real.sin α| ≤ 1 / 200 := Real.abs_sin_le_abs.trans hα200; linarith
    Disjoint (S.rotNegPiDivTwo.subStage hα200 hρs0 hρs32).toThickened.thickening
      (Φ '' r.image) := by
  intro hρs32
  have hα16 : |α| ≤ 1 / 16 := hα200.trans (by norm_num)
  have hsgn_ne : sgn ≠ 0 := by intro h; rw [h, abs_zero] at hsgn; norm_num at hsgn
  rw [Set.disjoint_left]
  rintro y hyS ⟨_, ⟨a, ha, rfl⟩, hEq⟩
  have hmem_a0 : (a, (0 : ℂ)) ∈ e_r.source ∩ r.chart ⁻¹' W :=
    htube_sub ⟨hsurf_sub ha, mem_ball_zero_iff.mpr (by rw [norm_zero]; linarith)⟩
  rw [(S.rotNegPiDivTwo.subStage hα200 hρs0 hρs32).thickening_eq] at hyS
  rcases hyS with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyTor
  · -- Base part: `S.baseMap (collarRotMap (-π/2) (baseStripMap4D α ρ_s (handleToEuc4 p)))`
    let v_strip : Euc2 := normalStripBlendMap α ρ_s p.1.1 p.2.1
    have hv_strip_ne : v_strip ≠ 0 := fun h0 =>
      (p1bStep3A_normalStrip_snd_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)).2
        (by rw [show normalStripBlendMap α ρ_s p.1.1 p.2.1 = v_strip from rfl, h0]; simp)
    let v_rot_val : Euc2 := (euc4ToEuc2Prod (collarRotMap (-(Real.pi / 2)) (euc2ProdToEuc4 (p.1.1, v_strip)))).2
    have hv_rot_norm : ‖v_rot_val‖ = ‖v_strip‖ := by
      dsimp [v_rot_val, collarRotMap]; simp [norm_rotAngle2D]
    let v' : ClosedD2 := ⟨v_rot_val, mem_closedBall_zero_iff.mpr (hv_rot_norm ▸
      normalStripBlendMap_maps_closedD2 hα16 hρs0 hρs32 (mem_closedBall_zero_iff.mp p.2.2))⟩
    have hp' : (p.1, v') ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := hp
    obtain ⟨u', -, hq_pd, hq_norm, hbase_eq⟩ := hS_base (p.1, v') hp'
    set q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', v')))
    have hbase_arg : collarRotMap (-(Real.pi / 2)) (baseStripMap4D α ρ_s (handleToEuc4 p)) =
        handleToEuc4 (p.1, v') := by
      simp [baseStripMap4D, collarRotMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v', v_rot_val, v_strip]
    change Φ (r.parametrization a) = S.baseMap (collarRotMap (-(Real.pi / 2)) (baseStripMap4D α ρ_s (handleToEuc4 p))) at hEq
    rw [hbase_arg, hbase_eq] at hEq
    have hmem_q : r.sites.thickenedBase q ∈ e_r.source ∩ r.chart ⁻¹' W :=
      htube_sub ⟨hsurf_sub (r.sites.plane_mem_surface hq_pd), mem_ball_zero_iff.mpr (by change ‖q.2‖ < ρ_tube; linarith)⟩
    have hchart_eq : r.chart (r.sites.thickenedBase q) = r.chart (a, 0) :=
      hΦ_inj hmem_q.2 hmem_a0.2 hEq.symm
    have hpair_eq : r.sites.thickenedBase q = (a, 0) :=
      e_r.injOn hmem_q.1 hmem_a0.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hchart_eq)
    have hq2_zero : q.2 = 0 := congrArg Prod.snd hpair_eq
    have hq2_re0 : q.2.re = 0 := by rw [hq2_zero]; rfl
    have hq2_im0 : q.2.im = 0 := by rw [hq2_zero]; rfl
    -- From `q.2.re = 0` get `v'.1 0 = 0`; from `q.2.im = 0` get `v'.1 1 = 0` → `v' = 0` contradiction!
    have hTW_u : ‖(euc4ToEuc2Prod (TW (handleToEuc4 (u', v')))).1‖ ≤ 1 + 1 / 4 := by
      rw [hTW_norm]; simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp u'.2).trans (by norm_num)
    have hv1_bd : |(euc4ToEuc2Prod (TW (handleToEuc4 (u', v')))).2 1| ≤ 3 / 2 := by
      rw [hTW_snd]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 1).trans (mem_closedBall_zero_iff.mp v'.2)).trans (by norm_num)
    have hv1_zero : v'.1 1 = 0 := by
      have h := (p1bStep3A_extPolarCollarMap_im_eq_zero_iff hη0 hδ0 hρ0 hΛ0 hΛ2 hsgn hTW_u hv1_bd).mp hq2_im0
      rw [hTW_snd] at h; simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hv0_zero : v'.1 0 = 0 := by
      have hre_formula : q.2.re = (ρ_base / 8) * v'.1 0 := by
        dsimp only [q]
        by_cases hle : ‖(euc4ToEuc2Prod (TW (handleToEuc4 (u', v')))).1‖ ≤ 1 - δ / 2
        · rw [p1bStep3A_extPolarCollarMap_eq_polar hle]
          by_cases hin : ‖(euc4ToEuc2Prod (TW (handleToEuc4 (u', v')))).1‖ ≤ 1 - η / 2
          · rw [p1bStep3_polarCollarMap_eq_inner hin, hTW_snd]; simp [handleToEuc4]
          · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hin), hTW_snd]; simp [handleToEuc4]
        · unfold p1bStep3A_extPolarCollarMap; rw [ite_eq_right hle, hTW_snd]; simp [handleToEuc4]
      rw [hre_formula] at hq2_re0
      exact (mul_eq_zero.mp hq2_re0).resolve_left (by positivity)
    have hv'_zero : v'.1 = 0 := by ext i; fin_cases i <;> assumption
    have hnorm0 : ‖v_strip‖ = 0 := by rw [← hv_rot_norm]; change ‖v'.1‖ = 0; rw [hv'_zero, norm_zero]
    exact hv_strip_ne (norm_eq_zero.mp hnorm0)
  · -- Torus part: `S.rotNegPiDivTwo.torusMap = S.torusMap` identically!
    have hsub : (S.rotNegPiDivTwo.subStage hα200 hρs0 hρs32).torusMap = (S.subStage hα200 hρs0 hρs32).torusMap := rfl
    have hdisj := p1bStep3A_subStage_disj_zeroImSlice r hWo hΦ_inj hr_W he_eq hsurf_sub htube_sub
      S hη0 hδ0 hρ0 hρ_tube hΛ0 hΛ2 hsgn hTW_norm hTW_snd hS_base hS_tor hα0 hα200 hρs0 hρs
    dsimp only at hdisj
    exact Set.disjoint_left.mp hdisj
      (by rw [(S.subStage hα200 hρs0 hρs32).thickening_eq]; exact Or.inr (hsub ▸ hyTor))
      (by rw [← hEq]; exact ⟨r.chart (a, 0), ⟨(a, 0), ⟨hsurf_sub ha, by simp; linarith, rfl⟩, rfl⟩, rfl⟩)

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **Exact Pointwise Zero-Section Membership on Actual OAI Surface**:
For ANY child OAI surface `r_ch` attached to `r_par` along `(p_j, f)` (`SameBoundaryGerm` with
`r_par.chart ∘ r_par.sites.outletChart p_j f 1`), EVERY point
`S_par.torusMap j (extBasisModel4D side (collarLinMap Λ (euc2ProdToEuc4 (u, 0))))` (with
`1 - δ / 4 ≤ ‖u‖ ≤ 1`, `δ` small enough) lies **IDENTICALLY ON `Φ '' r_ch.image`**, specifically at
`Φ (r_ch.parametrization (r_ch.sites.planeInclusion z_hit))` with `z_hit ∈ r_ch.sites.puncturedDisk`! -/
theorem p1bStep3A_extBasis_zero_on_oaiSurface
    (r_par r_ch : FramedSurface)
    {_W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (p_j : r_par.sites.sites) (side : Bool)
    (hgerm : SameBoundaryGerm r_ch.attachingBoundary.chart
      (r_par.chart ∘ r_par.sites.outletChart p_j.1 (if side then .second else .first) 1))
    {η ρ_tor Λ sgn_par : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r_ch.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (_hρ0 : 0 < ρ_tor) (_hρ_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) (hsgn : |sgn_par| = 1) :
    ∃ δ_hit : ℝ, 0 < δ_hit ∧ δ_hit ≤ η / 8 ∧
      (∀ (ρ_t : ℝ), 0 < ρ_t → ρ_t < δ_hit → ρ_t ≤ 1 / (16 * Real.pi) →
        ∀ (u : Euc 2), 1 - δ_hit / 4 ≤ ‖u‖ → ‖u‖ ≤ 1 →
          let lam := 2 * Real.pi * ρ_t
          let u_pinch : unitCircle :=
            p1bStep3_pinchBridgeCircle lam (radialDirection (euc2ToComplex_A9 u))
          let z_hit : ℂ := (1 - ρ_t * (1 + Λ * (1 - ‖u‖))) • u_pinch.val
          z_hit ∈ r_ch.sites.puncturedDisk ∧
          Φ (r_par.chart (Prod.map (r_par.sites.torusInclusion p_j.1) id
              (p1bStep3_oaiTorusPinchedMapSigned lam ρ_t sgn_par
                (extBasisModel4D side (collarLinMap Λ (euc2ProdToEuc4 (u, 0))))))) =
            Φ (r_ch.parametrization (r_ch.sites.planeInclusion z_hit))) := by
  classical
  obtain ⟨V, hV_nhds, hV_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm
  obtain ⟨V', hV'_o, hV'_sub, hV'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hV_nhds
  obtain ⟨ε₀, hε₀_pos, hε₀_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hV'_o hV'_sub
  let δ_hit : ℝ := min (ε₀ / 4) (η / 8)
  have hδ_pos : 0 < δ_hit := lt_min (by positivity) (by positivity)
  have hδ_η : δ_hit ≤ η / 8 := min_le_right _ _
  have hδ_ε : δ_hit ≤ ε₀ / 4 := min_le_left _ _
  refine ⟨δ_hit, hδ_pos, hδ_η, fun ρ_t hρt0 hρt_lt hρt_pi u hu_lo hu_hi => ?_⟩
  intro lam u_pinch z_hit
  have hamp_le2 : 1 + Λ * (1 - ‖u‖) ≤ 2 := by nlinarith
  have h1m_pos : 0 < 1 - ρ_t * (1 + Λ * (1 - ‖u‖)) := by nlinarith
  have h1m_lt1 : 1 - ρ_t * (1 + Λ * (1 - ‖u‖)) < 1 := by
    have hprod : 0 < ρ_t * (1 + Λ * (1 - ‖u‖)) := mul_pos hρt0 (by nlinarith [hΛ0, hu_hi])
    linarith
  have hz_norm : ‖z_hit‖ = 1 - ρ_t * (1 + Λ * (1 - ‖u‖)) := by
    dsimp [z_hit]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1m_pos.le,
      unitSphere.unit u_pinch, mul_one]
  have hz_pd : z_hit ∈ r_ch.sites.puncturedDisk := by
    refine ⟨mem_closedUnitDisk_iff.mpr (hz_norm.le.trans h1m_lt1.le), ?_⟩
    intro hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨p, hp, hlt⟩
    rw [ScaledDisk.mem_image_iff, mem_ball_zero_iff] at hlt
    have hdist : ‖z_hit - p.center‖ < p.radius := by
      have hinv : p.inverse.parametrize z_hit = (p.radius⁻¹ : ℝ) • (z_hit - p.center) := by
        change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z_hit = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le)] at hlt
      have := mul_lt_mul_of_pos_left hlt p.radius_pos
      rwa [← mul_assoc, mul_inv_cancel₀ p.radius_pos.ne', one_mul, mul_one] at this
    have htri : ‖z_hit‖ ≤ ‖p.center‖ + ‖z_hit - p.center‖ := by
      calc ‖z_hit‖ = ‖p.center + (z_hit - p.center)‖ := by ring_nf
        _ ≤ ‖p.center‖ + ‖z_hit - p.center‖ := norm_add_le _ _
    have hs := hη_sites p hp
    have h2ρ : ρ_t * (1 + Λ * (1 - ‖u‖)) ≤ 2 * ρ_t := by nlinarith [hρt0, hamp_le2]
    linarith [p.radius_pos, hz_norm, h2ρ, hρt_lt, hδ_η, hs, htri, hdist]
  refine ⟨hz_pd, ?_⟩
  have hz_V : (z_hit, (0 : ℂ)) ∈ V := by
    apply hV'_mem; apply hε₀_thick
    refine Metric.mem_thickening_iff.mpr ⟨(u_pinch.val, 0), attachingCircle_iff.mpr ⟨unitSphere.unit u_pinch, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
    have hsub : z_hit - u_pinch.val = ((-(ρ_t * (1 + Λ * (1 - ‖u‖))) : ℝ) : ℂ) * u_pinch.val := by
      dsimp [z_hit]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (mul_pos hρt0 (by nlinarith [hΛ0, hu_hi])), unitSphere.unit u_pinch, mul_one]
    nlinarith
  have hgerm_at : r_ch.attachingBoundary.chart (z_hit, 0) =
      r_par.chart (r_par.sites.outletChart p_j.1 (if side then .second else .first) 1 (z_hit, 0)) :=
    hV_eq (z_hit, 0) hz_V
  -- Apply `p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq` at `z = euc2ProdToEuc4 (u, 0)`!
  have hEq_tor := p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq
    hη0 (by linarith) hδ_pos hδ_η (by linarith) hρt0 hρt_pi hΛ0 hΛ2 hsgn side
    (z := euc2ProdToEuc4 (u, 0)) (by simpa using hu_lo) (by simpa using hu_hi) (by simp) (by simp)
  -- Show `extPolarCollarMap (TW (u, 0)) = (z_hit, 0)`:
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by
    dsimp [lam]
    have ha : 2 * Real.pi * ρ_t ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρt_pi (by positivity)
    have hb : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  let TW := p1bStep3_collarTwistEuc4 η (p1bStep3_pinchBridgeLift lam)
  have hTW_norm : ‖(euc4ToEuc2Prod (TW (euc2ProdToEuc4 (u, 0)))).1‖ = ‖u‖ := by
    simpa using (p1bStep3_collarTwistEuc4_props hη0 (by linarith) hH_cd hH_pos hH_per).2.2.2.1 (euc2ProdToEuc4 (u, 0))
  have hTW_snd : (euc4ToEuc2Prod (TW (euc2ProdToEuc4 (u, 0)))).2 = 0 := by simp [TW, p1bStep3_collarTwistEuc4]
  have hTW_fst : euc2ToComplex_A9 (euc4ToEuc2Prod (TW (euc2ProdToEuc4 (u, 0)))).1 = (‖u‖ : ℂ) * u_pinch.val := by
    change euc2ToComplex_A9 (euc2ToComplex_A9.symm (p1bStep3_collarTwist η (p1bStep3_pinchBridgeLift lam) (euc2ToComplex_A9 u))) = _
    rw [LinearIsometryEquiv.apply_symm_apply,
      p1bStep3_collarTwist_eq_circle hη0 (by linarith) (p1bStep3_pinchBridgeCircle_circleParam lam)
        (by rw [LinearIsometryEquiv.norm_map]; linarith),
      LinearIsometryEquiv.norm_map]
  have hpol_eq : p1bStep3A_extPolarCollarMap η δ_hit ρ_t Λ (if side then -sgn_par else sgn_par)
      (TW (euc2ProdToEuc4 (u, 0))) = (z_hit, 0) := by
    rw [p1bStep3A_extPolarCollarMap_eq_outer hη0 hδ_pos hδ_η (by linarith) (by rw [hTW_norm]; linarith)]
    rw [hTW_norm, hTW_snd, p1bStep3A_extRadNorm2D_eq_ext hδ_pos hu_lo]
    refine Prod.ext ?_ (by apply Complex.ext <;> simp)
    dsimp only [z_hit]
    rw [hTW_fst, Complex.real_smul, Complex.real_smul, ← mul_assoc]
    simp only [PiLp.zero_apply, zero_div, Real.cos_zero, mul_one]
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (by linarith : ‖u‖ ≠ 0)]
  rw [hEq_tor, hpol_eq]
  have hout : r_par.sites.outletChart p_j.1 (if side then TorusFactor.second else TorusFactor.first) 1 (z_hit, 0) =
      Prod.map (r_par.sites.torusInclusion p_j.1) id
        ((if side then TorusFactor.second else TorusFactor.first).outletCoordinates (z_hit, 0)) := by
    simp [HandleSites.outletChart]
  rw [← hout, ← hgerm_at]
  rfl

end StageZeroIm

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3A_extPolarCollarMap_contDiff_bij_inj
#print axioms Poincare4DModern.Core.p1bStep3A_subStage_disj_zeroImSlice
#print axioms Poincare4DModern.Core.p1bStep3A_rotSubStage_disj_oaiImage
#print axioms Poincare4DModern.Core.p1bStep3A_extBasis_zero_on_oaiSurface
