import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_PinchBridge4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 4A2: 4D Polar-Collar Transition & Basis A/B Matching

Completes the Euclidean 4D collar bridge:
1. **`p1bStep3_polarCollarMap`**: explicit global `C^∞` diffeomorphism on `{|v 1| < 3/2}`, equal to
   `(euc2ToComplex_A9 u, ⟨(ρ/8) v₀, sgn * (ρ/8) v₁⟩)` on `{‖u‖ ≤ 1 - η/2}` and matching the
   exact `outletCoordinates` preimage of `torusBasisAMap` / `torusBasisBMap` on `{‖u‖ = 1}`.
2. **`p1bStep3_oaiTorusPinchedMap_basisA` & `_basisB`**: exact pointwise identities proving that
   with `lam = 2 * π * ρ`, `p1bStep3_oaiTorusPinchedMap lam ρ` sends `torusBasisAMap` and
   `torusBasisBMap` verbatim onto `outletCoordinates ∘ p1bStep3_polarCollarMap`!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Explicit 4D Polar-Collar Transition (`p1bStep3_polarCollarMap`) -/

section PolarCollarMap

/-- Smooth monotone cutoff equal to `0` on `r ≤ 1 - η / 2` and `1` on `r ≥ 1 - η / 8`. -/
def p1bStep3_collarChi (η r : ℝ) : ℝ :=
  Real.smoothTransition ((8 / (3 * η)) * (r - (1 - η / 2)))

lemma p1bStep3_collarChi_contDiff (η : ℝ) : ContDiff ℝ ∞ (p1bStep3_collarChi η) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

lemma p1bStep3_collarChi_mem_Icc (η r : ℝ) : p1bStep3_collarChi η r ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma p1bStep3_collarChi_zero {η r : ℝ} (hη : 0 < η) (hr : r ≤ 1 - η / 2) :
    p1bStep3_collarChi η r = 0 :=
  Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))

lemma p1bStep3_collarChi_one {η r : ℝ} (hη : 0 < η) (hr : 1 - η / 8 ≤ r) :
    p1bStep3_collarChi η r = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have h1 : (3 * η) / 8 ≤ r - (1 - η / 2) := by linarith
    have h2 : 8 / (3 * η) * ((3 * η) / 8) ≤ 8 / (3 * η) * (r - (1 - η / 2)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 8 / (3 * η) * ((3 * η) / 8) = 1 := by field_simp [hη.ne']
    linarith)

lemma p1bStep3_collarChi_deriv_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, |deriv (p1bStep3_collarChi η) r| ≤ C := by
  have hcd := (p1bStep3_collarChi_contDiff η).continuous_deriv (by simp)
  have hcl : IsCompact (Icc (1 - η / 2) (1 - η / 8)) := isCompact_Icc
  obtain ⟨r₀, _, hmax⟩ := hcl.exists_isMaxOn ⟨1 - η / 2, left_mem_Icc.mpr (by linarith)⟩
    (continuous_abs.comp hcd).continuousOn
  refine ⟨max 1 |deriv (p1bStep3_collarChi η) r₀|, lt_max_of_lt_left one_pos, fun r => ?_⟩
  by_cases h1 : r < 1 - η / 2
  · have hev : p1bStep3_collarChi η =ᶠ[𝓝 r] fun _ => 0 :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds h1) fun s hs => p1bStep3_collarChi_zero hη (le_of_lt hs)
    rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
  · by_cases h2 : 1 - η / 8 < r
    · have hev : p1bStep3_collarChi η =ᶠ[𝓝 r] fun _ => 1 :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h2) fun s hs => p1bStep3_collarChi_one hη (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
    · exact (hmax ⟨le_of_not_gt h1, le_of_not_gt h2⟩).trans (le_max_right _ _)

/-- 2D radial-normal collar transition `(r, v₁) ↦ (r - ρ χ(r) cos(v₁ / 8), sgn * ((1 - χ(r)) (ρ / 8) v₁ + χ(r) ρ sin(v₁ / 8)))`. -/
def p1bStep3_radNorm2D (η ρ : ℝ) (sgn : ℝ) (r v₁ : ℝ) : ℝ × ℝ :=
  (r - ρ * p1bStep3_collarChi η r * Real.cos (v₁ / 8),
   sgn * ((1 - p1bStep3_collarChi η r) * (ρ / 8) * v₁ + p1bStep3_collarChi η r * ρ * Real.sin (v₁ / 8)))

private lemma p1bStep3_cos_eighth_ge {v : ℝ} (hv : |v| ≤ 3 / 2) : 7 / 8 ≤ Real.cos (v / 8) := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := v / 8)
  have hv2 : v ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [← sq_abs v]; nlinarith [abs_nonneg v]
  nlinarith

private lemma p1bStep3_sin_sub_abs {v : ℝ} (hv : |v| ≤ 3 / 2) :
    |Real.sin (v / 8) - v / 8| ≤ 1 / 16 := by
  have hbd : ∀ t ∈ Icc (-(3 / 16 : ℝ)) (3 / 16), ‖deriv (fun x : ℝ => Real.sin x - x) t‖ ≤ 1 / 32 := by
    intro t ht
    have hd : HasDerivAt (fun x : ℝ => Real.sin x - x) (Real.cos t - 1) t :=
      (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)
    rw [hd.deriv, Real.norm_eq_abs]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
    have h2 := Real.cos_le_one t
    have ht2 : t ^ 2 ≤ (3 / 16 : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
    rw [abs_of_nonpos (by linarith)]; nlinarith
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun x : ℝ => Real.sin x - x)
    (s := Icc (-(3 / 16 : ℝ)) (3 / 16)) (C := 1 / 32) (x := 0) (y := v / 8)
    (fun x _ => ((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).differentiableAt)
    hbd (convex_Icc _ _)
    ⟨by norm_num, by norm_num⟩
    ⟨by linarith [(abs_le.mp hv).1], by linarith [(abs_le.mp hv).2]⟩
  simp only [Real.sin_zero, sub_zero, Real.norm_eq_abs] at hmvt
  have hv8 : |v / 8| ≤ 3 / 16 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  linarith

private lemma p1bStep3_hasFDerivAt_norm_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x₀ : E} (hx₀ : x₀ ≠ 0) :
    HasFDerivAt (fun x : E => ‖x‖) ((‖x₀‖⁻¹ : ℝ) • innerSL ℝ x₀) x₀ := by
  have hsq : HasFDerivAt (fun x : E => @inner ℝ _ _ x x) ((2 : ℝ) • innerSL ℝ x₀) x₀ := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) x₀).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x₀)
    refine h.congr_fderiv ?_
    ext v; simp [real_inner_comm v x₀]; ring
  have hpos : 0 < @inner ℝ _ _ x₀ x₀ := by rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr hx₀) 2
  have hsqrt : HasFDerivAt (fun x : E => Real.sqrt (@inner ℝ _ _ x x))
      (((1 / (2 * Real.sqrt (@inner ℝ _ _ x₀ x₀))) : ℝ) • ((2 : ℝ) • innerSL ℝ x₀)) x₀ :=
    (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt (f := fun x : E => @inner ℝ _ _ x x) x₀ hsq
  have heq : (fun x : E => Real.sqrt (@inner ℝ _ _ x x)) = fun x : E => ‖x‖ := funext fun x => by
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]
  rw [heq] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext v
  simp only [smul_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x₀), smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr hx₀]

lemma p1bStep3_radNorm2D_inj_and_det {η ρ sgn C : ℝ}
    (_hη0 : 0 < η) (hρ0 : 0 < ρ) (hsgn : |sgn| = 1)
    (hC_pos : 0 < C) (hC_bd : ∀ r : ℝ, |deriv (p1bStep3_collarChi η) r| ≤ C)
    (hρ_small : ρ * C ≤ 1 / 4) :
    (∀ r₁ r₂ v₁ v₂ : ℝ, |v₁| ≤ 3 / 2 → |v₂| ≤ 3 / 2 →
      p1bStep3_radNorm2D η ρ sgn r₁ v₁ = p1bStep3_radNorm2D η ρ sgn r₂ v₂ → r₁ = r₂ ∧ v₁ = v₂) ∧
    (∀ r v₁ : ℝ, |v₁| ≤ 3 / 2 →
      Function.Bijective (fderiv ℝ (fun p : ℝ × ℝ => p1bStep3_radNorm2D η ρ sgn p.1 p.2) (r, v₁))) := by
  have hsgn_ne : sgn ≠ 0 := fun h => by rw [h, abs_zero] at hsgn; norm_num at hsgn
  have hchi_lip : ∀ a b : ℝ, |p1bStep3_collarChi η a - p1bStep3_collarChi η b| ≤ C * |a - b| := by
    intro a b
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := p1bStep3_collarChi η) (s := univ) (C := C)
      (fun x _ => (p1bStep3_collarChi_contDiff η).differentiable (by simp) x)
      (fun x _ => by rw [Real.norm_eq_abs]; exact hC_bd x) convex_univ (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using h
  have hcos_lip : ∀ v₁ v₂ : ℝ, |Real.cos (v₁ / 8) - Real.cos (v₂ / 8)| ≤ (1 / 8) * |v₁ - v₂| := by
    intro v₁ v₂
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.cos (t / 8)) (-Real.sin (x / 8) * (1 / 8)) x := fun x => by
      change HasDerivAt (Real.cos ∘ fun t : ℝ => id t / 8) _ x
      exact (Real.hasDerivAt_cos (x / 8)).comp x ((hasDerivAt_id x).div_const 8)
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun x : ℝ => Real.cos (x / 8)) (s := univ) (C := 1 / 8)
      (fun x _ => (hd x).differentiableAt)
      (fun x _ => by
        rw [(hd x).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        nlinarith [Real.abs_sin_le_one (x / 8)]) convex_univ (mem_univ v₂) (mem_univ v₁)
    simpa [Real.norm_eq_abs] using h
  constructor
  · intro r₁ r₂ v₁ v₂ hv₁ hv₂ hEq
    have hR : r₁ - ρ * p1bStep3_collarChi η r₁ * Real.cos (v₁ / 8) =
        r₂ - ρ * p1bStep3_collarChi η r₂ * Real.cos (v₂ / 8) := congrArg Prod.fst hEq
    have hI : (1 - p1bStep3_collarChi η r₁) * (ρ / 8) * v₁ + p1bStep3_collarChi η r₁ * ρ * Real.sin (v₁ / 8) =
        (1 - p1bStep3_collarChi η r₂) * (ρ / 8) * v₂ + p1bStep3_collarChi η r₂ * ρ * Real.sin (v₂ / 8) :=
      mul_left_cancel₀ hsgn_ne (congrArg Prod.snd hEq)
    have hr_le : |r₁ - r₂| ≤ (ρ / 6) * |v₁ - v₂| := by
      have hdiff : r₁ - r₂ = ρ * ((p1bStep3_collarChi η r₁ - p1bStep3_collarChi η r₂) * Real.cos (v₁ / 8) +
          p1bStep3_collarChi η r₂ * (Real.cos (v₁ / 8) - Real.cos (v₂ / 8))) := by linarith
      have h1 : |r₁ - r₂| ≤ ρ * (C * |r₁ - r₂| + (1 / 8) * |v₁ - v₂|) := by
        have hsum : |(p1bStep3_collarChi η r₁ - p1bStep3_collarChi η r₂) * Real.cos (v₁ / 8) +
            p1bStep3_collarChi η r₂ * (Real.cos (v₁ / 8) - Real.cos (v₂ / 8))| ≤
            C * |r₁ - r₂| + (1 / 8) * |v₁ - v₂| := by
          have htri := abs_add_le ((p1bStep3_collarChi η r₁ - p1bStep3_collarChi η r₂) * Real.cos (v₁ / 8))
            (p1bStep3_collarChi η r₂ * (Real.cos (v₁ / 8) - Real.cos (v₂ / 8)))
          have ha : |(p1bStep3_collarChi η r₁ - p1bStep3_collarChi η r₂) * Real.cos (v₁ / 8)| ≤ C * |r₁ - r₂| := by
            rw [abs_mul]; nlinarith [hchi_lip r₁ r₂, Real.abs_cos_le_one (v₁ / 8), abs_nonneg (p1bStep3_collarChi η r₁ - p1bStep3_collarChi η r₂)]
          have hb : |p1bStep3_collarChi η r₂ * (Real.cos (v₁ / 8) - Real.cos (v₂ / 8))| ≤ (1 / 8) * |v₁ - v₂| := by
            have hc2 := p1bStep3_collarChi_mem_Icc η r₂
            rw [abs_mul, abs_of_nonneg hc2.1]
            nlinarith [hc2.1, hc2.2, hcos_lip v₁ v₂, abs_nonneg (Real.cos (v₁ / 8) - Real.cos (v₂ / 8))]
          linarith
        calc |r₁ - r₂|
            = ρ * |(p1bStep3_collarChi η r₁ - p1bStep3_collarChi η r₂) * Real.cos (v₁ / 8) +
                p1bStep3_collarChi η r₂ * (Real.cos (v₁ / 8) - Real.cos (v₂ / 8))| := by
                rw [hdiff, abs_mul, abs_of_pos hρ0]
          _ ≤ ρ * (C * |r₁ - r₂| + (1 / 8) * |v₁ - v₂|) := mul_le_mul_of_nonneg_left hsum hρ0.le
      have hρC : ρ * (C * |r₁ - r₂|) ≤ (1 / 4) * |r₁ - r₂| := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hρ_small (abs_nonneg _)
      nlinarith [abs_nonneg (r₁ - r₂), abs_nonneg (v₁ - v₂)]
    let fI : ℝ → ℝ := fun v =>
      (1 - p1bStep3_collarChi η r₁) * (ρ / 8) * v + p1bStep3_collarChi η r₁ * ρ * Real.sin (v / 8)
    have hfI_deriv : ∀ v ∈ Icc (-(3 / 2 : ℝ)) (3 / 2), (7 / 64) * ρ ≤ deriv fI v := fun v hv => by
      have hd : HasDerivAt fI
          ((1 - p1bStep3_collarChi η r₁) * (ρ / 8) + p1bStep3_collarChi η r₁ * (ρ / 8) * Real.cos (v / 8)) v := by
        have h1 : HasDerivAt (fun x : ℝ => (1 - p1bStep3_collarChi η r₁) * (ρ / 8) * x)
            ((1 - p1bStep3_collarChi η r₁) * (ρ / 8)) v := by
          simpa using (hasDerivAt_id v).const_mul ((1 - p1bStep3_collarChi η r₁) * (ρ / 8))
        have h2 : HasDerivAt (fun x : ℝ => p1bStep3_collarChi η r₁ * ρ * Real.sin (x / 8))
            (p1bStep3_collarChi η r₁ * ρ * (Real.cos (v / 8) * (1 / 8))) v :=
          ((Real.hasDerivAt_sin (v / 8)).comp v ((hasDerivAt_id v).div_const 8)).const_mul (p1bStep3_collarChi η r₁ * ρ)
        convert h1.add h2 using 1; ring
      rw [hd.deriv]
      have hcc := p1bStep3_collarChi_mem_Icc η r₁
      have hcg := p1bStep3_cos_eighth_ge (abs_le.mpr hv)
      have hmul : p1bStep3_collarChi η r₁ * (ρ / 8) * (7 / 8) ≤ p1bStep3_collarChi η r₁ * (ρ / 8) * Real.cos (v / 8) :=
        mul_le_mul_of_nonneg_left hcg (by nlinarith [hcc.1, hρ0])
      nlinarith [hcc.1, hcc.2, hρ0, hmul]
    have hlow : (7 / 64) * ρ * |v₁ - v₂| ≤ |fI v₁ - fI v₂| := by
      have hmono : ∀ a b : ℝ, a ∈ Icc (-(3 / 2 : ℝ)) (3 / 2) → b ∈ Icc (-(3 / 2 : ℝ)) (3 / 2) → a ≤ b →
          (7 / 64) * ρ * (b - a) ≤ fI b - fI a := by
        intro a b ha hb hab
        let g : ℝ → ℝ := fun v => fI v - (7 / 64) * ρ * v
        have hg_mono : MonotoneOn g (Icc (-(3 / 2 : ℝ)) (3 / 2)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
          · exact (((continuous_const.mul continuous_id).add (continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const 8)))).sub
              (continuous_const.mul continuous_id)).continuousOn
          · intro x _
            exact (((((hasDerivAt_id x).const_mul _).add (((Real.hasDerivAt_sin (x / 8)).comp x ((hasDerivAt_id x).div_const 8)).const_mul _)).sub
              ((hasDerivAt_id x).const_mul _)).differentiableAt).differentiableWithinAt
          · intro x hx
            have hxI : x ∈ Icc (-(3 / 2 : ℝ)) (3 / 2) := interior_subset hx
            have hfD : DifferentiableAt ℝ fI x :=
              (((hasDerivAt_id x).const_mul _).add (((Real.hasDerivAt_sin (x / 8)).comp x ((hasDerivAt_id x).div_const 8)).const_mul _)).differentiableAt
            have hgD : HasDerivAt g (deriv fI x - (7 / 64) * ρ) x := by
              have hlin : HasDerivAt (fun v : ℝ => (7 / 64) * ρ * v) ((7 / 64) * ρ) x := by
                simpa using (hasDerivAt_id x).const_mul ((7 / 64) * ρ)
              exact hfD.hasDerivAt.sub hlin
            rw [hgD.deriv]; linarith [hfI_deriv x hxI]
        have := hg_mono ha hb hab; dsimp only [g] at this; linarith
      rcases le_total v₁ v₂ with hle | hle
      · have h1 := hmono v₁ v₂ (abs_le.mp hv₁) (abs_le.mp hv₂) hle
        rw [abs_of_nonpos (by linarith : v₁ - v₂ ≤ 0), abs_of_nonpos (by nlinarith [h1, hρ0, hle] : fI v₁ - fI v₂ ≤ 0)]; linarith
      · have h1 := hmono v₂ v₁ (abs_le.mp hv₂) (abs_le.mp hv₁) hle
        rw [abs_of_nonneg (by linarith : 0 ≤ v₁ - v₂), abs_of_nonneg (by nlinarith [h1, hρ0, hle] : 0 ≤ fI v₁ - fI v₂)]; linarith
    have hup : |fI v₁ - fI v₂| ≤ (ρ * C / 16) * |r₁ - r₂| := by
      have hrew : fI v₁ - fI v₂ = (p1bStep3_collarChi η r₂ - p1bStep3_collarChi η r₁) * ρ * (Real.sin (v₂ / 8) - v₂ / 8) := by
        dsimp only [fI]; linarith
      rw [hrew, abs_mul, abs_mul, abs_of_pos hρ0]
      have h1 : |p1bStep3_collarChi η r₂ - p1bStep3_collarChi η r₁| ≤ C * |r₁ - r₂| := by
        rw [abs_sub_comm r₁ r₂]; exact hchi_lip r₂ r₁
      have h2 := p1bStep3_sin_sub_abs hv₂
      have ha : |p1bStep3_collarChi η r₂ - p1bStep3_collarChi η r₁| * ρ ≤ C * |r₁ - r₂| * ρ :=
        mul_le_mul_of_nonneg_right h1 hρ0.le
      have h3 := mul_le_mul ha h2 (abs_nonneg _) (by positivity : 0 ≤ C * |r₁ - r₂| * ρ)
      linarith
    have hchain : (7 / 64) * ρ * |v₁ - v₂| ≤ (1 / 384) * ρ * |v₁ - v₂| := by
      have h1 : (ρ * C / 16) * |r₁ - r₂| ≤ (ρ * C / 16) * ((ρ / 6) * |v₁ - v₂|) :=
        mul_le_mul_of_nonneg_left hr_le (by positivity)
      have h2 : (ρ * C / 16) * (ρ / 6) ≤ (1 / 384) * ρ := by nlinarith
      nlinarith [abs_nonneg (v₁ - v₂)]
    have hv_zero : |v₁ - v₂| = 0 := by nlinarith [abs_nonneg (v₁ - v₂)]
    have hv_eq : v₁ = v₂ := sub_eq_zero.mp (abs_eq_zero.mp hv_zero)
    have hr_zero : |r₁ - r₂| = 0 := le_antisymm (by rw [hv_zero, mul_zero] at hr_le; exact hr_le) (abs_nonneg _)
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hr_zero), hv_eq⟩
  · intro r v₁ hv₁
    let a := 1 - ρ * deriv (p1bStep3_collarChi η) r * Real.cos (v₁ / 8)
    let b := ρ * p1bStep3_collarChi η r * (Real.sin (v₁ / 8) / 8)
    let c := sgn * deriv (p1bStep3_collarChi η) r * ρ * (Real.sin (v₁ / 8) - v₁ / 8)
    let d := sgn * ((1 - p1bStep3_collarChi η r) * (ρ / 8) + p1bStep3_collarChi η r * (ρ / 8) * Real.cos (v₁ / 8))
    have hcd_chi : DifferentiableAt ℝ (p1bStep3_collarChi η) r := (p1bStep3_collarChi_contDiff η).differentiable (by simp) r
    have hchi : HasFDerivAt (fun p : ℝ × ℝ => p1bStep3_collarChi η p.1)
        (deriv (p1bStep3_collarChi η) r • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, v₁) :=
      hcd_chi.hasDerivAt.comp_hasFDerivAt (h₂ := p1bStep3_collarChi η) (r, v₁)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r, v₁)))
    have hF1 : HasFDerivAt (fun p : ℝ × ℝ => (p1bStep3_radNorm2D η ρ sgn p.1 p.2).1)
        (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, v₁) := by
      have hcos : HasFDerivAt (fun p : ℝ × ℝ => Real.cos (p.2 / 8))
          ((-Real.sin (v₁ / 8) / 8) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, v₁) := by
        have hd0 : HasDerivAt (fun x : ℝ => Real.cos (x / 8)) (-Real.sin (v₁ / 8) * (1 / 8)) v₁ := by
          change HasDerivAt (Real.cos ∘ fun t : ℝ => id t / 8) _ v₁
          exact (Real.hasDerivAt_cos (v₁ / 8)).comp v₁ ((hasDerivAt_id v₁).div_const 8)
        have hd : HasDerivAt (fun x : ℝ => Real.cos (x / 8)) (-Real.sin (v₁ / 8) / 8) v₁ := by
          simpa only [mul_one_div] using hd0
        exact hd.comp_hasFDerivAt (h₂ := fun x : ℝ => Real.cos (x / 8)) (r, v₁)
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r, v₁)))
      have hmul := (hchi.const_mul ρ).mul hcos
      have h0 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r, v₁))).sub hmul
      refine (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => by
        dsimp only [p1bStep3_radNorm2D, Pi.sub_apply, Pi.mul_apply])).congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨u, w⟩; simp [a, b]; ring
    have hF2 : HasFDerivAt (fun p : ℝ × ℝ => (p1bStep3_radNorm2D η ρ sgn p.1 p.2).2)
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, v₁) := by
      have hsin : HasFDerivAt (fun p : ℝ × ℝ => Real.sin (p.2 / 8))
          ((Real.cos (v₁ / 8) / 8) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, v₁) := by
        have hd0 : HasDerivAt (fun x : ℝ => Real.sin (x / 8)) (Real.cos (v₁ / 8) * (1 / 8)) v₁ := by
          change HasDerivAt (Real.sin ∘ fun t : ℝ => id t / 8) _ v₁
          exact (Real.hasDerivAt_sin (v₁ / 8)).comp v₁ ((hasDerivAt_id v₁).div_const 8)
        have hd : HasDerivAt (fun x : ℝ => Real.sin (x / 8)) (Real.cos (v₁ / 8) / 8) v₁ := by
          simpa only [mul_one_div] using hd0
        exact hd.comp_hasFDerivAt (h₂ := fun x : ℝ => Real.sin (x / 8)) (r, v₁)
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r, v₁)))
      have ht1 := (((hasFDerivAt_const (1 : ℝ) (r, v₁)).sub hchi).const_mul (ρ / 8)).mul
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r, v₁)))
      have ht2 := (hchi.const_mul ρ).mul hsin
      have h0 := (ht1.add ht2).const_mul sgn
      refine (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => by
        dsimp only [p1bStep3_radNorm2D, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]; ring)).congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨u, w⟩; simp [c, d]; ring
    have hF : HasFDerivAt (fun p : ℝ × ℝ => p1bStep3_radNorm2D η ρ sgn p.1 p.2)
        ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)) (r, v₁) :=
      hF1.prodMk hF2
    rw [hF.fderiv]
    have hdet_ne : a * d - b * c ≠ 0 := by
      have hch := p1bStep3_collarChi_mem_Icc η r
      have ha_ge : 3 / 4 ≤ a := by
        dsimp only [a]
        have h1 : |ρ * deriv (p1bStep3_collarChi η) r * Real.cos (v₁ / 8)| ≤ 1 / 4 := by
          rw [abs_mul, abs_mul, abs_of_pos hρ0]
          have hd1 := hC_bd r; have hc1 := Real.abs_cos_le_one (v₁ / 8)
          calc ρ * |deriv (p1bStep3_collarChi η) r| * |Real.cos (v₁ / 8)|
              ≤ (ρ * C) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hd1 hρ0.le) hc1 (abs_nonneg _) (by positivity)
            _ ≤ 1 / 4 := by linarith
        linarith [(abs_le.mp h1).2]
      have hd_abs : (7 / 64) * ρ ≤ |d| := by
        dsimp only [d]; rw [abs_mul, hsgn, one_mul]
        have hpos : (7 / 64) * ρ ≤ (1 - p1bStep3_collarChi η r) * (ρ / 8) +
            p1bStep3_collarChi η r * (ρ / 8) * Real.cos (v₁ / 8) := by
          have hmul : p1bStep3_collarChi η r * (ρ / 8) * (7 / 8) ≤
              p1bStep3_collarChi η r * (ρ / 8) * Real.cos (v₁ / 8) :=
            mul_le_mul_of_nonneg_left (p1bStep3_cos_eighth_ge hv₁) (by nlinarith [hch.1, hρ0])
          nlinarith [hch.1, hch.2, hρ0, hmul]
        rw [abs_of_nonneg (by linarith)]; exact hpos
      have hb_abs : |b| ≤ ρ / 8 := by
        dsimp only [b]; rw [abs_mul, abs_mul, abs_of_pos hρ0, abs_of_nonneg hch.1, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        calc ρ * p1bStep3_collarChi η r * (|Real.sin (v₁ / 8)| / 8)
            ≤ (ρ * 1) * (1 / 8) := mul_le_mul (mul_le_mul_of_nonneg_left hch.2 hρ0.le)
              (by linarith [Real.abs_sin_le_one (v₁ / 8)]) (by positivity) (by positivity)
          _ = ρ / 8 := by ring
      have hc_abs : |c| ≤ 1 / 64 := by
        dsimp only [c]; rw [abs_mul, abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hρ0]
        have h1 := hC_bd r; have h2 := p1bStep3_sin_sub_abs hv₁
        calc |deriv (p1bStep3_collarChi η) r| * ρ * |Real.sin (v₁ / 8) - v₁ / 8|
            ≤ (C * ρ) * (1 / 16) := mul_le_mul (mul_le_mul_of_nonneg_right h1 hρ0.le) h2 (abs_nonneg _) (by positivity)
          _ ≤ (1 / 4) * (1 / 16) := by nlinarith [hρ_small]
          _ = 1 / 64 := by ring
      have hbc : |b * c| ≤ (1 / 512) * ρ := by rw [abs_mul]; nlinarith [abs_nonneg b, abs_nonneg c]
      have had : (21 / 256) * ρ ≤ |a * d| := by rw [abs_mul, abs_of_pos (by linarith : 0 < a)]; nlinarith
      intro h0
      have heq : |a * d| = |b * c| := by rw [show a * d = b * c by linarith]
      linarith
    have hinj : Function.Injective ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      intro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ h
      have h1 : a * (u₁ - u₂) + b * (w₁ - w₂) = 0 := by
        have := congrArg Prod.fst h; simp at this; linarith
      have h2 : c * (u₁ - u₂) + d * (w₁ - w₂) = 0 := by
        have := congrArg Prod.snd h; simp at this; linarith
      have hu : (a * d - b * c) * (u₁ - u₂) = 0 := by linear_combination d * h1 - b * h2
      have hw : (a * d - b * c) * (w₁ - w₂) = 0 := by linear_combination a * h2 - c * h1
      exact Prod.ext (sub_eq_zero.mp (mul_eq_zero.mp hu |>.resolve_left hdet_ne))
        (sub_eq_zero.mp (mul_eq_zero.mp hw |>.resolve_left hdet_ne))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Explicit 4D Polar-Collar Transition Map `p1bStep3_polarCollarMap`**:
On `{‖u‖ ≤ 1 - η / 2}` equals `(euc2ToComplex_A9 u, ⟨(ρ / 8) v₀, sgn * (ρ / 8) v₁⟩)`.
On `{‖u‖ = 1}` equals `((1 - ρ cos(v₁ / 8)) • euc2ToComplex_A9 u, ⟨(ρ / 8) v₀, sgn * ρ sin(v₁ / 8)⟩)`. -/
def p1bStep3_polarCollarMap (η ρ sgn : ℝ) (z : Euc4) : complexTwoSpace :=
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  if ‖u‖ ≤ 1 - η / 2 then
    (euc2ToComplex_A9 u, ⟨(ρ / 8) * v 0, sgn * ((ρ / 8) * v 1)⟩)
  else
    let rn := p1bStep3_radNorm2D η ρ sgn ‖u‖ (v 1)
    ((rn.1 / ‖u‖) • euc2ToComplex_A9 u, ⟨(ρ / 8) * v 0, rn.2⟩)

lemma p1bStep3_polarCollarMap_eq_inner {η ρ sgn : ℝ} {z : Euc4}
    (hu : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2) :
    p1bStep3_polarCollarMap η ρ sgn z =
      (euc2ToComplex_A9 (euc4ToEuc2Prod z).1,
        ⟨(ρ / 8) * (euc4ToEuc2Prod z).2 0, sgn * ((ρ / 8) * (euc4ToEuc2Prod z).2 1)⟩) := by
  unfold p1bStep3_polarCollarMap; exact ite_eq_left hu

lemma p1bStep3_polarCollarMap_eq_outer {η ρ sgn : ℝ} {z : Euc4}
    (hu : 1 - η / 2 < ‖(euc4ToEuc2Prod z).1‖) :
    let u := (euc4ToEuc2Prod z).1
    let v := (euc4ToEuc2Prod z).2
    let rn := p1bStep3_radNorm2D η ρ sgn ‖u‖ (v 1)
    p1bStep3_polarCollarMap η ρ sgn z = ((rn.1 / ‖u‖) • euc2ToComplex_A9 u, ⟨(ρ / 8) * v 0, rn.2⟩) := by
  unfold p1bStep3_polarCollarMap; exact ite_eq_right (not_le.mpr hu)

lemma p1bStep3_polarCollarMap_eq_formula_pos {η ρ sgn : ℝ} (hη : 0 < η) {z : Euc4}
    (hpos : 0 < ‖(euc4ToEuc2Prod z).1‖) :
    let u := (euc4ToEuc2Prod z).1
    let v := (euc4ToEuc2Prod z).2
    let rn := p1bStep3_radNorm2D η ρ sgn ‖u‖ (v 1)
    p1bStep3_polarCollarMap η ρ sgn z = ((rn.1 / ‖u‖) • euc2ToComplex_A9 u, ⟨(ρ / 8) * v 0, rn.2⟩) := by
  by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2
  · rw [p1bStep3_polarCollarMap_eq_inner hle]
    dsimp only [p1bStep3_radNorm2D]
    rw [p1bStep3_collarChi_zero hη hle]
    simp only [mul_zero, zero_mul, sub_zero, add_zero, div_self hpos.ne', one_smul, one_mul]
  · exact p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hle)

lemma p1bStep3_polarCollarMap_at_bdy {η ρ sgn : ℝ} (hη : 0 < η)
    (u v : Euc 2) (hu : ‖u‖ = 1) :
    p1bStep3_polarCollarMap η ρ sgn (euc2ProdToEuc4 (u, v)) =
      ((1 - ρ * Real.cos (v 1 / 8)) • euc2ToComplex_A9 u,
        ⟨(ρ / 8) * v 0, sgn * (ρ * Real.sin (v 1 / 8))⟩) := by
  have hgt : 1 - η / 2 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1‖ := by
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu]; linarith
  rw [p1bStep3_polarCollarMap_eq_outer hgt]
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hu, div_one, p1bStep3_radNorm2D,
    p1bStep3_collarChi_one hη (show 1 - η / 8 ≤ 1 by linarith), mul_one, sub_self, zero_mul, zero_add, one_mul]

set_option maxHeartbeats 600000 in
lemma p1bStep3_polarCollarMap_contDiff_bij_inj {η ρ sgn C : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hρ0 : 0 < ρ) (hsgn : |sgn| = 1)
    (hC_pos : 0 < C) (hC_bd : ∀ r : ℝ, |deriv (p1bStep3_collarChi η) r| ≤ C)
    (hρ_small : ρ * C ≤ 1 / 4) (hρ_rad : ρ < (1 - η / 2) / 2) :
    let U : Set Euc4 := {z : Euc4 | |(euc4ToEuc2Prod z).2 1| < 3 / 2}
    IsOpen U ∧
    ContDiffOn ℝ ∞ (p1bStep3_polarCollarMap η ρ sgn) U ∧
    (∀ z ∈ U, Function.Bijective (fderiv ℝ (p1bStep3_polarCollarMap η ρ sgn) z)) ∧
    InjOn (p1bStep3_polarCollarMap η ρ sgn) {z : Euc4 | |(euc4ToEuc2Prod z).2 1| ≤ 3 / 2} := by
  intro U
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous))
      continuous_const
  have hsgn_ne : sgn ≠ 0 := fun h => by rw [h, abs_zero] at hsgn; norm_num at hsgn
  have hRN := p1bStep3_radNorm2D_inj_and_det hη0 hρ0 hsgn hC_pos hC_bd hρ_small
  have hrn_pos : ∀ (r v₁ : ℝ), 1 - η / 2 < r → 0 < (p1bStep3_radNorm2D η ρ sgn r v₁).1 := by
    intro r v₁ hr
    dsimp only [p1bStep3_radNorm2D]
    have hc := p1bStep3_collarChi_mem_Icc η r
    have hcos := Real.abs_cos_le_one (v₁ / 8)
    have hle : ρ * p1bStep3_collarChi η r * Real.cos (v₁ / 8) ≤ ρ := by
      have : p1bStep3_collarChi η r * Real.cos (v₁ / 8) ≤ 1 := by nlinarith [(abs_le.mp hcos).2, hc.1, hc.2]
      nlinarith
    linarith
  have hsm_bij : ∀ z ∈ U, ContDiffAt ℝ ∞ (p1bStep3_polarCollarMap η ρ sgn) z ∧
      Function.Bijective (fderiv ℝ (p1bStep3_polarCollarMap η ρ sgn) z) := by
    intro z hz
    by_cases hin : ‖(euc4ToEuc2Prod z).1‖ < 1 - η / 2
    · let Lin : Euc4 →L[ℝ] complexTwoSpace :=
        (euc2ToComplex_A9.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4FstCLM).prod
          (Complex.ofRealCLM.comp (((ρ / 8) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).comp euc4SndCLM) +
           (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I).comp
             (((sgn * (ρ / 8)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).comp euc4SndCLM))
      have hev : p1bStep3_polarCollarMap η ρ sgn =ᶠ[𝓝 z] Lin := by
        have hopen : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 1 - η / 2} :=
          isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const
        filter_upwards [hopen.mem_nhds hin] with q hq
        rw [p1bStep3_polarCollarMap_eq_inner (le_of_lt hq)]
        refine Prod.ext rfl (Complex.ext ?_ ?_)
        · simp [Lin]; left; rfl
        · simp [Lin]; change sgn * (ρ / 8 * (euc4ToEuc2Prod q).2 1) = sgn * (ρ / 8) * (euc4ToEuc2Prod q).2 1; ring
      refine ⟨Lin.contDiff.contDiffAt.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq, Lin.fderiv]
      have hinj : Function.Injective Lin := by
        intro q₁ q₂ hEq
        have h1 : (euc4ToEuc2Prod q₁).1 = (euc4ToEuc2Prod q₂).1 :=
          euc2ToComplex_A9.injective (congrArg Prod.fst hEq)
        have h20 : (euc4ToEuc2Prod q₁).2 0 = (euc4ToEuc2Prod q₂).2 0 := by
          have := congrArg (fun p : complexTwoSpace => p.2.re) hEq
          simp [Lin] at this; exact this.resolve_right hρ0.ne'
        have h21 : (euc4ToEuc2Prod q₁).2 1 = (euc4ToEuc2Prod q₂).2 1 := by
          have := congrArg (fun p : complexTwoSpace => p.2.im) hEq
          simp [Lin] at this
          exact this.resolve_right (not_or.mpr ⟨hsgn_ne, hρ0.ne'⟩)
        have h2 : (euc4ToEuc2Prod q₁).2 = (euc4ToEuc2Prod q₂).2 := by ext i; fin_cases i <;> assumption
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod q₁, ← euc2ProdToEuc4_euc4ToEuc2Prod q₂, Prod.ext h1 h2]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [complexTwoSpace])).mp hinj⟩
    · push Not at hin
      have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      let G : Euc4 → complexTwoSpace := fun q =>
        let u := (euc4ToEuc2Prod q).1
        let v := (euc4ToEuc2Prod q).2
        let rn := p1bStep3_radNorm2D η ρ sgn ‖u‖ (v 1)
        ((rn.1 / ‖u‖) • euc2ToComplex_A9 u, ⟨(ρ / 8) * v 0, rn.2⟩)
      have hev : p1bStep3_polarCollarMap η ρ sgn =ᶠ[𝓝 z] G := by
        have hopen : IsOpen {q : Euc4 | 0 < ‖(euc4ToEuc2Prod q).1‖} :=
          isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
        filter_upwards [hopen.mem_nhds hpos] with q hq
        exact p1bStep3_polarCollarMap_eq_formula_pos hη0 hq
      have hu_ne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp hpos.ne'
      have hnorm_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) z :=
        (contDiffAt_norm ℝ hu_ne).comp z euc4FstCLM.contDiff.contDiffAt
      have hv0_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 0) z :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffAt
      have hv1_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 1) z :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffAt
      have hrn_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p1bStep3_radNorm2D η ρ sgn p.1 p.2)
          (‖(euc4ToEuc2Prod z).1‖, (euc4ToEuc2Prod z).2 1) := by
        refine ContDiffAt.prodMk ?_ ?_
        · exact contDiffAt_fst.sub ((contDiffAt_const.mul ((p1bStep3_collarChi_contDiff η).contDiffAt.comp _ contDiffAt_fst)).mul
            (Real.contDiff_cos.contDiffAt.comp _ (contDiffAt_snd.div_const 8)))
        · exact contDiffAt_const.mul ((((contDiffAt_const.sub ((p1bStep3_collarChi_contDiff η).contDiffAt.comp _ contDiffAt_fst)).mul contDiffAt_const).mul contDiffAt_snd).add
            ((((p1bStep3_collarChi_contDiff η).contDiffAt.comp _ contDiffAt_fst).mul contDiffAt_const).mul
              (Real.contDiff_sin.contDiffAt.comp _ (contDiffAt_snd.div_const 8))))
      have hrn_comp : ContDiffAt ℝ ∞ (fun q : Euc4 => p1bStep3_radNorm2D η ρ sgn ‖(euc4ToEuc2Prod q).1‖ ((euc4ToEuc2Prod q).2 1)) z :=
        ContDiffAt.comp (f := fun q : Euc4 => (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1))
          (g := fun p : ℝ × ℝ => p1bStep3_radNorm2D η ρ sgn p.1 p.2) z hrn_cd (hnorm_cd.prodMk hv1_cd)
      have hG_cd : ContDiffAt ℝ ∞ G z := by
        refine ContDiffAt.prodMk ?_ ?_
        · exact ((contDiffAt_fst.comp _ hrn_comp).div hnorm_cd hpos.ne').smul
            (euc2ToComplex_A9.toContinuousLinearEquiv.contDiff.comp euc4FstCLM.contDiff).contDiffAt
        · have hre : ContDiffAt ℝ ∞ (fun q : Euc4 => (ρ / 8) * (euc4ToEuc2Prod q).2 0) z :=
            contDiffAt_const.mul hv0_cd
          have him : ContDiffAt ℝ ∞ (fun q : Euc4 => (p1bStep3_radNorm2D η ρ sgn ‖(euc4ToEuc2Prod q).1‖ ((euc4ToEuc2Prod q).2 1)).2) z :=
            contDiffAt_snd.comp _ hrn_comp
          have heq : (fun q : Euc4 => (⟨(ρ / 8) * (euc4ToEuc2Prod q).2 0,
              (p1bStep3_radNorm2D η ρ sgn ‖(euc4ToEuc2Prod q).1‖ ((euc4ToEuc2Prod q).2 1)).2⟩ : ℂ)) =
              fun q => (↑((ρ / 8) * (euc4ToEuc2Prod q).2 0) : ℂ) +
                ↑(p1bStep3_radNorm2D η ρ sgn ‖(euc4ToEuc2Prod q).1‖ ((euc4ToEuc2Prod q).2 1)).2 * Complex.I := by
            funext q; apply Complex.ext <;> simp
          rw [heq]
          exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hre).add
            ((Complex.ofRealCLM.contDiff.contDiffAt.comp z him).mul contDiffAt_const)
      refine ⟨hG_cd.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq]
      have hrn1_pos : 0 < (p1bStep3_radNorm2D η ρ sgn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1)).1 := by
        by_cases hgt : 1 - η / 2 < ‖(euc4ToEuc2Prod z).1‖
        · exact hrn_pos _ _ hgt
        · have heq : ‖(euc4ToEuc2Prod z).1‖ = 1 - η / 2 := le_antisymm (le_of_not_gt hgt) hin
          dsimp only [p1bStep3_radNorm2D]; rw [p1bStep3_collarChi_zero hη0 (le_of_eq heq)]; linarith
      have hinj : Function.Injective (fderiv ℝ G z) := by
        let u₀ := (euc4ToEuc2Prod z).1
        let v₀ := (euc4ToEuc2Prod z).2
        let r₀ := ‖u₀‖
        have hr₀_pos : 0 < r₀ := hpos
        let F2 : ℝ × ℝ → ℝ × ℝ := fun p => p1bStep3_radNorm2D η ρ sgn p.1 p.2
        have hF2_bij := hRN.2 r₀ (v₀ 1) (le_of_lt hz)
        have hF2_diff : DifferentiableAt ℝ F2 (r₀, v₀ 1) := hrn_cd.differentiableAt (by simp)
        have hG_diff : DifferentiableAt ℝ G z := hG_cd.differentiableAt (by simp)
        intro w₁ w₂ hEq
        have hker : fderiv ℝ G z (w₁ - w₂) = 0 := by rw [map_sub, hEq, sub_self]
        suffices h0 : w₁ - w₂ = 0 from sub_eq_zero.mp h0
        set w := w₁ - w₂
        let wu := (euc4ToEuc2Prod w).1
        let wv := (euc4ToEuc2Prod w).2
        have hwv0 : wv 0 = 0 := by
          have hre_map : (fun q : Euc4 => (G q).2.re) = fun q => (ρ / 8) * (euc4ToEuc2Prod q).2 0 := rfl
          have hd : HasFDerivAt (fun q : Euc4 => (G q).2.re)
              ((ρ / 8) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)) z := by
            rw [hre_map]; exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).hasFDerivAt.const_mul (ρ / 8)
          have hcomp : HasFDerivAt (fun q : Euc4 => (G q).2.re)
              ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).comp (fderiv ℝ G z)) z :=
            (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp z hG_diff.hasFDerivAt
          have hzero : wv 0 = 0 := by
            have := congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) (hd.unique hcomp)
            simp [hker] at this
            exact this.resolve_left hρ0.ne'
          exact hzero
        let dr : ℝ := @inner ℝ _ _ u₀ wu / r₀
        have hnorm_hd : HasFDerivAt (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖)
            (((r₀⁻¹ : ℝ) • innerSL ℝ u₀).comp euc4FstCLM) z :=
          (p1bStep3_hasFDerivAt_norm_inner hu_ne).comp z euc4FstCLM.hasFDerivAt
        have hG1_norm_ev : (fun q : Euc4 => (‖(G q).1‖, (G q).2.im)) =ᶠ[𝓝 z]
            fun q => F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1) := by
          have hmem1 : {q : Euc4 | 0 < ‖(euc4ToEuc2Prod q).1‖} ∈ 𝓝 z :=
            (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds hpos
          have hmem2 : {q : Euc4 | 0 < (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1} ∈ 𝓝 z :=
            (continuous_fst.continuousAt.comp hrn_comp.continuousAt).preimage_mem_nhds (isOpen_Ioi.mem_nhds hrn1_pos)
          filter_upwards [hmem1, hmem2] with q hq1 hq2
          apply Prod.ext
          · dsimp only [G, F2]
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg (le_of_lt hq2) (le_of_lt hq1)),
              LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hq1.ne']
          · rfl
        have hG1_ne : (G z).1 ≠ 0 := by
          intro h0
          have hn : ‖(G z).1‖ = (F2 (r₀, v₀ 1)).1 := congrArg Prod.fst hG1_norm_ev.self_of_nhds
          rw [h0, norm_zero] at hn; linarith
        have hLHS_hd : HasFDerivAt (fun q : Euc4 => (‖(G q).1‖, (G q).2.im))
            ((((‖(G z).1‖⁻¹ : ℝ) • innerSL ℝ (G z).1).comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (fderiv ℝ G z))).prod
              ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).comp (fderiv ℝ G z))) z :=
          ((p1bStep3_hasFDerivAt_norm_inner hG1_ne).comp z
            ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp z hG_diff.hasFDerivAt)).prodMk
            ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp z hG_diff.hasFDerivAt)
        have hRHS_hd : HasFDerivAt (fun q : Euc4 => F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1))
            ((fderiv ℝ F2 (r₀, v₀ 1)).comp ((((r₀⁻¹ : ℝ) • innerSL ℝ u₀).comp euc4FstCLM).prod
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))) z := by
          change HasFDerivAt (F2 ∘ fun q : Euc4 => (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)) _ z
          exact HasFDerivAt.comp (𝕜 := ℝ) z hF2_diff.hasFDerivAt
            (hnorm_hd.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM).hasFDerivAt)
        have hF2_zero : fderiv ℝ F2 (r₀, v₀ 1) (dr, wv 1) = 0 := by
          have hfeq := hG1_norm_ev.fderiv_eq (𝕜 := ℝ)
          rw [hLHS_hd.fderiv, hRHS_hd.fderiv] at hfeq
          have hv := congrArg (fun L : Euc4 →L[ℝ] ℝ × ℝ => L w) hfeq
          have hL0 : ((((‖(G z).1‖⁻¹ : ℝ) • innerSL ℝ (G z).1).comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (fderiv ℝ G z))).prod
              ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).comp (fderiv ℝ G z))) w = 0 := by
            apply Prod.ext <;> simp [hker]
          rw [hL0] at hv
          have hR_apply : (((fderiv ℝ F2 (r₀, v₀ 1)).comp ((((r₀⁻¹ : ℝ) • innerSL ℝ u₀).comp euc4FstCLM).prod
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))) w) =
              fderiv ℝ F2 (r₀, v₀ 1) (dr, wv 1) := by
            rw [ContinuousLinearMap.comp_apply]; congr 1; apply Prod.ext
            · simp [dr, wu, div_eq_inv_mul]; left; rfl
            · rfl
          rw [hR_apply] at hv; exact hv.symm
        have hpair0 : (dr, wv 1) = (0, 0) := hF2_bij.1 (hF2_zero.trans (map_zero _).symm)
        have hdr0 : dr = 0 := congrArg Prod.fst hpair0
        have hwv1 : wv 1 = 0 := congrArg Prod.snd hpair0
        have hsc_hd : HasFDerivAt (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 / ‖(euc4ToEuc2Prod q).1‖)
            (fderiv ℝ (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 / ‖(euc4ToEuc2Prod q).1‖) z) z :=
          (((contDiffAt_fst.comp _ hrn_comp).div hnorm_cd hpos.ne').differentiableAt (by simp)).hasFDerivAt
        have hsc_zero : fderiv ℝ (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 / ‖(euc4ToEuc2Prod q).1‖) z w = 0 := by
          have hf1 : HasFDerivAt (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1)
              (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ F2 (r₀, v₀ 1))).comp
                ((((r₀⁻¹ : ℝ) • innerSL ℝ u₀).comp euc4FstCLM).prod
                  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))) z :=
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hRHS_hd
          have hinv_hd := (hasDerivAt_inv hr₀_pos.ne').comp_hasFDerivAt
            (f := fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) z hnorm_hd
          have hdiv := hf1.mul hinv_hd
          have heq_div : (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 / ‖(euc4ToEuc2Prod q).1‖) =
              fun q => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 * (‖(euc4ToEuc2Prod q).1‖)⁻¹ :=
            funext fun q => div_eq_mul_inv _ _
          rw [heq_div]
          change fderiv ℝ ((fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1) *
              ((fun y : ℝ => y⁻¹) ∘ fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖)) z w = 0
          rw [hdiv.fderiv]
          have h2 : r₀⁻¹ * @inner ℝ _ _ u₀ (euc4FstCLM w) = 0 := by
            change r₀⁻¹ * @inner ℝ _ _ u₀ wu = 0
            rw [← div_eq_inv_mul]; exact hdr0
          have hwv1' : (euc4SndCLM w) 1 = 0 := hwv1
          simp [h2, hwv1']; right; change ((fderiv ℝ F2 (r₀, v₀ 1)) 0).1 = 0; simp
        have hG1_hd := hsc_hd.smul (euc2ToComplex_A9.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4FstCLM).hasFDerivAt
        have hG1_comp : HasFDerivAt (fun q : Euc4 => (G q).1) ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (fderiv ℝ G z)) z :=
          (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp z hG_diff.hasFDerivAt
        have hwu : wu = 0 := by
          have h0 := congrArg (fun L : Euc4 →L[ℝ] ℂ => L w) (hG1_hd.unique hG1_comp)
          simp [hsc_zero, hker] at h0
          rcases h0 with (hF0 | hu0) | hw0
          · exact absurd hF0 hrn1_pos.ne'
          · exact absurd hu0 hu_ne
          · exact hw0
        have hwv : wv = 0 := by ext i; fin_cases i <;> simp [hwv0, hwv1]
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
        change euc2ProdToEuc4 (wu, wv) = 0; rw [hwu, hwv]
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [complexTwoSpace])).mp hinj⟩
  have hinj_all : InjOn (p1bStep3_polarCollarMap η ρ sgn) {z : Euc4 | |(euc4ToEuc2Prod z).2 1| ≤ 3 / 2} := by
    intro z₁ hz₁ z₂ hz₂ hEq
    let u₁ := (euc4ToEuc2Prod z₁).1; let v₁ := (euc4ToEuc2Prod z₁).2
    let u₂ := (euc4ToEuc2Prod z₂).1; let v₂ := (euc4ToEuc2Prod z₂).2
    have hre_of : ∀ z : Euc4, (p1bStep3_polarCollarMap η ρ sgn z).2.re = (ρ / 8) * (euc4ToEuc2Prod z).2 0 := fun z => by
      by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2
      · rw [p1bStep3_polarCollarMap_eq_inner hle]
      · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hle)]
    have hv0 : v₁ 0 = v₂ 0 := by
      have hre : (p1bStep3_polarCollarMap η ρ sgn z₁).2.re = (p1bStep3_polarCollarMap η ρ sgn z₂).2.re :=
        congrArg (fun p : complexTwoSpace => p.2.re) hEq
      rw [hre_of z₁, hre_of z₂] at hre
      exact mul_left_cancel₀ (by positivity : ρ / 8 ≠ 0) hre
    have hrn_norm : ∀ z : Euc4, ‖(p1bStep3_polarCollarMap η ρ sgn z).1‖ =
        (p1bStep3_radNorm2D η ρ sgn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1)).1 ∧
        (p1bStep3_polarCollarMap η ρ sgn z).2.im =
        (p1bStep3_radNorm2D η ρ sgn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1)).2 := by
      intro z
      by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2
      · rw [p1bStep3_polarCollarMap_eq_inner hle]
        dsimp only [p1bStep3_radNorm2D]
        rw [p1bStep3_collarChi_zero hη0 hle]
        simp
      · have hgt : 1 - η / 2 < ‖(euc4ToEuc2Prod z).1‖ := lt_of_not_ge hle
        rw [p1bStep3_polarCollarMap_eq_outer hgt]
        refine ⟨?_, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (le_of_lt (hrn_pos _ _ hgt)) (norm_nonneg _)),
          LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖(euc4ToEuc2Prod z).1‖ ≠ 0)]
    have hpair : p1bStep3_radNorm2D η ρ sgn ‖u₁‖ (v₁ 1) = p1bStep3_radNorm2D η ρ sgn ‖u₂‖ (v₂ 1) :=
      Prod.ext ((hrn_norm z₁).1.symm.trans ((congrArg (fun p : complexTwoSpace => ‖p.1‖) hEq).trans (hrn_norm z₂).1))
        ((hrn_norm z₁).2.symm.trans ((congrArg (fun p : complexTwoSpace => p.2.im) hEq).trans (hrn_norm z₂).2))
    obtain ⟨hnorm_eq, hv1⟩ := hRN.1 ‖u₁‖ ‖u₂‖ (v₁ 1) (v₂ 1) hz₁ hz₂ hpair
    have hu_eq : u₁ = u₂ := by
      by_cases h0 : ‖u₁‖ = 0
      · have h1 : u₁ = 0 := norm_eq_zero.mp h0
        have h2 : u₂ = 0 := norm_eq_zero.mp (hnorm_eq.symm.trans h0)
        exact h1.trans h2.symm
      · have hpos1 : 0 < ‖u₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hpos2 : 0 < ‖u₂‖ := hnorm_eq ▸ hpos1
        have h1 := congrArg Prod.fst hEq
        rw [p1bStep3_polarCollarMap_eq_formula_pos hη0 hpos1, p1bStep3_polarCollarMap_eq_formula_pos hη0 hpos2] at h1
        dsimp only at h1
        rw [← hnorm_eq, ← hv1] at h1
        have hrn1_pos' : 0 < (p1bStep3_radNorm2D η ρ sgn ‖u₁‖ (v₁ 1)).1 := by
          by_cases hgt : 1 - η / 2 < ‖u₁‖
          · exact hrn_pos _ _ hgt
          · dsimp only [p1bStep3_radNorm2D]; rw [p1bStep3_collarChi_zero hη0 (le_of_not_gt hgt)]; simpa using hpos1
        exact euc2ToComplex_A9.injective (smul_right_injective ℂ (div_pos hrn1_pos' hpos1).ne' h1)
    have hv_eq : v₁ = v₂ := by ext i; fin_cases i <;> assumption
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hu_eq hv_eq]
  exact ⟨hU_open, fun z hz => (hsm_bij z hz).1.contDiffWithinAt, fun z hz => (hsm_bij z hz).2, hinj_all⟩

end PolarCollarMap

/-! ## Section 2 — Exact `torusBasisAMap` / `torusBasisBMap` ↔ `outletCoordinates` Matching -/

section BasisMatching

private lemma p1bStep3_pinch_rotAnti_eq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_le : ρ ≤ 1 / (16 * Real.pi))
    {v0 : ℝ} (hv0 : |v0| ≤ 1) :
    let lam := 2 * Real.pi * ρ
    have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * v0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; exact p1bStep3_norm_torusAntiE0
    p1bStep3_pinchBridgeCircle lam
      (unitCircleEquivBoundaryS1_A9.symm ⟨rotAngle2D ((1 / 8 : ℝ) * v0) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr hφ⟩) = circleParam ((ρ / 8) * v0) := by
  intro lam hφ
  have hv0_bd : |(1 / 8 : ℝ) * v0| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  have hlam_le : lam ≤ 1 / 8 := by
    dsimp only [lam]
    have h1 : 2 * Real.pi * ρ ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρ_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  have hlam_v0 : |lam * ((1 / 8 : ℝ) * v0)| < Real.pi / 2 := by
    have h1 : |lam * ((1 / 8 : ℝ) * v0)| ≤ (1 / 8) * (1 / 4) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < lam)]
      exact mul_le_mul hlam_le hv0_bd (abs_nonneg _) (by norm_num)
    have := Real.two_le_pi; linarith
  apply oaiCircleBridge_A9_bijective.1
  rw [p1bStep3_oaiCircleBridge_apply_pinchBridge]
  have hre_pos : 0 < (circleParam ((ρ / 8) * v0)).val.re := by
    rw [circleParam_val, Complex.exp_ofReal_mul_I_re]
    refine Real.cos_pos_of_mem_Ioo (abs_lt.mp ?_)
    have harg : 2 * Real.pi * ((ρ / 8) * v0) = lam * ((1 / 8 : ℝ) * v0) := by dsimp [lam]; ring
    rw [harg]; exact hlam_v0
  rw [oaiCircleBridge_A9_eq_neg_of_re_pos hre_pos]
  apply unitCircleEquivBoundaryS1_A9.injective
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  apply Subtype.ext; dsimp only
  rw [circlePinchMap_rotAntiE0 lam hv0_bd, rotAngle2D_torusAntiE0]
  have harg : lam * ((1 / 8 : ℝ) * v0) = 2 * Real.pi * ((ρ / 8) * v0) := by dsimp [lam]; ring
  rw [harg]
  ext i; fin_cases i
  · change -Real.cos _ = -((circleParam _).val.re)
    rw [circleParam_val, Complex.exp_ofReal_mul_I_re]
  · change -Real.sin _ = -((circleParam _).val.im)
    rw [circleParam_val, Complex.exp_ofReal_mul_I_im]

private lemma p1bStep3_radialDir_euc2ToComplex (u : unitCircle) :
    radialDirection (euc2ToComplex_A9 (unitCircleEquivBoundaryS1_A9 u).1) = u := by
  have heq : euc2ToComplex_A9 (unitCircleEquivBoundaryS1_A9 u).1 = u.val := by
    change euc2ToComplex_A9 (euc2ToComplex_A9.symm u.val) = u.val
    exact euc2ToComplex_A9.apply_symm_apply u.val
  rw [heq]; exact radialDirection_at u

/-- When `lam = 2 * π * ρ` (`0 < ρ ≤ 1 / (16 * π)`), `p1bStep3_oaiTorusPinchedMap` sends `torusBasisAMap`
verbatim onto `TorusFactor.first.outletCoordinates ∘ p1bStep3_polarCollarMap η ρ 1`! -/
lemma p1bStep3_oaiTorusPinchedMap_basisA {η ρ : ℝ} (hη0 : 0 < η)
    (hρ0 : 0 < ρ) (hρ_le : ρ ≤ 1 / (16 * Real.pi)) (p : attachingRegion) :
    let lam := 2 * Real.pi * ρ
    let u' : Euc 2 := (unitCircleEquivBoundaryS1_A9 (p1bStep3_pinchBridgeCircle lam
      (unitCircleEquivBoundaryS1_A9.symm ⟨p.1.1.1, p.2⟩))).1
    p1bStep3_oaiTorusPinchedMap lam ρ (torusBasisAMap p) =
      TorusFactor.first.outletCoordinates
        (p1bStep3_polarCollarMap η ρ 1 (euc2ProdToEuc4 (u', p.1.2.1))) := by
  intro lam u'
  have hθ : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; exact p1bStep3_norm_torusAntiE0
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusBaseE0‖ ≤ 1 := by
    rw [norm_rotAngle2D, p1bStep3_norm_torusBaseE0]
  rw [torusBasisAMap, p1bStep3_oaiTorusPinchedMap_torusThickMap hθ hφ hv]
  have hu'_norm : ‖u'‖ = 1 := mem_sphere_zero_iff_norm.mp
    (unitCircleEquivBoundaryS1_A9 (p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨p.1.1.1, p.2⟩))).2
  rw [p1bStep3_polarCollarMap_at_bdy hη0 u' p.1.2.1 hu'_norm]
  have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρ_le (by have := Real.two_le_pi; rw [div_lt_one (by positivity)]; linarith)
  have h1m_pos : 0 < 1 - ρ * Real.cos (p.1.2.1 1 / 8) := by
    have hcos := Real.cos_le_one (p.1.2.1 1 / 8); nlinarith
  have hv0_le : |p.1.2.1 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  have hphi_eq := p1bStep3_pinch_rotAnti_eq hρ0 hρ_le hv0_le
  have hrad : radialDirection ((1 - ρ * Real.cos (p.1.2.1 1 / 8)) • euc2ToComplex_A9 u') =
      p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨p.1.1.1, p.2⟩) := by
    rw [radialDirection_smul h1m_pos]
    exact p1bStep3_radialDir_euc2ToComplex _
  unfold TorusFactor.outletCoordinates TorusFactor.permute TorusFactor.signedDistance
  dsimp only [id_eq]
  rw [hrad, hphi_eq]
  refine Prod.ext rfl ?_
  rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, LinearIsometryEquiv.norm_map, hu'_norm, mul_one]
  apply Complex.ext
  · simp [toComplex, euc2ToComplex_A9, rotAngle2D_torusBaseE0]; left; congr 1; ring
  · simp [toComplex, euc2ToComplex_A9, rotAngle2D_torusBaseE0]; left; congr 1; ring

/-- When `lam = 2 * π * ρ` (`0 < ρ ≤ 1 / (16 * π)`), `p1bStep3_oaiTorusPinchedMap` sends `torusBasisBMap`
verbatim onto `TorusFactor.second.outletCoordinates ∘ p1bStep3_polarCollarMap η ρ (-1)`! -/
lemma p1bStep3_oaiTorusPinchedMap_basisB {η ρ : ℝ} (hη0 : 0 < η)
    (hρ0 : 0 < ρ) (hρ_le : ρ ≤ 1 / (16 * Real.pi)) (p : attachingRegion) :
    let lam := 2 * Real.pi * ρ
    let u' : Euc 2 := (unitCircleEquivBoundaryS1_A9 (p1bStep3_pinchBridgeCircle lam
      (unitCircleEquivBoundaryS1_A9.symm ⟨p.1.1.1, p.2⟩))).1
    p1bStep3_oaiTorusPinchedMap lam ρ (torusBasisBMap p) =
      TorusFactor.second.outletCoordinates
        (p1bStep3_polarCollarMap η ρ (-1) (euc2ProdToEuc4 (u', p.1.2.1))) := by
  intro lam u'
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; exact p1bStep3_norm_torusAntiE0
  have hφ : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusAntiE0‖ ≤ 1 := by
    rw [norm_rotAngle2D, p1bStep3_norm_torusAntiE0]
  rw [torusBasisBMap, p1bStep3_oaiTorusPinchedMap_torusThickMap hθ hφ hv]
  have hu'_norm : ‖u'‖ = 1 := mem_sphere_zero_iff_norm.mp
    (unitCircleEquivBoundaryS1_A9 (p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨p.1.1.1, p.2⟩))).2
  rw [p1bStep3_polarCollarMap_at_bdy hη0 u' p.1.2.1 hu'_norm]
  have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρ_le (by have := Real.two_le_pi; rw [div_lt_one (by positivity)]; linarith)
  have h1m_pos : 0 < 1 - ρ * Real.cos (p.1.2.1 1 / 8) := by
    have hcos := Real.cos_le_one (p.1.2.1 1 / 8); nlinarith
  have hv0_le : |p.1.2.1 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  have htheta_eq := p1bStep3_pinch_rotAnti_eq hρ0 hρ_le hv0_le
  have hrad : radialDirection ((1 - ρ * Real.cos (p.1.2.1 1 / 8)) • euc2ToComplex_A9 u') =
      p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨p.1.1.1, p.2⟩) := by
    rw [radialDirection_smul h1m_pos]
    exact p1bStep3_radialDir_euc2ToComplex _
  unfold TorusFactor.outletCoordinates TorusFactor.permute TorusFactor.signedDistance
  dsimp only [Prod.swap]
  rw [hrad, htheta_eq]
  refine Prod.ext rfl ?_
  rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, LinearIsometryEquiv.norm_map, hu'_norm, mul_one]
  apply Complex.ext
  · simp [toComplex, euc2ToComplex_A9, rotAngle2D_torusAntiE0]; left; congr 1; ring
  · simp [toComplex, euc2ToComplex_A9, rotAngle2D_torusAntiE0]; left; congr 1; ring

end BasisMatching

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_polarCollarMap_contDiff_bij_inj
#print axioms Poincare4DModern.Core.p1bStep3_oaiTorusPinchedMap_basisA
#print axioms Poincare4DModern.Core.p1bStep3_oaiTorusPinchedMap_basisB
