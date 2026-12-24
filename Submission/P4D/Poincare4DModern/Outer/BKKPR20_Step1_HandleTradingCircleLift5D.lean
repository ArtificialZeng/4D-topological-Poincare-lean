import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCircleIsotopy4D
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled 5D Handle Trading — 4D Smooth Circle Isotopy (`2 < 4`, `3 < 4`) & 5D Collar-Twist Lifting

This module complements `BKKPR20_Step1_HandleTradingCircleIsotopy4D`:
1. **Part 1 — Periodic Trigonometric Bumps, Smooth Polar Angle & Periodic Chart Perturbation**:
   - `perBump c δ θ` (`C^∞`, `2π`-periodic, `[0, 1]`, `1` on `|θ - c| ≤ δ/2`, `0` outside `|θ - c| < δ` mod `2π`),
   - `perSinBump c δ θ := Real.sin (θ - c) * perBump c δ θ` (with `∂_θ ≥ cos(δ/2) > 0` on `|θ - c| ≤ δ/2`),
   - `angleOf2 x y` (smooth `arctan` polar-angle atlas on `ℝ² \ {0}` for `2π`-periodic maps),
   - `periodicChartPerturb` (single-chart `C^∞` `2π`-periodic local perturbation with `C¹` stability in `v`).
2. **Part 2 — Homotopy ⇒ Smooth Isotopy of Embedded Circles in 4-Manifolds (`exists_smooth_circle_isotopy_4d`)**:
   Upgrades any continuous `2π`-periodic homotopy in open `U ⊆ M4` between smooth embedded circles
   `γ₀, γ₁` (with `γ₀` bounding a continuous disk in `U`) to a `C^∞` `2π`-periodic isotopy of
   embeddings inside `U`, constant for `t ≤ 1/8` and `t ≥ 7/8`.
3. **Part 3 — 5D Regular-Band Collar-Twist Lifting (`exists_collar_twist_of_level_vf_5d` &
   `exists_collar_twist_of_circle_isotopy_5d`)**:
   Lifts any compactly supported `C^∞` time-dependent vector field on a regular level `M4 ⊆ F⁻¹({s₀})`
   (and directly any smooth circle isotopy) into a 5D collar twist `X_tw` on `[s₀, s₁]` preserving
   `X_tw.lieDeriv F = X.lieDeriv F` identically everywhere and transporting `γ₀` to `γ₁`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Euc 5

/-! ## Part 1 — Periodic Trigonometric Bumps, Smooth Polar Angle & Periodic Chart Perturbation -/

section Part1PeriodicTools

/-- `C^∞` `2π`-periodic bump centered at `c` with inner radius `δ/2` and outer radius `δ` (`0 < δ < π`). -/
def perBump (c δ θ : ℝ) : ℝ :=
  Real.smoothTransition ((Real.cos (θ - c) - Real.cos δ) / (Real.cos (δ / 2) - Real.cos δ))

lemma contDiff_perBump (c δ : ℝ) : ContDiff ℝ ∞ (perBump c δ) := by
  unfold perBump
  exact Real.smoothTransition.contDiff.comp
    (((Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _)

lemma perBump_periodic (c δ θ : ℝ) : perBump c δ (θ + 2 * Real.pi) = perBump c δ θ := by
  unfold perBump
  rw [show θ + 2 * Real.pi - c = (θ - c) + 2 * Real.pi by ring, Real.cos_add_two_pi]

lemma perBump_Icc (c δ θ : ℝ) : perBump c δ θ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma perBump_one_of_abs_le {c δ θ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < Real.pi)
    (hθ : |θ - c| ≤ δ / 2) : perBump c δ θ = 1 := by
  have hden : 0 < Real.cos (δ / 2) - Real.cos δ :=
    sub_pos.mpr (Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, hδ_lt.le⟩ (by linarith))
  have hcos : Real.cos (δ / 2) ≤ Real.cos (θ - c) := by
    rw [← Real.cos_abs (θ - c)]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith⟩ ⟨by linarith, by linarith⟩ hθ
  unfold perBump
  exact Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith))

/-- Reduction of any real `u` modulo `2π` into `[-π, π]`. -/
lemma exists_int_sub_mem_Icc_pi (u : ℝ) :
    ∃ k : ℤ, u - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (-Real.pi) Real.pi := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(u + Real.pi) / (2 * Real.pi)⌋
  refine ⟨k, ?_, ?_⟩
  · have hle : (k : ℝ) ≤ (u + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hmul := (le_div_iff₀ h2pi).mp hle
    linarith
  · have hlt : (u + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul := (div_lt_iff₀ h2pi).mp hlt
    linarith

lemma perBump_zero_of_dist_ge {c δ θ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < Real.pi)
    (hfar : ∀ k : ℤ, δ ≤ |θ - c - (k : ℝ) * (2 * Real.pi)|) : perBump c δ θ = 0 := by
  have hden : 0 < Real.cos (δ / 2) - Real.cos δ :=
    sub_pos.mpr (Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, hδ_lt.le⟩ (by linarith))
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_int_sub_mem_Icc_pi (θ - c)
  let r : ℝ := θ - c - (k : ℝ) * (2 * Real.pi)
  have hcos_eq : Real.cos (θ - c) = Real.cos r := by
    have h1 : θ - c = r + (k : ℝ) * (2 * Real.pi) := by dsimp only [r]; ring
    rw [h1, Real.cos_add_int_mul_two_pi]
  have hr_abs_le : |r| ≤ Real.pi := abs_le.mpr ⟨hk_lo, hk_hi⟩
  have hr_abs_ge : δ ≤ |r| := hfar k
  have hcos_le : Real.cos (θ - c) ≤ Real.cos δ := by
    rw [hcos_eq, ← Real.cos_abs r]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hδ_pos.le, hδ_lt.le⟩ ⟨abs_nonneg r, hr_abs_le⟩ hr_abs_ge
  unfold perBump
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)

/-- `C^∞` `2π`-periodic sine-weighted bump with strictly positive derivative `cos(θ - c)` on `|θ - c| ≤ δ/2`. -/
def perSinBump (c δ θ : ℝ) : ℝ := Real.sin (θ - c) * perBump c δ θ

lemma contDiff_perSinBump (c δ : ℝ) : ContDiff ℝ ∞ (perSinBump c δ) :=
  (Real.contDiff_sin.comp (contDiff_id.sub contDiff_const)).mul (contDiff_perBump c δ)

lemma perSinBump_periodic (c δ θ : ℝ) : perSinBump c δ (θ + 2 * Real.pi) = perSinBump c δ θ := by
  unfold perSinBump
  rw [show θ + 2 * Real.pi - c = (θ - c) + 2 * Real.pi by ring, Real.sin_add_two_pi, perBump_periodic]

lemma perSinBump_zero_of_dist_ge {c δ θ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < Real.pi)
    (hfar : ∀ k : ℤ, δ ≤ |θ - c - (k : ℝ) * (2 * Real.pi)|) : perSinBump c δ θ = 0 := by
  unfold perSinBump; rw [perBump_zero_of_dist_ge hδ_pos hδ_lt hfar, mul_zero]

lemma hasDerivAt_perSinBump_of_abs_lt {c δ θ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < Real.pi)
    (hθ : |θ - c| < δ / 2) : HasDerivAt (perSinBump c δ) (Real.cos (θ - c)) θ := by
  have hev : perSinBump c δ =ᶠ[𝓝 θ] fun s => Real.sin (s - c) := by
    have hopen : IsOpen {s : ℝ | |s - c| < δ / 2} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds hθ] with s hs
    unfold perSinBump
    rw [perBump_one_of_abs_le hδ_pos hδ_lt (le_of_lt hs), mul_one]
  have hd : HasDerivAt (fun s => Real.sin (s - c)) (Real.cos (θ - c)) θ := by
    have h1 := (Real.hasDerivAt_sin (θ - c)).comp θ ((hasDerivAt_id θ).sub_const c)
    simpa [Function.comp_def] using h1
  exact hd.congr_of_eventuallyEq hev

/-- Smooth 1D bump on `ℝ`: `1` on `[a, b]`, `0` outside `(a - r, b + r)` (`r > 0`). -/
def bump1D (a b r t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (a - r)) / r) * (1 - Real.smoothTransition ((t - b) / r))

lemma contDiff_bump1D (a b r : ℝ) : ContDiff ℝ ∞ (bump1D a b r) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const r)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const r)))

lemma bump1D_Icc (a b r t : ℝ) : bump1D a b r t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold bump1D
  have h1 := Real.smoothTransition.nonneg ((t - (a - r)) / r)
  have h2 := Real.smoothTransition.le_one ((t - (a - r)) / r)
  have h3 := Real.smoothTransition.nonneg ((t - b) / r)
  have h4 := Real.smoothTransition.le_one ((t - b) / r)
  exact ⟨mul_nonneg h1 (sub_nonneg.mpr h4), by nlinarith⟩

lemma bump1D_one {a b r t : ℝ} (hr : 0 < r) (ht : t ∈ Set.Icc a b) : bump1D a b r t = 1 := by
  unfold bump1D
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hr).mpr (by linarith [ht.1])),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hr.le),
    sub_zero, mul_one]

lemma bump1D_zero {a b r t : ℝ} (hr : 0 < r) (ht : t ∉ Set.Ioo (a - r) (b + r)) : bump1D a b r t = 0 := by
  unfold bump1D
  by_cases h1 : t ≤ a - r
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le), zero_mul]
  · have h2 : b + r ≤ t := by by_contra hlt; push Not at hlt; exact ht ⟨not_le.mp h1, hlt⟩
    rw [Real.smoothTransition.one_of_one_le (x := (t - b) / r) ((one_le_div hr).mpr (by linarith)), sub_self, mul_zero]

/-- Elementary polar angle on `ℝ² \ {0}` via four `Real.arctan` charts. -/
def angleOf2 (x y : ℝ) : ℝ :=
  if 0 < x then Real.arctan (y / x)
  else if 0 < y then Real.pi / 2 - Real.arctan (x / y)
  else if x < 0 then Real.pi + Real.arctan (y / x)
  else -(Real.pi / 2) - Real.arctan (x / y)

lemma cos_sin_angleOf2 {x y : ℝ} (hne : x ≠ 0 ∨ y ≠ 0) :
    Real.cos (angleOf2 x y) = x / Real.sqrt (x ^ 2 + y ^ 2) ∧
    Real.sin (angleOf2 x y) = y / Real.sqrt (x ^ 2 + y ^ 2) := by
  have hr2 : 0 < x ^ 2 + y ^ 2 := by
    rcases hne with hx | hy
    · linarith [sq_pos_of_ne_zero hx, sq_nonneg y]
    · linarith [sq_pos_of_ne_zero hy, sq_nonneg x]
  have hr_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hr2
  have haux_x : ∀ {a b : ℝ}, a ≠ 0 →
      Real.sqrt (1 + (b / a) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) / |a| := fun {a b} ha => by
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    rw [show 1 + (b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 by field_simp [ha],
      Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
  unfold angleOf2
  split_ifs with hx_pos hy_pos hx_neg
  · have hsq := haux_x (b := y) hx_pos.ne'
    rw [abs_of_pos hx_pos] at hsq
    rw [Real.cos_arctan, Real.sin_arctan, hsq]
    constructor <;> field_simp [hx_pos.ne', hr_pos.ne']
  · have hsq := haux_x (a := y) (b := x) hy_pos.ne'
    rw [abs_of_pos hy_pos, add_comm (y ^ 2) (x ^ 2)] at hsq
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan, hsq]
    constructor
    · field_simp [hy_pos.ne', hr_pos.ne']
    · field_simp [hy_pos.ne', hr_pos.ne']
  · have hsq := haux_x (b := y) hx_neg.ne
    rw [abs_of_neg hx_neg] at hsq
    rw [add_comm Real.pi _, Real.cos_add_pi, Real.sin_add_pi, Real.cos_arctan, Real.sin_arctan, hsq]
    constructor <;> field_simp [hx_neg.ne, hr_pos.ne']
  · have hy_neg : y < 0 := by
      rcases hne with hx | hy
      · exact False.elim (hx (le_antisymm (not_lt.mp hx_pos) (not_lt.mp hx_neg)))
      · exact lt_of_le_of_ne (not_lt.mp hy_pos) hy
    have hsq := haux_x (a := y) (b := x) hy_neg.ne
    rw [abs_of_neg hy_neg, add_comm (y ^ 2) (x ^ 2)] at hsq
    have hcos : Real.cos (-(Real.pi / 2) - Real.arctan (x / y)) = -Real.sin (Real.arctan (x / y)) := by
      rw [show -(Real.pi / 2) - Real.arctan (x / y) = -(Real.arctan (x / y) + Real.pi / 2) by ring,
        Real.cos_neg, Real.cos_add_pi_div_two]
    have hsin : Real.sin (-(Real.pi / 2) - Real.arctan (x / y)) = -Real.cos (Real.arctan (x / y)) := by
      rw [show -(Real.pi / 2) - Real.arctan (x / y) = -(Real.arctan (x / y) + Real.pi / 2) by ring,
        Real.sin_neg, Real.sin_add_pi_div_two]
    rw [hcos, hsin, Real.sin_arctan, Real.cos_arctan, hsq]
    constructor
    · field_simp [hy_neg.ne, hr_pos.ne']
    · field_simp [hy_neg.ne, hr_pos.ne']

lemma exists_int_two_pi_of_cos_sin_eq {θ₁ θ₂ : ℝ}
    (hc : Real.cos θ₁ = Real.cos θ₂) (hs : Real.sin θ₁ = Real.sin θ₂) :
    ∃ k : ℤ, θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
  have hcos_sub : Real.cos (θ₁ - θ₂) = 1 := by
    rw [Real.cos_sub, hc, hs, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq θ₂
  have hsin_sub : Real.sin (θ₁ - θ₂) = 0 := by
    have hsq : Real.sin (θ₁ - θ₂) ^ 2 = 0 := by
      have := Real.cos_sq_add_sin_sq (θ₁ - θ₂); rw [hcos_sub] at this; linarith
    exact sq_eq_zero_iff.mp hsq
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin_sub
  rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k, ?_⟩
    have hm' : (m : ℝ) = 2 * (k : ℝ) := by rw [hk]; push_cast; ring
    rw [hm'] at hm
    linarith
  · exfalso
    have hm_eq : (m : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) + Real.pi := by rw [hk]; push_cast; ring
    rw [← hm, hm_eq, Real.cos_add_pi,
      show (k : ℝ) * (2 * Real.pi) = 0 + (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero] at hcos_sub
    norm_num at hcos_sub

lemma periodic_eq_of_cos_sin_eq {α : Type*} {g : ℝ → α}
    (hper : ∀ θ, g (θ + 2 * Real.pi) = g θ) {θ₁ θ₂ : ℝ}
    (hc : Real.cos θ₁ = Real.cos θ₂) (hs : Real.sin θ₁ = Real.sin θ₂) :
    g θ₁ = g θ₂ := by
  obtain ⟨k, rfl⟩ := exists_int_two_pi_of_cos_sin_eq hc hs
  have hshift : ∀ (m : ℤ) (θ : ℝ), g (θ + (m : ℝ) * (2 * Real.pi)) = g θ := by
    intro m
    induction m using Int.induction_on with
    | zero => intro θ; simp
    | succ n ih =>
      intro θ
      rw [show θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) = (θ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring]
      rw [hper, ih]
    | pred n ih =>
      intro θ
      have h1 := hper (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
      rw [show θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring] at h1
      rw [← h1, ih]
  exact hshift k θ₂

/-- Near ANY `(x₀, y₀) ≠ (0, 0)`, there is a `C^∞` angle function `α : ℝ × ℝ → ℝ` on an open
neighborhood `O` such that `cos (α p) = p.1 / √(p.1² + p.2²)` and `sin (α p) = p.2 / √(p.1² + p.2²)`. -/
lemma exists_local_smooth_angle {x₀ y₀ : ℝ} (hne : x₀ ≠ 0 ∨ y₀ ≠ 0) :
    ∃ (O : Set (ℝ × ℝ)) (α : ℝ × ℝ → ℝ),
      IsOpen O ∧ (x₀, y₀) ∈ O ∧ ContDiffOn ℝ ∞ α O ∧
      ∀ p ∈ O, (p.1 ≠ 0 ∨ p.2 ≠ 0) ∧
        Real.cos (α p) = p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ∧
        Real.sin (α p) = p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
  have haux_x : ∀ {a b : ℝ}, a ≠ 0 →
      Real.sqrt (1 + (b / a) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) / |a| := fun {a b} ha => by
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    rw [show 1 + (b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 by field_simp [ha],
      Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
  by_cases hx_pos : 0 < x₀
  · refine ⟨{p : ℝ × ℝ | 0 < p.1}, fun p => Real.arctan (p.2 / p.1),
      isOpen_lt continuous_const continuous_fst, hx_pos, ?_, ?_⟩
    · refine Real.contDiff_arctan.comp_contDiffOn ?_
      exact contDiffOn_snd.div contDiffOn_fst fun p hp => (show 0 < p.1 from hp).ne'
    · intro p hp
      have hxp : 0 < p.1 := hp
      have hr : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hsq := haux_x (b := p.2) hxp.ne'
      rw [abs_of_pos hxp] at hsq
      refine ⟨Or.inl hxp.ne', ?_, ?_⟩
      · dsimp only; rw [Real.cos_arctan, hsq]; field_simp [hxp.ne', hr.ne']
      · dsimp only; rw [Real.sin_arctan, hsq]; field_simp [hxp.ne', hr.ne']
  · by_cases hy_pos : 0 < y₀
    · refine ⟨{p : ℝ × ℝ | 0 < p.2}, fun p => Real.pi / 2 - Real.arctan (p.1 / p.2),
        isOpen_lt continuous_const continuous_snd, hy_pos, ?_, ?_⟩
      · refine contDiffOn_const.sub (Real.contDiff_arctan.comp_contDiffOn ?_)
        exact contDiffOn_fst.div contDiffOn_snd fun p hp => (show 0 < p.2 from hp).ne'
      · intro p hp
        have hyp : 0 < p.2 := hp
        have hr : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hsq := haux_x (a := p.2) (b := p.1) hyp.ne'
        rw [abs_of_pos hyp, add_comm (p.2 ^ 2) (p.1 ^ 2)] at hsq
        refine ⟨Or.inr hyp.ne', ?_, ?_⟩
        · dsimp only; rw [Real.cos_pi_div_two_sub, Real.sin_arctan, hsq]; field_simp [hyp.ne', hr.ne']
        · dsimp only; rw [Real.sin_pi_div_two_sub, Real.cos_arctan, hsq]; field_simp [hyp.ne', hr.ne']
    · by_cases hx_neg : x₀ < 0
      · refine ⟨{p : ℝ × ℝ | p.1 < 0}, fun p => Real.pi + Real.arctan (p.2 / p.1),
          isOpen_lt continuous_fst continuous_const, hx_neg, ?_, ?_⟩
        · refine contDiffOn_const.add (Real.contDiff_arctan.comp_contDiffOn ?_)
          exact contDiffOn_snd.div contDiffOn_fst fun p hp => (show p.1 < 0 from hp).ne
        · intro p hp
          have hxn : p.1 < 0 := hp
          have hr : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) :=
            Real.sqrt_pos.mpr (by linarith [sq_pos_of_ne_zero hxn.ne, sq_nonneg p.2])
          have hsq := haux_x (b := p.2) hxn.ne
          rw [abs_of_neg hxn] at hsq
          refine ⟨Or.inl hxn.ne, ?_, ?_⟩
          · dsimp only; rw [add_comm Real.pi _, Real.cos_add_pi, Real.cos_arctan, hsq]; field_simp [hxn.ne, hr.ne']
          · dsimp only; rw [add_comm Real.pi _, Real.sin_add_pi, Real.sin_arctan, hsq]; field_simp [hxn.ne, hr.ne']
      · have hy_neg : y₀ < 0 := by
          rcases hne with hx | hy
          · exact False.elim (hx (le_antisymm (not_lt.mp hx_pos) (not_lt.mp hx_neg)))
          · exact lt_of_le_of_ne (not_lt.mp hy_pos) hy
        refine ⟨{p : ℝ × ℝ | p.2 < 0}, fun p => -(Real.pi / 2) - Real.arctan (p.1 / p.2),
          isOpen_lt continuous_snd continuous_const, hy_neg, ?_, ?_⟩
        · refine contDiffOn_const.sub (Real.contDiff_arctan.comp_contDiffOn ?_)
          exact contDiffOn_fst.div contDiffOn_snd fun p hp => (show p.2 < 0 from hp).ne
        · intro p hp
          have hyn : p.2 < 0 := hp
          have hr : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) :=
            Real.sqrt_pos.mpr (by linarith [sq_pos_of_ne_zero hyn.ne, sq_nonneg p.1])
          have hsq := haux_x (a := p.2) (b := p.1) hyn.ne
          rw [abs_of_neg hyn, add_comm (p.2 ^ 2) (p.1 ^ 2)] at hsq
          have hcos : Real.cos (-(Real.pi / 2) - Real.arctan (p.1 / p.2)) = -Real.sin (Real.arctan (p.1 / p.2)) := by
            rw [show -(Real.pi / 2) - Real.arctan (p.1 / p.2) = -(Real.arctan (p.1 / p.2) + Real.pi / 2) by ring,
              Real.cos_neg, Real.cos_add_pi_div_two]
          have hsin : Real.sin (-(Real.pi / 2) - Real.arctan (p.1 / p.2)) = -Real.cos (Real.arctan (p.1 / p.2)) := by
            rw [show -(Real.pi / 2) - Real.arctan (p.1 / p.2) = -(Real.arctan (p.1 / p.2) + Real.pi / 2) by ring,
              Real.sin_neg, Real.sin_add_pi_div_two]
          refine ⟨Or.inr hyn.ne, ?_, ?_⟩
          · dsimp only; rw [hcos, Real.sin_arctan, hsq]; field_simp [hyn.ne, hr.ne']
          · dsimp only; rw [hsin, Real.cos_arctan, hsq]; field_simp [hyn.ne, hr.ne']

/-- Single-chart `C^∞` `2π`-periodic perturbation of a smooth `2π`-periodic homotopy `H : ℝ → ℝ → M4`
by `φ(t, θ) • v` inside a maximal-atlas chart `e`, where `φ` vanishes outside a closed periodic
region `S_supp` on which `H` stays strictly inside `e.source`! -/
lemma exists_periodic_chart_perturb_family_4d
    {M4 : Type} [MetricSpace M4] [ChartedSpace Euc4 M4] [IsManifold (𝓘(ℝ, Euc4)) ∞ M4]
    {H : ℝ → ℝ → M4}
    (hH_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry H))
    (hH_per : ∀ t θ, H t (θ + 2 * Real.pi) = H t θ)
    {e : OpenPartialHomeomorph M4 Euc4}
    (he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4)
    {t₁ t₂ θ₀ δ_θ : ℝ} (ht12 : t₁ < t₂) (hδ_pos : 0 < δ_θ) (hδ_lt : δ_θ < Real.pi)
    (hsrc_box : ∀ t ∈ Set.Icc t₁ t₂, ∀ θ ∈ Set.Icc (θ₀ - δ_θ) (θ₀ + δ_θ), H t θ ∈ e.source)
    {φ : ℝ → ℝ → ℝ}
    (hφ_sm : ContDiff ℝ ∞ (Function.uncurry φ))
    (hφ_per : ∀ t θ, φ t (θ + 2 * Real.pi) = φ t θ)
    (hφ_supp : ∀ t θ, (t ∉ Set.Ioo t₁ t₂ ∨ ∀ k : ℤ, δ_θ ≤ |θ - θ₀ - (k : ℝ) * (2 * Real.pi)|) → φ t θ = 0) :
    ∃ (ε_v : ℝ) (Hv : Euc4 → ℝ → ℝ → M4),
      0 < ε_v ∧
      (∀ t θ, Hv 0 t θ = H t θ) ∧
      (∀ v, ‖v‖ < ε_v → ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry (Hv v))) ∧
      (∀ v t θ, Hv v t (θ + 2 * Real.pi) = Hv v t θ) ∧
      (∀ v t θ, φ t θ = 0 → Hv v t θ = H t θ) ∧
      (∀ v, ‖v‖ < ε_v → ∀ t ∈ Set.Icc t₁ t₂, ∀ θ ∈ Set.Icc (θ₀ - δ_θ) (θ₀ + δ_θ),
        Hv v t θ ∈ e.source ∧ e (Hv v t θ) = e (H t θ) + φ t θ • v) ∧
      ContinuousOn (fun p : Euc4 × ℝ × ℝ => Hv p.1 p.2.1 p.2.2) (Metric.ball (0 : Euc4) ε_v ×ˢ Set.univ) ∧
      (∀ (ch : OpenPartialHomeomorph M4 Euc4), ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 →
        ∀ (K : Set (ℝ × ℝ)), IsCompact K → (∀ q ∈ K, H q.1 q.2 ∈ ch.source) →
          ∃ ε_ch > 0, ε_ch ≤ ε_v ∧
            (∀ v, ‖v‖ < ε_ch → ∀ q ∈ K, Hv v q.1 q.2 ∈ ch.source) ∧
            ContinuousOn (fun p : Euc4 × ℝ × ℝ => deriv (fun s => ch (Hv p.1 p.2.1 s)) p.2.2)
              (Metric.ball (0 : Euc4) ε_ch ×ˢ K)) := by
  classical
  let K_box : Set (ℝ × ℝ) := Set.Icc t₁ t₂ ×ˢ Set.Icc (θ₀ - δ_θ) (θ₀ + δ_θ)
  have hKbox_cpt : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  -- Bound `|φ|` on compact `K_box` and find positive distance from `e '' H '' K_box` to `e.targetᶜ`!
  have hφ_bdd : ∃ M_φ : ℝ, 0 < M_φ ∧ ∀ q ∈ K_box, |φ q.1 q.2| ≤ M_φ := by
    obtain ⟨q₀, _, hmax⟩ := hKbox_cpt.exists_isMaxOn
      ⟨(t₁, θ₀), ⟨le_rfl, ht12.le⟩, ⟨by linarith, by linarith⟩⟩
      (continuous_abs.comp hφ_sm.continuous).continuousOn
    exact ⟨|φ q₀.1 q₀.2| + 1, by positivity, fun q hq => by
      have hm : |φ q.1 q.2| ≤ |φ q₀.1 q₀.2| := hmax hq
      linarith⟩
  obtain ⟨M_φ, hMφ_pos, hMφ_le⟩ := hφ_bdd
  have heH_cont : ContinuousOn (fun q : ℝ × ℝ => e (H q.1 q.2)) K_box :=
    e.continuousOn.comp hH_sm.continuous.continuousOn fun q hq => hsrc_box q.1 hq.1 q.2 hq.2
  have hK_img_cpt : IsCompact ((fun q : ℝ × ℝ => e (H q.1 q.2)) '' K_box) :=
    hKbox_cpt.image_of_continuousOn heH_cont
  have hK_img_sub : (fun q : ℝ × ℝ => e (H q.1 q.2)) '' K_box ⊆ e.target := by
    rintro _ ⟨q, hq, rfl⟩; exact e.map_source (hsrc_box q.1 hq.1 q.2 hq.2)
  have hmargin : ∃ r_t > 0, ∀ q ∈ K_box, Metric.ball (e (H q.1 q.2)) r_t ⊆ e.target := by
    obtain ⟨r_t, hr_pos, hr_sub⟩ := hK_img_cpt.exists_thickening_subset_open e.open_target hK_img_sub
    refine ⟨r_t, hr_pos, fun q hq y hy => hr_sub ?_⟩
    rw [Metric.mem_thickening_iff]
    exact ⟨e (H q.1 q.2), ⟨q, hq, rfl⟩, hy⟩
  obtain ⟨r_t, hrt_pos, hrt_sub⟩ := hmargin
  let ε_v : ℝ := r_t / (2 * M_φ)
  have hεv_pos : 0 < ε_v := by positivity
  -- Helper: periodic membership in `K_box`!
  let inPerBox : ℝ × ℝ → Prop := fun q =>
    q.1 ∈ Set.Icc t₁ t₂ ∧ ∃ k : ℤ, q.2 - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (θ₀ - δ_θ) (θ₀ + δ_θ)
  have hper_shift_H : ∀ t θ (k : ℤ), H t (θ - (k : ℝ) * (2 * Real.pi)) = H t θ := fun t θ k => by
    have h1 := periodic_eq_of_cos_sin_eq (hH_per t) (θ₁ := θ - (k : ℝ) * (2 * Real.pi)) (θ₂ := θ)
      (by rw [show θ - (k : ℝ) * (2 * Real.pi) = θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
            Real.cos_add_int_mul_two_pi])
      (by rw [show θ - (k : ℝ) * (2 * Real.pi) = θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
            Real.sin_add_int_mul_two_pi])
    exact h1
  have hper_shift_φ : ∀ t θ (k : ℤ), φ t (θ - (k : ℝ) * (2 * Real.pi)) = φ t θ := fun t θ k =>
    periodic_eq_of_cos_sin_eq (hφ_per t)
      (by rw [show θ - (k : ℝ) * (2 * Real.pi) = θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
            Real.cos_add_int_mul_two_pi])
      (by rw [show θ - (k : ℝ) * (2 * Real.pi) = θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
            Real.sin_add_int_mul_two_pi])
  have hinPerBox_src : ∀ q, inPerBox q → H q.1 q.2 ∈ e.source := fun q ⟨ht, k, hk⟩ => by
    rw [← hper_shift_H q.1 q.2 k]; exact hsrc_box q.1 ht _ hk
  have hinPerBox_tgt : ∀ v, ‖v‖ < ε_v → ∀ q, inPerBox q → e (H q.1 q.2) + φ q.1 q.2 • v ∈ e.target := by
    intro v hv q ⟨ht, k, hk⟩
    have hEqH : H q.1 q.2 = H q.1 (q.2 - (k : ℝ) * (2 * Real.pi)) := (hper_shift_H q.1 q.2 k).symm
    have hEqφ : φ q.1 q.2 = φ q.1 (q.2 - (k : ℝ) * (2 * Real.pi)) := (hper_shift_φ q.1 q.2 k).symm
    rw [hEqH, hEqφ]
    apply hrt_sub (q.1, q.2 - (k : ℝ) * (2 * Real.pi)) ⟨ht, hk⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hM := hMφ_le (q.1, q.2 - (k : ℝ) * (2 * Real.pi)) ⟨ht, hk⟩
    have hlt : M_φ * ‖v‖ < r_t / 2 := by
      have : ‖v‖ < r_t / (2 * M_φ) := hv
      rw [lt_div_iff₀ (by positivity)] at this; linarith
    nlinarith [norm_nonneg v]
  let Hv : Euc4 → ℝ → ℝ → M4 := fun v t θ =>
    if inPerBox (t, θ) then e.symm (e (H t θ) + φ t θ • v) else H t θ
  -- Crucial: outside `inPerBox`, `φ t θ = 0`!
  have hφ_zero_out : ∀ q, ¬ inPerBox q → φ q.1 q.2 = 0 := fun q hnot => by
    apply hφ_supp q.1 q.2
    by_cases ht : q.1 ∈ Set.Ioo t₁ t₂
    · right; intro k
      by_contra hlt; push Not at hlt
      apply hnot; refine ⟨⟨ht.1.le, ht.2.le⟩, k, ?_⟩
      have habs := abs_lt.mp hlt
      exact ⟨by linarith, by linarith⟩
    · exact Or.inl ht
  -- Even better: `Hv` agrees with `e.symm (e (H t θ) + φ t θ • v)` on an OPEN neighborhood of `inPerBox`
  -- and equals `H t θ` on the open set `{q | ¬ inPerBox q}` (Wait: `inPerBox` is CLOSED and `Hv` agrees on boundary!).
  have hHv_eq_chart_nhd : ∀ q, inPerBox q → ∃ O_q : Set (ℝ × ℝ), IsOpen O_q ∧ q ∈ O_q ∧
      (∀ z ∈ O_q, H z.1 z.2 ∈ e.source) ∧
      (∀ v, ‖v‖ < ε_v → ∀ z ∈ O_q, e (H z.1 z.2) + φ z.1 z.2 • v ∈ e.target ∧
        Hv v z.1 z.2 = e.symm (e (H z.1 z.2) + φ z.1 z.2 • v)) := by
    intro q hq
    have hsrc_q : H q.1 q.2 ∈ e.source := hinPerBox_src q hq
    -- Shrink `O_q` around `q` so `e (H z.1 z.2)` is close to `e (H q.1 q.2)` and `|φ z.1 z.2| < 3/2 M_φ`!
    rcases hq with ⟨ht, k, hk⟩
    have hEqH : H q.1 q.2 = H q.1 (q.2 - (k : ℝ) * (2 * Real.pi)) := (hper_shift_H q.1 q.2 k).symm
    have hEqφ : φ q.1 q.2 = φ q.1 (q.2 - (k : ℝ) * (2 * Real.pi)) := (hper_shift_φ q.1 q.2 k).symm
    have hO1 : IsOpen ((Function.uncurry H) ⁻¹' e.source) := e.open_source.preimage hH_sm.continuous
    have hO2 : IsOpen (((Function.uncurry H) ⁻¹' e.source) ∩
        (fun z : ℝ × ℝ => e (H z.1 z.2)) ⁻¹' Metric.ball (e (H q.1 q.2)) (r_t / 4)) :=
      (e.continuousOn.comp hH_sm.continuous.continuousOn fun _ hz => hz).isOpen_inter_preimage hO1 Metric.isOpen_ball
    have hO3 : IsOpen {z : ℝ × ℝ | |φ z.1 z.2| < 3 * M_φ / 2} :=
      isOpen_lt (continuous_abs.comp hφ_sm.continuous) continuous_const
    let O_q := (((Function.uncurry H) ⁻¹' e.source) ∩
        (fun z : ℝ × ℝ => e (H z.1 z.2)) ⁻¹' Metric.ball (e (H q.1 q.2)) (r_t / 4)) ∩
        {z : ℝ × ℝ | |φ z.1 z.2| < 3 * M_φ / 2}
    refine ⟨O_q, hO2.inter hO3, ⟨⟨hsrc_q, Metric.mem_ball_self (by positivity)⟩, ?_⟩, fun z hz => hz.1.1, ?_⟩
    · change |φ q.1 q.2| < 3 * M_φ / 2
      rw [hEqφ]; linarith [hMφ_le (q.1, q.2 - (k : ℝ) * (2 * Real.pi)) ⟨ht, hk⟩]
    · intro v hv z hz
      have htgt_z : e (H z.1 z.2) + φ z.1 z.2 • v ∈ e.target := by
        have hd1 : dist (e (H z.1 z.2)) (e (H q.1 (q.2 - (k : ℝ) * (2 * Real.pi)))) < r_t / 4 := by
          rw [← hEqH]; exact hz.1.2
        have hd2 : ‖φ z.1 z.2 • v‖ < 3 * r_t / 4 := by
          rw [norm_smul, Real.norm_eq_abs]
          have hφz : |φ z.1 z.2| < 3 * M_φ / 2 := hz.2
          have hlt : M_φ * ‖v‖ < r_t / 2 := by
            have : ‖v‖ < r_t / (2 * M_φ) := hv
            rw [lt_div_iff₀ (by positivity)] at this; linarith
          nlinarith [abs_nonneg (φ z.1 z.2), norm_nonneg v]
        apply hrt_sub (q.1, q.2 - (k : ℝ) * (2 * Real.pi)) ⟨ht, hk⟩
        rw [Metric.mem_ball]
        calc dist (e (H z.1 z.2) + φ z.1 z.2 • v) (e (H q.1 (q.2 - (k : ℝ) * (2 * Real.pi))))
            ≤ dist (e (H z.1 z.2) + φ z.1 z.2 • v) (e (H z.1 z.2)) +
              dist (e (H z.1 z.2)) (e (H q.1 (q.2 - (k : ℝ) * (2 * Real.pi)))) := dist_triangle _ _ _
          _ = ‖φ z.1 z.2 • v‖ + dist (e (H z.1 z.2)) (e (H q.1 (q.2 - (k : ℝ) * (2 * Real.pi)))) := by
              rw [dist_eq_norm, add_sub_cancel_left]
          _ < 3 * r_t / 4 + r_t / 4 := add_lt_add hd2 hd1
          _ = r_t := by ring
      refine ⟨htgt_z, ?_⟩
      dsimp only [Hv]; split_ifs with hzin
      · rfl
      · have hsrc : H z.1 z.2 ∈ e.source := hz.1.1
        rw [hφ_zero_out z hzin, zero_smul, add_zero, e.left_inv hsrc]
  have hinPerBox_closed : IsClosed {q : ℝ × ℝ | inPerBox q} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro q hq
    have hq_not : ¬ inPerBox q := hq
    by_cases ht : q.1 ∈ Set.Icc t₁ t₂
    · -- `q.2` is at positive distance from `⋃ k : ℤ, [θ₀ - δ_θ + 2πk, θ₀ + δ_θ + 2πk]`!
      obtain ⟨k₀, hk₀_lo, hk₀_hi⟩ := exists_int_sub_mem_Icc_pi (q.2 - θ₀)
      let r := q.2 - θ₀ - (k₀ : ℝ) * (2 * Real.pi)
      have hr_gt : δ_θ < |r| := by
        by_contra hle; push Not at hle
        apply hq_not; refine ⟨ht, k₀, ?_⟩
        have habs := abs_le.mp hle
        exact ⟨by dsimp only [r] at habs; linarith, by dsimp only [r] at habs; linarith⟩
      let ρ := min ((|r| - δ_θ) / 2) ((Real.pi - δ_θ) / 2)
      have hρ_pos : 0 < ρ := lt_min (by linarith) (by linarith)
      refine mem_nhds_iff.mpr ⟨Set.univ ×ˢ Metric.ball q.2 ρ, ?_, isOpen_univ.prod Metric.isOpen_ball,
        ⟨Set.mem_univ _, Metric.mem_ball_self hρ_pos⟩⟩
      intro z hz hzin
      rcases hzin with ⟨_, k, hk⟩
      have hdist : |z.2 - q.2| < ρ := by simpa [Metric.mem_ball, Real.dist_eq] using hz.2
      have hρ1 : ρ ≤ (|r| - δ_θ) / 2 := min_le_left _ _
      have hρ2 : ρ ≤ (Real.pi - δ_θ) / 2 := min_le_right _ _
      by_cases hk_eq : k = k₀
      · subst hk_eq
        have hz_abs : |z.2 - θ₀ - (k : ℝ) * (2 * Real.pi)| ≤ δ_θ := abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
        have htri : |r| ≤ |z.2 - q.2| + |z.2 - θ₀ - (k : ℝ) * (2 * Real.pi)| := by
          have : r = -(z.2 - q.2) + (z.2 - θ₀ - (k : ℝ) * (2 * Real.pi)) := by dsimp only [r]; ring
          calc |r| = |-(z.2 - q.2) + (z.2 - θ₀ - (k : ℝ) * (2 * Real.pi))| := by rw [this]
            _ ≤ |-(z.2 - q.2)| + |z.2 - θ₀ - (k : ℝ) * (2 * Real.pi)| := abs_add_le _ _
            _ = |z.2 - q.2| + |z.2 - θ₀ - (k : ℝ) * (2 * Real.pi)| := by rw [abs_neg]
        linarith
      · have hne_int : (1 : ℝ) ≤ |(k : ℝ) - (k₀ : ℝ)| := by
          have h1 : (1 : ℤ) ≤ |k - k₀| := Int.one_le_abs (sub_ne_zero.mpr hk_eq)
          exact_mod_cast h1
        have hsep : 2 * Real.pi ≤ |((k : ℝ) - (k₀ : ℝ)) * (2 * Real.pi)| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; nlinarith [Real.pi_pos]
        have hz_abs : |z.2 - θ₀ - (k : ℝ) * (2 * Real.pi)| ≤ δ_θ := abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
        have hr_le : |r| ≤ Real.pi := abs_le.mpr ⟨hk₀_lo, hk₀_hi⟩
        have htri : |((k : ℝ) - (k₀ : ℝ)) * (2 * Real.pi)| ≤
            |r| + |z.2 - q.2| + |z.2 - θ₀ - (k : ℝ) * (2 * Real.pi)| := by
          have hEq : ((k : ℝ) - (k₀ : ℝ)) * (2 * Real.pi) =
              r + (z.2 - q.2) - (z.2 - θ₀ - (k : ℝ) * (2 * Real.pi)) := by dsimp only [r]; ring
          rw [hEq]
          calc |r + (z.2 - q.2) - (z.2 - θ₀ - (k : ℝ) * (2 * Real.pi))|
              ≤ |r + (z.2 - q.2)| + |z.2 - θ₀ - (k : ℝ) * (2 * Real.pi)| := abs_sub _ _
            _ ≤ |r| + |z.2 - q.2| + |z.2 - θ₀ - (k : ℝ) * (2 * Real.pi)| := by linarith [abs_add_le r (z.2 - q.2)]
        linarith
    · refine mem_nhds_iff.mpr ⟨(Set.Icc t₁ t₂)ᶜ ×ˢ Set.univ, fun z hz hzin => hz.1 hzin.1,
        isClosed_Icc.isOpen_compl.prod isOpen_univ, ⟨ht, Set.mem_univ _⟩⟩
  refine ⟨ε_v, Hv, hεv_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t θ; dsimp only [Hv]; split_ifs with h
    · rw [smul_zero, add_zero, e.left_inv (hinPerBox_src (t, θ) h)]
    · rfl
  · intro v hv q
    by_cases hq : inPerBox q
    · obtain ⟨O_q, hOq_open, hq_Oq, hOq_src, hOq_eq⟩ := hHv_eq_chart_nhd q hq
      have hhe_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (fun z : ℝ × ℝ => e (H z.1 z.2)) q :=
        ((contMDiffOn_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_source.mem_nhds (hOq_src q hq_Oq))).comp q (hH_sm q)
      have hsum_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞
          (fun z : ℝ × ℝ => e (H z.1 z.2) + φ z.1 z.2 • v) q :=
        hhe_sm.add ((hφ_sm.contDiffAt.contMDiffAt.comp q (contMDiffAt_fst.prodMk_space contMDiffAt_snd)).smul contMDiffAt_const)
      have hcomp_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞
          (fun z : ℝ × ℝ => e.symm (e (H z.1 z.2) + φ z.1 z.2 • v)) q :=
        ((contMDiffOn_symm_of_mem_maximalAtlas he_ma).contMDiffAt
          (e.open_target.mem_nhds (hOq_eq v hv q hq_Oq).1)).comp q hsum_sm
      exact hcomp_sm.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hOq_open.mem_nhds hq_Oq) fun z hz => (hOq_eq v hv z hz).2)
    · refine (hH_sm q).congr_of_eventuallyEq ?_
      filter_upwards [hinPerBox_closed.isOpen_compl.mem_nhds hq] with z hz
      change Hv v z.1 z.2 = H z.1 z.2
      dsimp only [Hv]; simp only [show ¬ inPerBox (z.1, z.2) from hz, ↓reduceIte]
  · intro v t θ
    have hiff : inPerBox (t, θ + 2 * Real.pi) ↔ inPerBox (t, θ) := by
      constructor
      · rintro ⟨ht, k, hk⟩
        refine ⟨ht, k - 1, ?_⟩
        have heq : θ - ((k - 1 : ℤ) : ℝ) * (2 * Real.pi) = θ + 2 * Real.pi - (k : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [heq]; exact hk
      · rintro ⟨ht, k, hk⟩
        refine ⟨ht, k + 1, ?_⟩
        have heq : θ + 2 * Real.pi - ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) = θ - (k : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [heq]; exact hk
    dsimp only [Hv]; simp only [hiff, hH_per, hφ_per]
  · intro v t θ hφ0
    dsimp only [Hv]; split_ifs with h
    · rw [hφ0, zero_smul, add_zero, e.left_inv (hinPerBox_src (t, θ) h)]
    · rfl
  · intro v hv t ht θ hθ
    have hq : inPerBox (t, θ) := ⟨ht, 0, by simpa using hθ⟩
    have htgt : e (H t θ) + φ t θ • v ∈ e.target := hinPerBox_tgt v hv (t, θ) hq
    have heq : Hv v t θ = e.symm (e (H t θ) + φ t θ • v) := by dsimp only [Hv]; simp only [hq, ↓reduceIte]
    rw [heq]
    exact ⟨e.map_target htgt, e.right_inv htgt⟩
  · -- Joint continuity of `(v, t, θ) ↦ Hv v t θ` on `ball 0 ε_v ×ˢ univ`!
    intro ⟨v, t, θ⟩ hp
    have hv : ‖v‖ < ε_v := by simpa [Metric.mem_ball, dist_zero_right] using hp.1
    by_cases hq : inPerBox (t, θ)
    · obtain ⟨O_q, hOq_open, hq_Oq, hOq_src, hOq_eq⟩ := hHv_eq_chart_nhd (t, θ) hq
      have hhe_c : ContinuousAt (fun p : Euc4 × ℝ × ℝ => e (H p.2.1 p.2.2)) (v, t, θ) :=
        ContinuousAt.comp (g := e) (f := fun p : Euc4 × ℝ × ℝ => H p.2.1 p.2.2)
          (e.continuousOn.continuousAt (e.open_source.mem_nhds (hOq_src (t, θ) hq_Oq)))
          (hH_sm.continuous.comp continuous_snd).continuousAt
      have hsum_c : ContinuousAt (fun p : Euc4 × ℝ × ℝ => e (H p.2.1 p.2.2) + φ p.2.1 p.2.2 • p.1) (v, t, θ) :=
        hhe_c.add ((hφ_sm.continuous.comp continuous_snd).continuousAt.smul continuous_fst.continuousAt)
      have hcomp_c : ContinuousAt (fun p : Euc4 × ℝ × ℝ => e.symm (e (H p.2.1 p.2.2) + φ p.2.1 p.2.2 • p.1)) (v, t, θ) :=
        ContinuousAt.comp (g := e.symm) (f := fun p : Euc4 × ℝ × ℝ => e (H p.2.1 p.2.2) + φ p.2.1 p.2.2 • p.1)
          (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (hOq_eq v hv (t, θ) hq_Oq).1)) hsum_c
      have hev : (fun p : Euc4 × ℝ × ℝ => Hv p.1 p.2.1 p.2.2) =ᶠ[𝓝 (v, t, θ)]
          fun p => e.symm (e (H p.2.1 p.2.2) + φ p.2.1 p.2.2 • p.1) := by
        filter_upwards [(Metric.isOpen_ball.prod hOq_open).mem_nhds ⟨hp.1, hq_Oq⟩] with p hp'
        exact (hOq_eq p.1 (by simpa [Metric.mem_ball, dist_zero_right] using hp'.1) p.2 hp'.2).2
      exact (hcomp_c.congr hev.symm).continuousWithinAt
    · have hev : (fun p : Euc4 × ℝ × ℝ => Hv p.1 p.2.1 p.2.2) =ᶠ[𝓝 (v, t, θ)] fun p => H p.2.1 p.2.2 := by
        filter_upwards [(isOpen_univ.prod hinPerBox_closed.isOpen_compl).mem_nhds ⟨Set.mem_univ v, hq⟩] with p hp'
        dsimp only [Hv]; simp only [show ¬ inPerBox (p.2.1, p.2.2) from hp'.2, ↓reduceIte]
      exact ((hH_sm.continuous.comp continuous_snd).continuousAt.congr hev.symm).continuousWithinAt
  · -- Joint `C¹` continuity of `deriv (s ↦ ch (Hv v t s)) θ` on `ball 0 ε_ch ×ˢ K`!
    intro ch hch_ma K hK_cpt hK_src
    have hcont_all : ContinuousOn (fun p : Euc4 × ℝ × ℝ => Hv p.1 p.2.1 p.2.2) (Metric.ball (0 : Euc4) ε_v ×ˢ Set.univ) := by
      intro ⟨v, t, θ⟩ hp
      have hv : ‖v‖ < ε_v := by simpa [Metric.mem_ball, dist_zero_right] using hp.1
      by_cases hq : inPerBox (t, θ)
      · obtain ⟨O_q, hOq_open, hq_Oq, hOq_src, hOq_eq⟩ := hHv_eq_chart_nhd (t, θ) hq
        have hhe_c : ContinuousAt (fun p : Euc4 × ℝ × ℝ => e (H p.2.1 p.2.2)) (v, t, θ) :=
          ContinuousAt.comp (g := e) (f := fun p : Euc4 × ℝ × ℝ => H p.2.1 p.2.2)
            (e.continuousOn.continuousAt (e.open_source.mem_nhds (hOq_src (t, θ) hq_Oq)))
            (hH_sm.continuous.comp continuous_snd).continuousAt
        have hsum_c : ContinuousAt (fun p : Euc4 × ℝ × ℝ => e (H p.2.1 p.2.2) + φ p.2.1 p.2.2 • p.1) (v, t, θ) :=
          hhe_c.add ((hφ_sm.continuous.comp continuous_snd).continuousAt.smul continuous_fst.continuousAt)
        have hcomp_c : ContinuousAt (fun p : Euc4 × ℝ × ℝ => e.symm (e (H p.2.1 p.2.2) + φ p.2.1 p.2.2 • p.1)) (v, t, θ) :=
          ContinuousAt.comp (g := e.symm) (f := fun p : Euc4 × ℝ × ℝ => e (H p.2.1 p.2.2) + φ p.2.1 p.2.2 • p.1)
            (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (hOq_eq v hv (t, θ) hq_Oq).1)) hsum_c
        have hev : (fun p : Euc4 × ℝ × ℝ => Hv p.1 p.2.1 p.2.2) =ᶠ[𝓝 (v, t, θ)]
            fun p => e.symm (e (H p.2.1 p.2.2) + φ p.2.1 p.2.2 • p.1) := by
          filter_upwards [(Metric.isOpen_ball.prod hOq_open).mem_nhds ⟨hp.1, hq_Oq⟩] with p hp'
          have hpn : ‖p.1‖ < ε_v := by have h := Metric.mem_ball.mp hp'.1; rwa [dist_zero_right] at h
          exact (hOq_eq p.1 hpn p.2 hp'.2).2
        exact (hcomp_c.congr hev.symm).continuousWithinAt
      · have hev : (fun p : Euc4 × ℝ × ℝ => Hv p.1 p.2.1 p.2.2) =ᶠ[𝓝 (v, t, θ)] fun p => H p.2.1 p.2.2 := by
          filter_upwards [(isOpen_univ.prod hinPerBox_closed.isOpen_compl).mem_nhds ⟨Set.mem_univ v, hq⟩] with p hp'
          dsimp only [Hv]; simp only [show ¬ inPerBox (p.2.1, p.2.2) from hp'.2, ↓reduceIte]
        exact ((hH_sm.continuous.comp continuous_snd).continuousAt.congr hev.symm).continuousWithinAt
    have hO_ch : IsOpen ((Metric.ball (0 : Euc4) ε_v ×ˢ Set.univ) ∩
        (fun p : Euc4 × ℝ × ℝ => Hv p.1 p.2.1 p.2.2) ⁻¹' ch.source) :=
      hcont_all.isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ) ch.open_source
    have hslice_ch : ({(0 : Euc4)} ×ˢ K) ⊆ (Metric.ball (0 : Euc4) ε_v ×ˢ Set.univ) ∩
        (fun p : Euc4 × ℝ × ℝ => Hv p.1 p.2.1 p.2.2) ⁻¹' ch.source := by
      rintro ⟨v, q⟩ ⟨hv0, hqK⟩
      have hv0' : v = 0 := Set.mem_singleton_iff.mp hv0
      subst hv0'
      refine ⟨⟨Metric.mem_ball_self hεv_pos, Set.mem_univ _⟩, ?_⟩
      change Hv 0 q.1 q.2 ∈ ch.source
      have h0 : Hv 0 q.1 q.2 = H q.1 q.2 := by
        dsimp only [Hv]; split_ifs with h
        · rw [smul_zero, add_zero, e.left_inv (hinPerBox_src q h)]
        · rfl
      rw [h0]; exact hK_src q hqK
    obtain ⟨U_v, V_k, hUv_open, _, h0_Uv, hK_Vk, hUvVk_sub⟩ :=
      generalized_tube_lemma isCompact_singleton hK_cpt hO_ch hslice_ch
    obtain ⟨ε_ch, hεch_pos, hεch_sub⟩ := Metric.isOpen_iff.mp (hUv_open.inter Metric.isOpen_ball) (0 : Euc4)
      ⟨h0_Uv (Set.mem_singleton 0), Metric.mem_ball_self hεv_pos⟩
    have hεch_le : ε_ch ≤ ε_v := by
      by_contra hgt; push Not at hgt
      let w : Euc4 := WithLp.toLp 2 ![ε_v, 0, 0, 0]
      have hw_norm : ‖w‖ = ε_v := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
        simp [w, Real.norm_eq_abs, Real.sqrt_sq hεv_pos.le]
      have hw_in : w ∈ Metric.ball (0 : Euc4) ε_ch := by
        rw [Metric.mem_ball, dist_zero_right, hw_norm]; exact hgt
      have hw_out : w ∈ Metric.ball (0 : Euc4) ε_v := (hεch_sub hw_in).2
      rw [Metric.mem_ball, dist_zero_right, hw_norm] at hw_out
      exact lt_irrefl _ hw_out
    refine ⟨ε_ch, hεch_pos, hεch_le, ?_, ?_⟩
    · intro v hv q hqK
      have hv_ball : v ∈ Metric.ball (0 : Euc4) ε_ch := Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hv)
      have hmem : (v, q) ∈ U_v ×ˢ V_k := ⟨(hεch_sub hv_ball).1, hK_Vk hqK⟩
      exact (hUvVk_sub hmem).2
    · intro p hp
      have hv_lt : ‖p.1‖ < ε_ch := by
        have h := Metric.mem_ball.mp hp.1
        rwa [dist_zero_right] at h
      have hv_lt_v : ‖p.1‖ < ε_v := lt_of_lt_of_le hv_lt hεch_le
      have hp_ch : Hv p.1 p.2.1 p.2.2 ∈ ch.source :=
        (hUvVk_sub ⟨(hεch_sub hp.1).1, hK_Vk hp.2⟩).2
      let F_ch : Euc4 × ℝ × ℝ → Euc4 := fun z => ch (Hv z.1 z.2.1 z.2.2)
      have hFch_cd : ContDiffAt ℝ ∞ F_ch p := by
        by_cases hq : inPerBox p.2
        · obtain ⟨O_q, hOq_open, hq_Oq, hOq_src, hOq_eq⟩ := hHv_eq_chart_nhd p.2 hq
          have heH_cd : ContDiffAt ℝ ∞ (fun z : Euc4 × ℝ × ℝ => e (H z.2.1 z.2.2)) p := by
            have h1 : ContMDiffAt (𝓘(ℝ, Euc4 × ℝ × ℝ)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) ∞ (fun z : Euc4 × ℝ × ℝ => z.2) p :=
              (contDiffAt_fst.comp p contDiffAt_snd).contMDiffAt.prodMk
                (contDiffAt_snd.comp p contDiffAt_snd).contMDiffAt
            have h2 := ((contMDiffOn_of_mem_maximalAtlas he_ma).contMDiffAt
              (e.open_source.mem_nhds (hOq_src p.2 hq_Oq))).comp p ((hH_sm p.2).comp p h1)
            exact contMDiffAt_iff_contDiffAt.mp h2
          have hsum_cd : ContDiffAt ℝ ∞ (fun z : Euc4 × ℝ × ℝ => e (H z.2.1 z.2.2) + φ z.2.1 z.2.2 • z.1) p :=
            heH_cd.add ((hφ_sm.contDiffAt.comp p contDiffAt_snd).smul contDiffAt_fst)
          have htr_cd : ContDiffAt ℝ ∞ (ch ∘ e.symm) (e (H p.2.1 p.2.2) + φ p.2.1 p.2.2 • p.1) := by
            have h1 := ((contMDiffOn_of_mem_maximalAtlas hch_ma).contMDiffAt (by
                rw [← (hOq_eq p.1 hv_lt_v p.2 hq_Oq).2]; exact ch.open_source.mem_nhds hp_ch)).comp
              (e (H p.2.1 p.2.2) + φ p.2.1 p.2.2 • p.1)
              ((contMDiffOn_symm_of_mem_maximalAtlas he_ma).contMDiffAt
                (e.open_target.mem_nhds (hOq_eq p.1 hv_lt_v p.2 hq_Oq).1))
            exact contMDiffAt_iff_contDiffAt.mp h1
          have hcomp_cd : ContDiffAt ℝ ∞ (fun z : Euc4 × ℝ × ℝ => (ch ∘ e.symm) (e (H z.2.1 z.2.2) + φ z.2.1 z.2.2 • z.1)) p :=
            ContDiffAt.comp (g := ch ∘ e.symm) (f := fun z : Euc4 × ℝ × ℝ => e (H z.2.1 z.2.2) + φ z.2.1 z.2.2 • z.1)
              p htr_cd hsum_cd
          refine hcomp_cd.congr_of_eventuallyEq ?_
          have hp1_ball : p.1 ∈ Metric.ball (0 : Euc4) ε_v :=
            Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hv_lt_v)
          filter_upwards [(Metric.isOpen_ball.prod hOq_open).mem_nhds ⟨hp1_ball, hq_Oq⟩] with z hz
          dsimp only [F_ch, Function.comp_apply]
          have hzn : ‖z.1‖ < ε_v := by have h := Metric.mem_ball.mp hz.1; rwa [dist_zero_right] at h
          rw [(hOq_eq z.1 hzn z.2 hz.2).2]
        · have h1 : ContMDiffAt (𝓘(ℝ, Euc4 × ℝ × ℝ)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) ∞ (fun z : Euc4 × ℝ × ℝ => z.2) p :=
            (contDiffAt_fst.comp p contDiffAt_snd).contMDiffAt.prodMk
              (contDiffAt_snd.comp p contDiffAt_snd).contMDiffAt
          have hp_Hsrc : H p.2.1 p.2.2 ∈ ch.source := by
            have : Hv p.1 p.2.1 p.2.2 = H p.2.1 p.2.2 := by dsimp only [Hv]; simp only [hq, ↓reduceIte]
            rwa [← this]
          have hcomp_cd : ContDiffAt ℝ ∞ (fun z : Euc4 × ℝ × ℝ => ch (H z.2.1 z.2.2)) p :=
            contMDiffAt_iff_contDiffAt.mp
              (((contMDiffOn_of_mem_maximalAtlas hch_ma).contMDiffAt (ch.open_source.mem_nhds hp_Hsrc)).comp p
                ((hH_sm p.2).comp p h1))
          refine hcomp_cd.congr_of_eventuallyEq ?_
          filter_upwards [(isOpen_univ.prod hinPerBox_closed.isOpen_compl).mem_nhds ⟨Set.mem_univ p.1, hq⟩] with z hz
          dsimp only [F_ch, Hv]; simp only [show ¬ inPerBox (z.2.1, z.2.2) from hz.2, ↓reduceIte]
      have hFch_c2 : ContDiffAt ℝ (2 : ℕ) F_ch p := hFch_cd.of_le (by simp)
      have hfd_cont' : ContinuousAt (fun z => fderiv ℝ F_ch z (0, 0, 1)) p :=
        (hFch_c2.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
      have hev_deriv : (fun z : Euc4 × ℝ × ℝ => deriv (fun s => ch (Hv z.1 z.2.1 s)) z.2.2) =ᶠ[𝓝 p]
          fun z => fderiv ℝ F_ch z (0, 0, 1) := by
        filter_upwards [hFch_c2.eventually (by norm_num)] with z hz
        have hdiff : DifferentiableAt ℝ F_ch z := hz.differentiableAt (by norm_num)
        have hline : HasDerivAt (fun s : ℝ => (z.1, z.2.1, s)) ((0 : Euc4), (0 : ℝ), (1 : ℝ)) z.2.2 :=
          (hasDerivAt_const z.2.2 z.1).prodMk ((hasDerivAt_const z.2.2 z.2.1).prodMk (hasDerivAt_id z.2.2))
        exact (hdiff.hasFDerivAt.comp_hasDerivAt z.2.2 hline).deriv
      exact (hfd_cont'.congr hev_deriv.symm).continuousWithinAt

end Part1PeriodicTools

/-! ## Part 2 — Homotopy ⇒ Smooth Isotopy of Embedded Circles in 4-Manifolds -/

section Part2SmoothCircleIsotopy4D

/-- **Step 2.1 — Smooth Periodic Approximation (`exists_smooth_circle_homotopy_4d`)**:
Upgrades any continuous `2π`-periodic homotopy `H₀` in open `U ⊆ M4` from `γ₀` (bounding a
continuous disk `D₀` in `U`) to `γ₁` into a `C^∞` `2π`-periodic homotopy `H` in `U`, identically
equal to `γ₀` for `t ≤ 1/8` and `γ₁` for `t ≥ 7/8`! -/
theorem exists_smooth_circle_homotopy_4d
    {M4 : Type} [MetricSpace M4] [ChartedSpace Euc4 M4] [IsManifold (𝓘(ℝ, Euc4)) ∞ M4]
    {U : Set M4} (hU_open : IsOpen U)
    {γ₀ γ₁ : ℝ → M4}
    (hγ₀_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ₀)
    (hγ₁_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ₁)
    (hγ₀_per : ∀ θ, γ₀ (θ + 2 * Real.pi) = γ₀ θ)
    (hγ₁_per : ∀ θ, γ₁ (θ + 2 * Real.pi) = γ₁ θ)
    (hγ₀_U : ∀ θ, γ₀ θ ∈ U)
    (hγ₁_U : ∀ θ, γ₁ θ ∈ U)
    {D₀ : Euc 2 → M4} (hD₀_cont : Continuous D₀)
    (hD₀_bdry : ∀ θ : ℝ, D₀ (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) = γ₀ θ)
    {H₀ : ℝ × ℝ → M4} (hH₀_cont : Continuous H₀)
    (hH₀_per : ∀ t θ, H₀ (t, θ + 2 * Real.pi) = H₀ (t, θ))
    (hH₀_0 : ∀ t ≤ 0, ∀ θ, H₀ (t, θ) = γ₀ θ)
    (hH₀_1 : ∀ t, 1 ≤ t → ∀ θ, H₀ (t, θ) = γ₁ θ)
    (hH₀_U : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, H₀ (t, θ) ∈ U) :
    ∃ H : ℝ → ℝ → M4,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry H) ∧
      (∀ t θ, H t (θ + 2 * Real.pi) = H t θ) ∧
      (∀ t ≤ 1 / 8, ∀ θ, H t θ = γ₀ θ) ∧
      (∀ t, 7 / 8 ≤ t → ∀ θ, H t θ = γ₁ θ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, H t θ ∈ U) := by
  classical
  -- Reparameterize `H₀` in `t` so it is constant `γ₀` on `t ≤ 1/4` and constant `γ₁` on `t ≥ 3/4`!
  let τ_pad : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1 / 2)
  let H_pad : ℝ × ℝ → M4 := fun p => H₀ (τ_pad p.1, p.2)
  have hHpad_cont : Continuous H_pad :=
    hH₀_cont.comp ((Real.smoothTransition.continuous.comp ((continuous_const.mul continuous_fst).sub continuous_const)).prodMk continuous_snd)
  have hHpad_per : ∀ t θ, H_pad (t, θ + 2 * Real.pi) = H_pad (t, θ) := fun t θ => hH₀_per _ θ
  have hHpad_0 : ∀ t ≤ 1 / 4, ∀ θ, H_pad (t, θ) = γ₀ θ := fun t ht θ => by
    dsimp only [H_pad, τ_pad]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; exact hH₀_0 0 le_rfl θ
  have hHpad_1 : ∀ t, 3 / 4 ≤ t → ∀ θ, H_pad (t, θ) = γ₁ θ := fun t ht θ => by
    dsimp only [H_pad, τ_pad]
    rw [Real.smoothTransition.one_of_one_le (by linarith)]; exact hH₀_1 1 le_rfl θ
  have hHpad_U : ∀ t θ, H_pad (t, θ) ∈ U := fun t θ =>
    hH₀_U (τ_pad t) ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ θ
  -- Extend `H_pad` continuously to ALL of `Euc 3` using `D₀` on `r ≤ 1/2`!
  let rad : Euc 3 → ℝ := fun z => Real.sqrt ((z 1) ^ 2 + (z 2) ^ 2)
  have hrad_cont : Continuous rad :=
    Real.continuous_sqrt.comp (((EuclideanSpace.proj (1 : Fin 3)).continuous.pow 2).add
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.pow 2))
  let f_ext : Euc 3 → M4 := fun z =>
    if rad z ≤ 1 / 2 then D₀ (WithLp.toLp 2 ![2 * z 1, 2 * z 2])
    else H_pad (min 1 (max 0 (4 * rad z - 2)) * min 1 (max 0 (z 0)), angleOf2 (z 1) (z 2))
  have hf_ext_cont : Continuous f_ext := by
    rw [continuous_iff_continuousAt]; intro z₀
    -- Auxiliary continuous function on `{z | 0 < rad z}`!
    have houter_cont : ∀ z : Euc 3, 0 < rad z →
        ContinuousAt (fun z : Euc 3 =>
          H_pad (min 1 (max 0 (4 * rad z - 2)) * min 1 (max 0 (z 0)), angleOf2 (z 1) (z 2))) z := by
      intro z hz
      have hne : z 1 ≠ 0 ∨ z 2 ≠ 0 := by
        by_contra hall; push Not at hall
        have : rad z = 0 := by dsimp only [rad]; rw [hall.1, hall.2]; simp
        linarith
      obtain ⟨O, α, hO_open, hz_O, hα_sm, hα_cs⟩ := exists_local_smooth_angle hne
      have hmap_cont : Continuous (fun w : Euc 3 => (w 1, w 2)) :=
        (EuclideanSpace.proj (1 : Fin 3)).continuous.prodMk (EuclideanSpace.proj (2 : Fin 3)).continuous
      have hs_cont : Continuous (fun w : Euc 3 => min 1 (max 0 (4 * rad w - 2)) * min 1 (max 0 (w 0))) :=
        (continuous_const.min (continuous_const.max ((continuous_const.mul hrad_cont).sub continuous_const))).mul
          (continuous_const.min (continuous_const.max (EuclideanSpace.proj (0 : Fin 3)).continuous))
      have hloc_cont : ContinuousAt (fun w : Euc 3 =>
          H_pad (min 1 (max 0 (4 * rad w - 2)) * min 1 (max 0 (w 0)), α (w 1, w 2))) z := by
        have h1 : ContinuousAt (fun w : Euc 3 => (w 1, w 2)) z := hmap_cont.continuousAt
        have h2 : ContinuousAt (fun w : Euc 3 => α (w 1, w 2)) z :=
          ContinuousAt.comp (g := α) (f := fun w : Euc 3 => (w 1, w 2))
            (hα_sm.continuousOn.continuousAt (hO_open.mem_nhds hz_O)) h1
        exact hHpad_cont.continuousAt.comp (hs_cont.continuousAt.prodMk h2)
      refine hloc_cont.congr ?_
      filter_upwards [(hO_open.preimage hmap_cont).mem_nhds hz_O] with w hw
      have hcs1 := hα_cs (w 1, w 2) hw
      have hcs2 := cos_sin_angleOf2 hcs1.1
      exact periodic_eq_of_cos_sin_eq
        (g := fun θ => H_pad (min 1 (max 0 (4 * rad w - 2)) * min 1 (max 0 (w 0)), θ))
        (hHpad_per _) (hcs1.2.1.trans hcs2.1.symm) (hcs1.2.2.trans hcs2.2.symm)
    have hinner_cont : Continuous (fun z : Euc 3 => D₀ (WithLp.toLp 2 ![2 * z 1, 2 * z 2])) := by
      refine hD₀_cont.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_))
      fin_cases i
      · exact continuous_const.mul (EuclideanSpace.proj (1 : Fin 3)).continuous
      · exact continuous_const.mul (EuclideanSpace.proj (2 : Fin 3)).continuous
    by_cases hlt : rad z₀ < 1 / 2
    · refine hinner_cont.continuousAt.congr ?_
      filter_upwards [(isOpen_lt hrad_cont continuous_const).mem_nhds hlt] with z hz
      dsimp only [f_ext]; simp only [(show rad z < 1 / 2 from hz).le, ↓reduceIte]
    · by_cases hgt : 1 / 2 < rad z₀
      · refine (houter_cont z₀ (by linarith)).congr ?_
        filter_upwards [(isOpen_lt continuous_const hrad_cont).mem_nhds hgt] with z hz
        dsimp only [f_ext]; simp only [not_le.mpr (show 1 / 2 < rad z from hz), ↓reduceIte]
      · have heq : rad z₀ = 1 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hne : z₀ 1 ≠ 0 ∨ z₀ 2 ≠ 0 := by
          by_contra hall; push Not at hall
          have : rad z₀ = 0 := by dsimp only [rad]; rw [hall.1, hall.2]; simp
          linarith
        have hcs := cos_sin_angleOf2 hne
        have hval_eq : D₀ (WithLp.toLp 2 ![2 * z₀ 1, 2 * z₀ 2]) =
            H_pad (min 1 (max 0 (4 * rad z₀ - 2)) * min 1 (max 0 (z₀ 0)), angleOf2 (z₀ 1) (z₀ 2)) := by
          have h4r : 4 * rad z₀ - 2 = 0 := by linarith
          rw [h4r, max_self, min_eq_right zero_le_one, zero_mul, hHpad_0 0 (by norm_num)]
          rw [← hD₀_bdry (angleOf2 (z₀ 1) (z₀ 2))]
          congr 1; ext i; fin_cases i
          · change 2 * z₀ 1 = Real.cos (angleOf2 (z₀ 1) (z₀ 2))
            rw [hcs.1]; change 2 * z₀ 1 = z₀ 1 / rad z₀; rw [heq]; ring
          · change 2 * z₀ 2 = Real.sin (angleOf2 (z₀ 1) (z₀ 2))
            rw [hcs.2]; change 2 * z₀ 2 = z₀ 2 / rad z₀; rw [heq]; ring
        -- Glue continuity across the closed sets `{rad ≤ 1/2}` and `{1/2 ≤ rad}`!
        have h1 : ContinuousAt (fun z => D₀ (WithLp.toLp 2 ![2 * z 1, 2 * z 2])) z₀ := hinner_cont.continuousAt
        have h2 : ContinuousAt (fun z => H_pad (min 1 (max 0 (4 * rad z - 2)) * min 1 (max 0 (z 0)), angleOf2 (z 1) (z 2))) z₀ :=
          houter_cont z₀ (by linarith)
        rw [Metric.continuousAt_iff] at h1 h2 ⊢
        intro ε hε
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h1 ε hε
        obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := h2 ε hε
        refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun z hz => ?_⟩
        dsimp only [f_ext]
        have hf0 : (if rad z₀ ≤ 1 / 2 then D₀ (WithLp.toLp 2 ![2 * z₀ 1, 2 * z₀ 2])
            else H_pad (min 1 (max 0 (4 * rad z₀ - 2)) * min 1 (max 0 (z₀ 0)), angleOf2 (z₀ 1) (z₀ 2))) =
            D₀ (WithLp.toLp 2 ![2 * z₀ 1, 2 * z₀ 2]) := by simp [heq]
        rw [hf0]
        split_ifs
        · exact hδ₁ (lt_of_lt_of_le hz (min_le_left _ _))
        · rw [hval_eq]; exact hδ₂ (lt_of_lt_of_le hz (min_le_right _ _))
  -- Compact cylinder `C`, closed ends `A ⊆ V₀`, open `V₀` where `f_ext` is `C^∞`!
  let C : Set (Euc 3) := {z : Euc 3 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (z 1) ^ 2 + (z 2) ^ 2 = 1}
  have hC_cpt : IsCompact C := by
    have hclosed : IsClosed C :=
      (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 3)).continuous).inter
        (isClosed_eq (((EuclideanSpace.proj (1 : Fin 3)).continuous.pow 2).add
          ((EuclideanSpace.proj (2 : Fin 3)).continuous.pow 2)) continuous_const)
    refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
    rw [Metric.isBounded_iff_subset_closedBall (0 : Euc 3)]
    refine ⟨2, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have h0 : ‖z 0‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [hz.1.1, hz.1.2]
    have h12 : ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 = 1 := by simp [Real.norm_eq_abs, hz.2]
    have hsum : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 ≤ 4 := by linarith
    calc Real.sqrt (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hsum
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfC_U : f_ext '' C ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    have hrz : rad z = 1 := by dsimp only [rad]; rw [hz.2, Real.sqrt_one]
    dsimp only [f_ext]; rw [hrz]; simp only [show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
    exact hHpad_U _ _
  let A : Set (Euc 3) := {z : Euc 3 | (z 0 ∈ Set.Icc (0 : ℝ) (1 / 8) ∨ z 0 ∈ Set.Icc (7 / 8 : ℝ) 1) ∧
    (z 1) ^ 2 + (z 2) ^ 2 = 1}
  have hA_closed : IsClosed A :=
    ((isClosed_Icc.union isClosed_Icc).preimage (EuclideanSpace.proj (0 : Fin 3)).continuous).inter
      (isClosed_eq (((EuclideanSpace.proj (1 : Fin 3)).continuous.pow 2).add
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.pow 2)) continuous_const)
  let V₀ : Set (Euc 3) := {z : Euc 3 | 7 / 8 < rad z ∧ rad z < 2 ∧ (z 0 < 3 / 16 ∨ 13 / 16 < z 0)}
  have hV₀_open : IsOpen V₀ :=
    (isOpen_lt continuous_const hrad_cont).inter
      ((isOpen_lt hrad_cont continuous_const).inter
        ((isOpen_lt (EuclideanSpace.proj (0 : Fin 3)).continuous continuous_const).union
          (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3)).continuous)))
  have hAV₀ : A ⊆ V₀ := fun z hz => by
    have hrz : rad z = 1 := by dsimp only [rad]; rw [hz.2, Real.sqrt_one]
    refine ⟨by linarith, by linarith, ?_⟩
    rcases hz.1 with h1 | h2
    · exact Or.inl (by linarith [h1.2])
    · exact Or.inr (by linarith [h2.1])
  have hfV₀ : ContMDiffOn (𝓘(ℝ, Euc 3)) (𝓘(ℝ, Euc4)) ∞ f_ext V₀ := by
    intro z hz
    have hne : z 1 ≠ 0 ∨ z 2 ≠ 0 := by
      by_contra hall; push Not at hall
      have : rad z = 0 := by dsimp only [rad]; rw [hall.1, hall.2]; simp
      linarith [hz.1]
    obtain ⟨O, α, hO_open, hz_O, hα_sm, hα_cs⟩ := exists_local_smooth_angle hne
    have hproj12 : ContDiff ℝ ∞ (fun w : Euc 3 => (w 1, w 2)) :=
      (EuclideanSpace.proj (1 : Fin 3) : Euc 3 →L[ℝ] ℝ).contDiff.prodMk
        (EuclideanSpace.proj (2 : Fin 3) : Euc 3 →L[ℝ] ℝ).contDiff
    have hα_w : ContMDiffAt (𝓘(ℝ, Euc 3)) 𝓘(ℝ, ℝ) ∞ (fun w : Euc 3 => α (w 1, w 2)) z :=
      ((hα_sm.contDiffAt (hO_open.mem_nhds hz_O)).comp z hproj12.contDiffAt).contMDiffAt
    rcases hz.2.2 with hlo | hhi
    · have hopen_lo : IsOpen (V₀ ∩ {w : Euc 3 | w 0 < 3 / 16} ∩ (fun w : Euc 3 => (w 1, w 2)) ⁻¹' O) :=
        (hV₀_open.inter (isOpen_lt (EuclideanSpace.proj (0 : Fin 3)).continuous continuous_const)).inter
          (hO_open.preimage hproj12.continuous)
      refine ((hγ₀_sm _).comp z hα_w).congr_of_eventuallyEq (Filter.eventually_of_mem
        (hopen_lo.mem_nhds ⟨⟨hz, hlo⟩, hz_O⟩) fun w hw => ?_) |>.contMDiffWithinAt
      have hrw : 7 / 8 < rad w := hw.1.1.1
      have h4r : 1 ≤ 4 * rad w - 2 := by linarith
      dsimp only [f_ext]; simp only [show ¬ rad w ≤ 1 / 2 by linarith, ↓reduceIte]
      have hmin1 : min 1 (max 0 (4 * rad w - 2)) = 1 := by
        rw [max_eq_right (by linarith), min_eq_left h4r]
      rw [hmin1, one_mul, hHpad_0 _ (by
        have : min 1 (max 0 (w 0)) ≤ 3 / 16 := by
          by_cases h0 : w 0 ≤ 0
          · rw [max_eq_left h0, min_eq_right zero_le_one]; norm_num
          · rw [max_eq_right (not_le.mp h0).le]; exact le_trans (min_le_right _ _) (show w 0 < 3 / 16 from hw.1.2).le
        linarith)]
      have hcs1 := hα_cs (w 1, w 2) hw.2
      have hcs2 := cos_sin_angleOf2 hcs1.1
      exact periodic_eq_of_cos_sin_eq hγ₀_per (hcs2.1.trans hcs1.2.1.symm) (hcs2.2.trans hcs1.2.2.symm)
    · have hopen_hi : IsOpen (V₀ ∩ {w : Euc 3 | 13 / 16 < w 0} ∩ (fun w : Euc 3 => (w 1, w 2)) ⁻¹' O) :=
        (hV₀_open.inter (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3)).continuous)).inter
          (hO_open.preimage hproj12.continuous)
      refine ((hγ₁_sm _).comp z hα_w).congr_of_eventuallyEq (Filter.eventually_of_mem
        (hopen_hi.mem_nhds ⟨⟨hz, hhi⟩, hz_O⟩) fun w hw => ?_) |>.contMDiffWithinAt
      have hrw : 7 / 8 < rad w := hw.1.1.1
      have h4r : 1 ≤ 4 * rad w - 2 := by linarith
      dsimp only [f_ext]; simp only [show ¬ rad w ≤ 1 / 2 by linarith, ↓reduceIte]
      have hmin1 : min 1 (max 0 (4 * rad w - 2)) = 1 := by
        rw [max_eq_right (by linarith), min_eq_left h4r]
      rw [hmin1, one_mul, hHpad_1 _ (by
        have hw0 : 13 / 16 < w 0 := hw.1.2
        rw [max_eq_right (by linarith)]
        by_cases h1 : w 0 ≤ 1
        · rw [min_eq_right h1]; linarith
        · rw [min_eq_left (not_le.mp h1).le]; norm_num)]
      have hcs1 := hα_cs (w 1, w 2) hw.2
      have hcs2 := cos_sin_angleOf2 hcs1.1
      exact periodic_eq_of_cos_sin_eq hγ₁_per (hcs2.1.trans hcs1.2.1.symm) (hcs2.2.trans hcs1.2.2.symm)
  obtain ⟨g, V, hV_open, hCV, _, _, hg_sm, hg_A, hg_U, _⟩ :=
    exists_rel_smooth_approx_manifold hf_ext_cont hC_cpt hU_open hfC_U hA_closed hV₀_open hAV₀ hfV₀ zero_lt_one
  let emb : ℝ × ℝ → Euc 3 := fun p => WithLp.toLp 2 ![p.1, Real.cos p.2, Real.sin p.2]
  have hemb_sm : ContDiff ℝ ∞ emb := by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ => (EuclideanSpace.equiv (Fin 3) ℝ).symm ![p.1, Real.cos p.2, Real.sin p.2])
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_fst
    · exact Real.contDiff_cos.comp contDiff_snd
    · exact Real.contDiff_sin.comp contDiff_snd
  have hemb_C : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, emb (t, θ) ∈ C := fun t ht θ =>
    ⟨ht, by change Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1; exact Real.cos_sq_add_sin_sq θ⟩
  have hga0 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 8), ∀ θ, g (emb (t, θ)) = γ₀ θ := fun t ht θ => by
    have hmA : emb (t, θ) ∈ A := ⟨Or.inl ht, Real.cos_sq_add_sin_sq θ⟩
    rw [hg_A _ hmA]
    have hrad1 : rad (emb (t, θ)) = 1 := by
      dsimp only [rad, emb]; change Real.sqrt (Real.cos θ ^ 2 + Real.sin θ ^ 2) = 1
      rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
    dsimp only [f_ext]; rw [hrad1]; simp only [show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
    have h4r : min 1 (max 0 (4 * (1 : ℝ) - 2)) = 1 := by norm_num
    rw [h4r, one_mul, hHpad_0 _ (by
      change min 1 (max 0 t) ≤ 1 / 4
      rw [max_eq_right ht.1, min_eq_right (by linarith [ht.2])]; linarith [ht.2])]
    have hne : Real.cos θ ≠ 0 ∨ Real.sin θ ≠ 0 := by
      by_contra hall; push Not at hall
      have := Real.cos_sq_add_sin_sq θ; rw [hall.1, hall.2] at this; norm_num at this
    have hcs := cos_sin_angleOf2 hne
    rw [Real.cos_sq_add_sin_sq, Real.sqrt_one, div_one, div_one] at hcs
    exact periodic_eq_of_cos_sin_eq hγ₀_per hcs.1 hcs.2
  have hga1 : ∀ t ∈ Set.Icc (7 / 8 : ℝ) 1, ∀ θ, g (emb (t, θ)) = γ₁ θ := fun t ht θ => by
    have hmA : emb (t, θ) ∈ A := ⟨Or.inr ht, Real.cos_sq_add_sin_sq θ⟩
    rw [hg_A _ hmA]
    have hrad1 : rad (emb (t, θ)) = 1 := by
      dsimp only [rad, emb]; change Real.sqrt (Real.cos θ ^ 2 + Real.sin θ ^ 2) = 1
      rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
    dsimp only [f_ext]; rw [hrad1]; simp only [show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
    have h4r : min 1 (max 0 (4 * (1 : ℝ) - 2)) = 1 := by norm_num
    rw [h4r, one_mul, hHpad_1 _ (by
      change 3 / 4 ≤ min 1 (max 0 t)
      rw [max_eq_right (by linarith [ht.1]), min_eq_right ht.2]; linarith [ht.1])]
    have hne : Real.cos θ ≠ 0 ∨ Real.sin θ ≠ 0 := by
      by_contra hall; push Not at hall
      have := Real.cos_sq_add_sin_sq θ; rw [hall.1, hall.2] at this; norm_num at this
    have hcs := cos_sin_angleOf2 hne
    rw [Real.cos_sq_add_sin_sq, Real.sqrt_one, div_one, div_one] at hcs
    exact periodic_eq_of_cos_sin_eq hγ₁_per hcs.1 hcs.2
  let H : ℝ → ℝ → M4 := fun t θ =>
    if t ≤ 0 then γ₀ θ else if 1 ≤ t then γ₁ θ else g (emb (t, θ))
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨t, θ⟩
    by_cases h1 : t < 1 / 8
    · refine ((hγ₀_sm θ).comp (t, θ) contMDiffAt_snd).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.prod isOpen_univ).mem_nhds ⟨h1, Set.mem_univ θ⟩] with q hq
      dsimp only [Function.uncurry, H]; split_ifs with ha hb
      · rfl
      · exfalso; linarith [show q.1 < 1 / 8 from hq.1]
      · exact hga0 q.1 ⟨(not_le.mp ha).le, (show q.1 < 1 / 8 from hq.1).le⟩ q.2
    · by_cases h2 : 7 / 8 < t
      · refine ((hγ₁_sm θ).comp (t, θ) contMDiffAt_snd).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨h2, Set.mem_univ θ⟩] with q hq
        dsimp only [Function.uncurry, H]; split_ifs with ha hb
        · exfalso; linarith [show 7 / 8 < q.1 from hq.1]
        · rfl
        · exact hga1 q.1 ⟨(show 7 / 8 < q.1 from hq.1).le, (not_le.mp hb).le⟩ q.2
      · have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hemb_V : emb (t, θ) ∈ V := hCV (hemb_C t ⟨ht_oo.1.le, ht_oo.2.le⟩ θ)
        have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (fun q : ℝ × ℝ => g (emb q)) (t, θ) := by
          have hid : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ)) ∞ id (t, θ) :=
            contMDiffAt_fst.prodMk_space contMDiffAt_snd
          exact (hg_sm.contMDiffAt (hV_open.mem_nhds hemb_V)).comp (t, θ)
            ((hemb_sm.contDiffAt.contMDiffAt).comp (t, θ) hid)
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht_oo, Set.mem_univ θ⟩] with q hq
        dsimp only [Function.uncurry, H]
        simp only [not_le.mpr hq.1.1, not_le.mpr hq.1.2, ↓reduceIte]
  · intro t θ; dsimp only [H]; split_ifs
    · exact hγ₀_per θ
    · exact hγ₁_per θ
    · congr 1; dsimp only [emb]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro t ht θ; dsimp only [H]; split_ifs with h1 h2
    · rfl
    · linarith
    · exact hga0 t ⟨(not_le.mp h1).le, ht⟩ θ
  · intro t ht θ; dsimp only [H]; split_ifs with h1 h2
    · linarith
    · rfl
    · exact hga1 t ⟨ht, (not_le.mp h2).le⟩ θ
  · intro t ht θ; dsimp only [H]; split_ifs with h1 h2
    · exact hγ₀_U θ
    · exact hγ₁_U θ
    · exact hg_U _ (hemb_C t ht θ)

/-- Chart independence of nonvanishing curve velocity `deriv (ch ∘ α) θ ≠ 0`. -/
lemma deriv_chart_ne_zero_iff {M4 : Type} [TopologicalSpace M4]
    [ChartedSpace Euc4 M4] [IsManifold (𝓘(ℝ, Euc4)) ∞ M4]
    {α : ℝ → M4} (hα : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ α) {θ : ℝ}
    {e₁ e₂ : OpenPartialHomeomorph M4 Euc4}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4)
    (hsrc₁ : α θ ∈ e₁.source) (hsrc₂ : α θ ∈ e₂.source) :
    deriv (fun s => e₁ (α s)) θ ≠ 0 ↔ deriv (fun s => e₂ (α s)) θ ≠ 0 := by
  have hdir : ∀ (c₁ c₂ : OpenPartialHomeomorph M4 Euc4),
      c₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 →
      c₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 →
      α θ ∈ c₁.source → α θ ∈ c₂.source →
      deriv (fun s => c₁ (α s)) θ = 0 → deriv (fun s => c₂ (α s)) θ = 0 := by
    intro c₁ c₂ hc₁ hc₂ hs₁ hs₂ h0
    have htr_cd : ContDiffAt ℝ ∞ (c₂ ∘ c₁.symm) (c₁ (α θ)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (c₂ ∘ c₁.symm) (c₁ (α θ)) :=
        ((contMDiffOn_of_mem_maximalAtlas hc₂).contMDiffAt (by rw [c₁.left_inv hs₁]; exact c₂.open_source.mem_nhds hs₂)).comp
          (c₁ (α θ)) ((contMDiffOn_symm_of_mem_maximalAtlas hc₁).contMDiffAt (c₁.open_target.mem_nhds (c₁.map_source hs₁)))
      exact contMDiffAt_iff_contDiffAt.mp h1
    have hα₁_cd : ContDiffAt ℝ ∞ (fun s => c₁ (α s)) θ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas hc₁).contMDiffAt (c₁.open_source.mem_nhds hs₁)).comp θ (hα θ))
    have hchain := (htr_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ
      (hα₁_cd.differentiableAt (by simp)).hasDerivAt
    have hev : (c₂ ∘ c₁.symm) ∘ (fun s => c₁ (α s)) =ᶠ[𝓝 θ] fun s => c₂ (α s) := by
      filter_upwards [hα.continuous.continuousAt.preimage_mem_nhds (c₁.open_source.mem_nhds hs₁)] with s hs
      change c₂ (c₁.symm (c₁ (α s))) = c₂ (α s)
      rw [c₁.left_inv hs]
    rw [(hchain.congr_of_eventuallyEq hev.symm).deriv, h0, map_zero]
  exact ⟨fun h1 h2 => h1 (hdir e₂ e₁ he₂ he₁ hsrc₂ hsrc₁ h2),
         fun h2 h1 => h2 (hdir e₁ e₂ he₁ he₂ hsrc₁ hsrc₂ h1)⟩

/-- Helper: given a continuous `g : Euc4 × ℝ × ℝ → ℝ` strictly positive on `{0} × K` (`K` compact),
there exists `ε > 0` such that `g (v, q) > 0` on `ball 0 ε × K`! -/
lemma exists_ball_pos_of_compact_pos {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {g : Euc4 × ℝ × ℝ → ℝ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hg_cont : ContinuousOn g (Metric.ball (0 : Euc4) ε₀ ×ˢ K))
    (hg_pos : ∀ q ∈ K, 0 < g (0, q)) :
    ∃ ε > 0, ε ≤ ε₀ ∧ ∀ v, ‖v‖ < ε → ∀ q ∈ K, 0 < g (v, q) := by
  have hloc : ∀ q ∈ K, ∃ ρ > 0, ρ ≤ ε₀ ∧ ∀ v, ‖v‖ < ρ → ∀ q' ∈ K, dist q' q < ρ → 0 < g (v, q') := by
    intro q hq
    have hcont_at : ContinuousWithinAt g (Metric.ball (0 : Euc4) ε₀ ×ˢ K) (0, q) :=
      hg_cont (0, q) ⟨Metric.mem_ball_self hε₀, hq⟩
    rw [Metric.continuousWithinAt_iff] at hcont_at
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_at (g (0, q) / 2) (half_pos (hg_pos q hq))
    refine ⟨min δ ε₀, lt_min hδ_pos hε₀, min_le_right _ _, fun v hv q' hq' hqq' => ?_⟩
    have hv_e0 : v ∈ Metric.ball (0 : Euc4) ε₀ := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hv (min_le_right _ _)
    have hmem_prod : (v, q') ∈ Metric.ball (0 : Euc4) ε₀ ×ˢ K := ⟨hv_e0, hq'⟩
    have hdist : dist (v, q') (0, q) < δ := by
      rw [Prod.dist_eq, dist_zero_right, max_lt_iff]
      exact ⟨lt_of_lt_of_le hv (min_le_left _ _), lt_of_lt_of_le hqq' (min_le_left _ _)⟩
    have hlt := hδ hmem_prod hdist
    rw [Real.dist_eq, abs_lt] at hlt
    linarith [hg_pos q hq]
  choose ρ hρ_pos hρ_le hρ_prop using fun q : K => hloc q.1 q.2
  obtain ⟨S, hS_cov⟩ := hK.elim_finite_subcover (fun q : K => Metric.ball q.1 (ρ q))
    (fun _ => Metric.isOpen_ball) (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hρ_pos ⟨q, hq⟩)⟩)
  by_cases hSne : S.Nonempty
  · let ε := min ε₀ (S.inf' hSne ρ)
    have hε_pos : 0 < ε := lt_min hε₀ ((Finset.lt_inf'_iff hSne).mpr fun q _ => hρ_pos q)
    refine ⟨ε, hε_pos, min_le_left _ _, fun v hv q' hq' => ?_⟩
    obtain ⟨q, hqS, hq'_ball⟩ := Set.mem_iUnion₂.mp (hS_cov hq')
    have hε_le_ρ : ε ≤ ρ q := le_trans (min_le_right _ _) (Finset.inf'_le ρ hqS)
    exact hρ_prop q v (lt_of_lt_of_le hv hε_le_ρ) q' hq' (Metric.mem_ball.mp hq'_ball)
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    refine ⟨ε₀, hε₀, le_rfl, fun _ _ q' hq' => ?_⟩
    have := hS_cov hq'; simp [hSne] at this

/-- **Step 2.2 — Upgrade Smooth Periodic Homotopy to a Smooth Periodic Immersion Homotopy (`2 < 4` Sard)**:
Perturbs `H₀` strictly inside `t ∈ (1/8, 7/8)` so that `deriv (fun s => ch (H t s)) θ ≠ 0`
for EVERY `t ∈ [0, 1]`, EVERY `θ ∈ ℝ`, and EVERY maximal-atlas chart `ch`! -/
theorem exists_smooth_circle_immersion_homotopy_4d
    {M4 : Type} [MetricSpace M4] [ChartedSpace Euc4 M4] [IsManifold (𝓘(ℝ, Euc4)) ∞ M4]
    {U : Set M4} (hU_open : IsOpen U)
    {γ₀ γ₁ : ℝ → M4}
    (hγ₀_imm : ∀ θ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4, γ₀ θ ∈ e.source → deriv (e ∘ γ₀) θ ≠ 0)
    (hγ₁_imm : ∀ θ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4, γ₁ θ ∈ e.source → deriv (e ∘ γ₁) θ ≠ 0)
    {H₀ : ℝ → ℝ → M4}
    (hH₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry H₀))
    (hH₀_per : ∀ t θ, H₀ t (θ + 2 * Real.pi) = H₀ t θ)
    (hH₀_0 : ∀ t ≤ 1 / 8, ∀ θ, H₀ t θ = γ₀ θ)
    (hH₀_1 : ∀ t, 7 / 8 ≤ t → ∀ θ, H₀ t θ = γ₁ θ)
    (hH₀_U : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, H₀ t θ ∈ U) :
    ∃ H : ℝ → ℝ → M4,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry H) ∧
      (∀ t θ, H t (θ + 2 * Real.pi) = H t θ) ∧
      (∀ t ≤ 1 / 8, ∀ θ, H t θ = γ₀ θ) ∧
      (∀ t, 7 / 8 ≤ t → ∀ θ, H t θ = γ₁ θ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, H t θ ∈ U) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4,
        H t θ ∈ e.source → deriv (fun s => e (H t s)) θ ≠ 0) := by
  classical
  -- Step A: Cover compact `K_mid := [1/8, 7/8] × [0, 2π]`? No: wait — at `t = 1/8` and `t = 7/8`,
  -- `H₀ t = γ₀` and `H₀ t = γ₁` are ALREADY immersions! By openness of nonvanishing `∂_θ H₀` on compact `[0, 2π]`,
  -- pick `η ∈ (0, 1/16)` so `H₀` is already an immersion on `[0, 1/8 + η] ∪ [7/8 - η, 1]`!
  have hη_ex : ∃ η : ℝ, 0 < η ∧ η < 1 / 16 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) (1 / 8 + η) ∪ Set.Icc (7 / 8 - η) 1, ∀ θ : ℝ,
        ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4, H₀ t θ ∈ e.source →
          deriv (fun s => e (H₀ t s)) θ ≠ 0 := by
    have hloc_end : ∀ b : Bool, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        let t_b : ℝ := if b then 1 / 8 else 7 / 8
        ∃ r > 0, r < 1 / 16 ∧ ∀ t θ', |t - t_b| < r → |θ' - θ| < r →
          ∀ ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4, H₀ t θ' ∈ ch.source →
            deriv (fun s => ch (H₀ t s)) θ' ≠ 0 := by
      intro b θ _
      let t_b : ℝ := if b then 1 / 8 else 7 / 8
      let e := chartAt Euc4 (H₀ t_b θ)
      have he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 := IsManifold.chart_mem_maximalAtlas _
      have hsrc : H₀ t_b θ ∈ e.source := mem_chart_source Euc4 _
      have hne0 : deriv (fun s => e (H₀ t_b s)) θ ≠ 0 := by
        cases b
        · have hEq : (fun s => e (H₀ (7 / 8) s)) = e ∘ γ₁ := funext fun s => by dsimp; rw [hH₀_1 (7/8) le_rfl s]
          change deriv (fun s => e (H₀ (7 / 8) s)) θ ≠ 0; rw [hEq]
          exact hγ₁_imm θ e he_ma (by rwa [← hH₀_1 (7/8) le_rfl θ])
        · have hEq : (fun s => e (H₀ (1 / 8) s)) = e ∘ γ₀ := funext fun s => by dsimp; rw [hH₀_0 (1/8) le_rfl s]
          change deriv (fun s => e (H₀ (1 / 8) s)) θ ≠ 0; rw [hEq]
          exact hγ₀_imm θ e he_ma (by rwa [← hH₀_0 (1/8) le_rfl θ])
      -- Continuity of `(t, θ') ↦ deriv (s ↦ e (H₀ t s)) θ'` at `(t_b, θ)`!
      let F_e : ℝ × ℝ → Euc4 := fun p => e (H₀ p.1 p.2)
      have hFe_cd : ContDiffAt ℝ ∞ F_e (t_b, θ) := by
        have hid : ContMDiffAt (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) ∞ id (t_b, θ) :=
          contDiffAt_fst.contMDiffAt.prodMk contDiffAt_snd.contMDiffAt
        exact contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_source.mem_nhds hsrc)).comp (t_b, θ)
            ((hH₀_sm (t_b, θ)).comp (t_b, θ) hid))
      have hFe_c2 : ContDiffAt ℝ (2 : ℕ) F_e (t_b, θ) := hFe_cd.of_le (by simp)
      have hfd_cont : ContinuousAt (fun p : ℝ × ℝ => fderiv ℝ F_e p (0, 1)) (t_b, θ) :=
        (hFe_c2.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
      have hev_d : (fun p : ℝ × ℝ => deriv (fun s => e (H₀ p.1 s)) p.2) =ᶠ[𝓝 (t_b, θ)]
          fun p => fderiv ℝ F_e p (0, 1) := by
        filter_upwards [hFe_c2.eventually (by norm_num)] with p hp
        have hline : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
          (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
        exact ((hp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.2 hline).deriv
      have hd_cont : ContinuousAt (fun p : ℝ × ℝ => deriv (fun s => e (H₀ p.1 s)) p.2) (t_b, θ) :=
        hfd_cont.congr hev_d.symm
      have hO : IsOpen ((Function.uncurry H₀) ⁻¹' e.source) := e.open_source.preimage hH₀_sm.continuous
      have hnhd1 : (Function.uncurry H₀) ⁻¹' e.source ∈ 𝓝 (t_b, θ) := hO.mem_nhds hsrc
      have hnhd2 : {p : ℝ × ℝ | deriv (fun s => e (H₀ p.1 s)) p.2 ≠ 0} ∈ 𝓝 (t_b, θ) :=
        hd_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hne0)
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhd1 hnhd2)
      refine ⟨min r (1 / 32), lt_min hr_pos (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num),
        fun t θ' ht hθ' ch hch_ma hch_src => ?_⟩
      have hmem : (t, θ') ∈ Metric.ball (t_b, θ) r := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by rw [Real.dist_eq]; exact lt_of_lt_of_le ht (min_le_left _ _),
               by rw [Real.dist_eq]; exact lt_of_lt_of_le hθ' (min_le_left _ _)⟩
      have hpair := hr_sub hmem
      exact (deriv_chart_ne_zero_iff (hH₀_sm.comp (contMDiff_const.prodMk contMDiff_id))
        he_ma hch_ma hpair.1 hch_src).mp hpair.2
    have hfor_bool : ∀ b : Bool, ∃ η_b > 0, η_b < 1 / 16 ∧
        ∀ t, |t - (if b then 1 / 8 else 7 / 8)| < η_b → ∀ θ : ℝ,
          ∀ ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4, H₀ t θ ∈ ch.source →
            deriv (fun s => ch (H₀ t s)) θ ≠ 0 := by
      intro b
      choose r hr_pos hr_lt hr_prop using fun θ : Set.Icc (0 : ℝ) (2 * Real.pi) => hloc_end b θ.1 θ.2
      obtain ⟨S, hS_cov⟩ := isCompact_Icc.elim_finite_subcover
        (fun θ : Set.Icc (0 : ℝ) (2 * Real.pi) => Metric.ball θ.1 (r θ))
        (fun _ => Metric.isOpen_ball)
        (fun θ hθ => Set.mem_iUnion.mpr ⟨⟨θ, hθ⟩, Metric.mem_ball_self (hr_pos ⟨θ, hθ⟩)⟩)
      have hSne : S.Nonempty := by
        obtain ⟨q, hqS, _⟩ := Set.mem_iUnion₂.mp (hS_cov ⟨le_rfl, by positivity⟩)
        exact ⟨q, hqS⟩
      let η_b := S.inf' hSne r
      have hηb_pos : 0 < η_b := (Finset.lt_inf'_iff hSne).mpr fun q _ => hr_pos q
      have hηb_lt : η_b < 1 / 16 := by
        obtain ⟨q, hqS⟩ := hSne
        exact lt_of_le_of_lt (Finset.inf'_le r hqS) (hr_lt q)
      refine ⟨η_b, hηb_pos, hηb_lt, fun t ht θ ch hch_ma hch_src => ?_⟩
      -- Shift `θ` into `[0, 2π]` using `2π`-periodicity!
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      let k : ℤ := ⌊θ / (2 * Real.pi)⌋
      let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have h1 := Int.floor_le (θ / (2 * Real.pi))
        have h2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
        rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
        exact ⟨by dsimp [θ']; linarith, by dsimp [θ']; linarith⟩
      obtain ⟨q, hqS, hq_ball⟩ := Set.mem_iUnion₂.mp (hS_cov hθ'_mem)
      have hshift : ∀ s : ℝ, H₀ t (s - (k : ℝ) * (2 * Real.pi)) = H₀ t s := fun s =>
        periodic_eq_of_cos_sin_eq (hH₀_per t)
          (by rw [show s - (k : ℝ) * (2 * Real.pi) = s + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
                Real.cos_add_int_mul_two_pi])
          (by rw [show s - (k : ℝ) * (2 * Real.pi) = s + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
                Real.sin_add_int_mul_two_pi])
      have hsrc' : H₀ t θ' ∈ ch.source := by dsimp [θ']; rwa [hshift θ]
      have hne' := hr_prop q t θ' (lt_of_lt_of_le ht (Finset.inf'_le r hqS))
        (by simpa [Metric.mem_ball, Real.dist_eq] using hq_ball) ch hch_ma hsrc'
      have hderiv_eq : deriv (fun s => ch (H₀ t s)) θ = deriv (fun s => ch (H₀ t s)) θ' := by
        have hcomp : (fun s => ch (H₀ t s)) = (fun s => ch (H₀ t (s - (k : ℝ) * (2 * Real.pi)))) :=
          funext fun s => by rw [hshift s]
        conv_lhs => rw [hcomp]
        exact deriv_comp_sub_const (f := fun s => ch (H₀ t s)) ((k : ℝ) * (2 * Real.pi)) θ
      rwa [hderiv_eq]
    obtain ⟨η₁, hη₁_pos, hη₁_lt, hη₁⟩ := hfor_bool true
    obtain ⟨η₂, hη₂_pos, hη₂_lt, hη₂⟩ := hfor_bool false
    let η := min η₁ η₂ / 2
    have hη_lt1 : η < η₁ := by dsimp [η]; linarith [min_le_left η₁ η₂]
    have hη_lt2 : η < η₂ := by dsimp [η]; linarith [min_le_right η₁ η₂]
    refine ⟨η, by positivity, by linarith, fun t ht θ ch hch_ma hch_src => ?_⟩
    rcases ht with hlo | hhi
    · by_cases hle : t ≤ 1 / 8
      · have hEq : (fun s => ch (H₀ t s)) = ch ∘ γ₀ := funext fun s => by dsimp; rw [hH₀_0 t hle s]
        rw [hEq]; exact hγ₀_imm θ ch hch_ma (by rwa [← hH₀_0 t hle θ])
      · exact hη₁ t (by simp only [↓reduceIte]; rw [abs_lt]; constructor <;> linarith [hlo.2]) θ ch hch_ma hch_src
    · by_cases hge : 7 / 8 ≤ t
      · have hEq : (fun s => ch (H₀ t s)) = ch ∘ γ₁ := funext fun s => by dsimp; rw [hH₀_1 t hge s]
        rw [hEq]; exact hγ₁_imm θ ch hch_ma (by rwa [← hH₀_1 t hge θ])
      · exact hη₂ t (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [abs_lt]; constructor <;> linarith [hhi.1]) θ ch hch_ma hch_src
  obtain ⟨η, hη_pos, hη_lt, hη_imm⟩ := hη_ex
  -- Step B: Cover compact `K_mid := [1/8 + η/2, 7/8 - η/2] × [0, 2π]` by finitely many chart boxes
  -- whose padded boxes stay strictly inside `t ∈ (1/8 + η/4, 7/8 - η/4)`!
  -- Wait: EVERY perturbation vanishes outside `t ∈ (1/8 + η/4, 7/8 - η/4)`, so `H` NEVER CHANGES
  -- on `t ≤ 1/8 + η/4` or `t ≥ 7/8 - η/4`!! Let's check:
  -- We cover `[1/8 + η/2, 7/8 - η/2] × [0, 2π]`, with padded box inside `(1/8 + η/4, 7/8 - η/4)`,
  -- Wait: on `(1/8 + η/4, 1/8 + η/2)`, `H` COULD be perturbed if a box extends down to `1/8 + η/4`!
  -- So instead cover `K_mid := [1/8 + η/2, 7/8 - η/2] × [0, 2π]` with padded box inside `(1/8 + η/4, 7/8 - η/4)`,
  -- AND wait: if we instead cover `[1/8 + η/4, 7/8 - η/4] × [0, 2π]` with padded box inside `(1/8, 7/8)`
  -- AND keep `[0, 1/8 + η/4] ∪ [7/8 - η/4, 1]` immersive? Even simpler: cover `[1/8 + η/2, 7/8 - η/2] × [0, 2π]`
  -- with padded box inside `(1/8 + η/4, 7/8 - η/4)`, wait — then `[1/8 + η/4, 1/8 + η/2]` is NOT covered by boxes,
  -- SO we preserve immersiveness on `K_ends := ([1/8, 1/8 + η/2] ∪ [7/8 - η/2, 7/8]) × [0, 2π]`?
  -- EVEN BETTER: cover `[1/8 + η/4, 7/8 - η/4]` with padded boxes inside `(1/8 + η/8, 7/8 - η/8)`!
  -- Wait: why not just keep padded boxes inside `(1/8, 7/8)` and cover `[1/8 + η/2, 7/8 - η/2]`?
  -- No — ANY point with `t ∈ [0, 1/8 + η/2]` is ALREADY in `K_mid` if we choose `t_lo := 1/8 + η/4`,
  -- padded box inside `(1/8, 7/8)` — NO, wait: if `H` ONLY changes inside `(1/8 + η/2, 7/8 - η/2)` then `H = H₀` on
  -- `[0, 1/8 + η/2] ∪ [7/8 - η/2, 1]`, which ALREADY covers up to `1/8 + η/2`, and our boxes cover `[1/8 + η/2, 7/8 - η/2]`!
  -- Wait: a bump equal to `1` on `[1/8 + η/2, ...]` must have support extending slightly below `1/8 + η/2` (say to `1/8 + η/4`),
  -- so on `[1/8 + η/4, 1/8 + η/2]` it is perturbed!
  -- Therefore, simply cover `K_cov := [1/8 + η/4, 7/8 - η/4] × [0, 2π]` with padded boxes inside `(1/8, 7/8)`!
  -- Then:
  -- - On `[0, 1/8]` and `[7/8, 1]`: `H` is IDENTICAL to `γ₀` and `γ₁` (always immersive!).
  -- - On `[1/8, 1/8 + η/4] ∪ [7/8 - η/4, 7/8]`: `H₀` is ALREADY immersive (`η/4 < η`), AND we preserve immersiveness on
  --   that compact set via `exists_ball_pos_of_compact_pos`!
  -- - On `[1/8 + η/4, 7/8 - η/4]`: covered by the finite boxes `Box j`!
  let K_cov : Set (ℝ × ℝ) := Set.Icc (1 / 8 + η / 4) (7 / 8 - η / 4) ×ˢ Set.Icc 0 (2 * Real.pi)
  have hKcov_cpt : IsCompact K_cov := isCompact_Icc.prod isCompact_Icc
  have hloc_box : ∀ q ∈ K_cov, ∃ (e : OpenPartialHomeomorph M4 Euc4) (r_t δ_θ : ℝ),
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 ∧
      0 < r_t ∧ 0 < δ_θ ∧ δ_θ < Real.pi / 2 ∧
      1 / 8 < q.1 - 2 * r_t ∧ q.1 + 2 * r_t < 7 / 8 ∧
      ∀ t ∈ Set.Icc (q.1 - 2 * r_t) (q.1 + 2 * r_t), ∀ θ ∈ Set.Icc (q.2 - δ_θ) (q.2 + δ_θ),
        H₀ t θ ∈ e.source := by
    intro q hq
    let e := chartAt Euc4 (H₀ q.1 q.2)
    have he_ma := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (H₀ q.1 q.2)
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp (e.open_source.preimage hH₀_sm.continuous) q
      (mem_chart_source Euc4 (H₀ q.1 q.2))
    let r_t := min (ρ / 4) (η / 16)
    let δ_θ := min (ρ / 2) (Real.pi / 4)
    refine ⟨e, r_t, δ_θ, he_ma, by positivity, by positivity, lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]),
      by linarith [hq.1.1, min_le_right (ρ / 4) (η / 16)],
      by linarith [hq.1.2, min_le_right (ρ / 4) (η / 16)], fun t ht θ hθ => ?_⟩
    exact hρ_sub (show (t, θ) ∈ Metric.ball q ρ by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_left (ρ / 4) (η / 16)]
      · rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hθ.1, hθ.2, min_le_left (ρ / 2) (Real.pi / 4)])
  choose e_q rt_q δθ_q heq_ma hrtq_pos hδθq_pos hδθq_lt hq_lo hq_hi hq_src using fun q : K_cov => hloc_box q.1 q.2
  obtain ⟨F_all, hFall_cov⟩ := hKcov_cpt.elim_finite_subcover
    (fun q : K_cov => Set.Ioo (q.1.1 - rt_q q) (q.1.1 + rt_q q) ×ˢ Set.Ioo (q.1.2 - δθ_q q / 2) (q.1.2 + δθ_q q / 2))
    (fun _ => isOpen_Ioo.prod isOpen_Ioo)
    (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩,
      ⟨⟨by linarith [hrtq_pos ⟨q, hq⟩], by linarith [hrtq_pos ⟨q, hq⟩]⟩,
       ⟨by linarith [hδθq_pos ⟨q, hq⟩], by linarith [hδθq_pos ⟨q, hq⟩]⟩⟩⟩)
  -- Also cover the end collar `K_ends := ([0, 1/8 + η/4] ∪ [7/8 - η/4, 1]) × [0, 2π]` by finitely many charts!
  let K_ends : Set (ℝ × ℝ) := (Set.Icc (0 : ℝ) (1 / 8 + η / 4) ∪ Set.Icc (7 / 8 - η / 4) 1) ×ˢ Set.Icc 0 (2 * Real.pi)
  have hKends_cpt : IsCompact K_ends := (isCompact_Icc.union isCompact_Icc).prod isCompact_Icc
  have hloc_end_ch : ∀ q : K_ends, ∃ (r : ℝ), 0 < r ∧
      ∀ z ∈ Metric.closedBall q.1 r, H₀ z.1 z.2 ∈ (chartAt Euc4 (H₀ q.1.1 q.1.2)).source := by
    intro q
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
      ((chartAt Euc4 (H₀ q.1.1 q.1.2)).open_source.preimage hH₀_sm.continuous) q.1 (mem_chart_source Euc4 _)
    exact ⟨r / 2, half_pos hr_pos, fun z hz => hr_sub (Metric.closedBall_subset_ball (by linarith) hz)⟩
  choose re_q hreq_pos hreq_src using hloc_end_ch
  obtain ⟨E_fin, hEfin_cov⟩ := hKends_cpt.elim_finite_subcover
    (fun q : K_ends => Metric.ball q.1 (re_q q)) (fun _ => Metric.isOpen_ball)
    (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hreq_pos ⟨q, hq⟩)⟩)
  let Box : K_cov → Set (ℝ × ℝ) := fun q =>
    Set.Icc (q.1.1 - rt_q q) (q.1.1 + rt_q q) ×ˢ Set.Icc (q.1.2 - δθ_q q / 2) (q.1.2 + δθ_q q / 2)
  let PBox : K_cov → Set (ℝ × ℝ) := fun q =>
    Set.Icc (q.1.1 - 2 * rt_q q) (q.1.1 + 2 * rt_q q) ×ˢ Set.Icc (q.1.2 - δθ_q q) (q.1.2 + δθ_q q)
  let EBox : K_ends → Set (ℝ × ℝ) := fun q => Metric.closedBall q.1 (re_q q) ∩ K_ends
  -- Induct over `S : Finset K_cov`, `S ⊆ F_all`!
  have hInd : ∀ S : Finset K_cov, S ⊆ F_all →
      ∃ H : ℝ → ℝ → M4,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry H) ∧
        (∀ t θ, H t (θ + 2 * Real.pi) = H t θ) ∧
        (∀ t ≤ 1 / 8, ∀ θ, H t θ = γ₀ θ) ∧
        (∀ t, 7 / 8 ≤ t → ∀ θ, H t θ = γ₁ θ) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, H t θ ∈ U) ∧
        (∀ q ∈ F_all, ∀ z ∈ PBox q, H z.1 z.2 ∈ (e_q q).source) ∧
        (∀ q ∈ E_fin, ∀ z ∈ EBox q, H z.1 z.2 ∈ (chartAt Euc4 (H₀ q.1.1 q.1.2)).source ∧
          deriv (fun s => (chartAt Euc4 (H₀ q.1.1 q.1.2)) (H z.1 s)) z.2 ≠ 0) ∧
        (∀ q ∈ S, ∀ z ∈ Box q, deriv (fun s => (e_q q) (H z.1 s)) z.2 ≠ 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨H₀, hH₀_sm, hH₀_per, hH₀_0, hH₀_1, hH₀_U,
        fun q _ z hz => hq_src q z.1 hz.1 z.2 hz.2,
        fun q _ z hz => ?_, fun _ h => by simp at h⟩
      have hsrc := hreq_src q z hz.1
      refine ⟨hsrc, hη_imm z.1 ?_ z.2 _ (IsManifold.chart_mem_maximalAtlas _) hsrc⟩
      rcases hz.2.1 with h1 | h2
      · exact Or.inl ⟨h1.1, by linarith [h1.2]⟩
      · exact Or.inr ⟨by linarith [h2.1], h2.2⟩
    | @insert j S hjS ih =>
      intro hjS_sub
      obtain ⟨H, hH_sm, hH_per, hH_0, hH_1, hH_U, hH_PBox, hH_ends, hH_S⟩ :=
        ih (Finset.Subset.trans (Finset.subset_insert j S) hjS_sub)
      have hj_Fall : j ∈ F_all := hjS_sub (Finset.mem_insert_self j S)
      -- Perturbation bump `φ(t, θ) := bump1D (t_j - r_t) (t_j + r_t) r_t t * perSinBump θ_j δ_θ θ`!
      let φ : ℝ → ℝ → ℝ := fun t θ =>
        bump1D (j.1.1 - rt_q j) (j.1.1 + rt_q j) (rt_q j) t * perSinBump j.1.2 (δθ_q j) θ
      have hφ_sm : ContDiff ℝ ∞ (Function.uncurry φ) :=
        ((contDiff_bump1D _ _ _).comp contDiff_fst).mul ((contDiff_perSinBump _ _).comp contDiff_snd)
      have hφ_per : ∀ t θ, φ t (θ + 2 * Real.pi) = φ t θ := fun t θ => by
        dsimp only [φ]; rw [perSinBump_periodic]
      have hφ_supp : ∀ t θ, (t ∉ Set.Ioo (j.1.1 - 2 * rt_q j) (j.1.1 + 2 * rt_q j) ∨
          ∀ k : ℤ, δθ_q j ≤ |θ - j.1.2 - (k : ℝ) * (2 * Real.pi)|) → φ t θ = 0 := by
        intro t θ h; dsimp only [φ]
        rcases h with ht | hθ
        · have h1 : j.1.1 - rt_q j - rt_q j = j.1.1 - 2 * rt_q j := by ring
          have h2 : j.1.1 + rt_q j + rt_q j = j.1.1 + 2 * rt_q j := by ring
          rw [bump1D_zero (hrtq_pos j) (by rw [h1, h2]; exact ht), zero_mul]
        · rw [perSinBump_zero_of_dist_ge (hδθq_pos j) (by linarith [hδθq_lt j, Real.pi_pos]) hθ, mul_zero]
      obtain ⟨ε_v, Hv, hεv_pos, hHv0, hHv_sm, hHv_per, hHv_zero, hHv_chart, hHv_cont, hHv_c1⟩ :=
        exists_periodic_chart_perturb_family_4d hH_sm hH_per (heq_ma j)
          (show j.1.1 - 2 * rt_q j < j.1.1 + 2 * rt_q j by linarith [hrtq_pos j])
          (hδθq_pos j) (by linarith [hδθq_lt j, Real.pi_pos])
          (fun t ht θ hθ => hH_PBox j hj_Fall (t, θ) ⟨ht, hθ⟩)
          hφ_sm hφ_per hφ_supp
      -- Shrink `ε_good ≤ ε_v` to preserve:
      -- (1) `Hv v '' ([0, 1] × [0, 2π]) ⊆ U`,
      -- (2) `∀ q ∈ F_all, Hv v '' PBox q ⊆ (e_q q).source`,
      -- (3) `∀ q ∈ E_fin`, chart membership + nonvanishing deriv on `EBox q`,
      -- (4) `∀ q ∈ S`, nonvanishing deriv on `Box q`!
      have hεU : ∃ ε₁ > 0, ε₁ ≤ ε_v ∧ ∀ v, ‖v‖ < ε₁ → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, Hv v t θ ∈ U := by
        have hK01 : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc.prod isCompact_Icc
        have hO : IsOpen ((Metric.ball (0 : Euc4) ε_v ×ˢ Set.univ) ∩
            (fun p : Euc4 × ℝ × ℝ => Hv p.1 p.2.1 p.2.2) ⁻¹' U) :=
          hHv_cont.isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ) hU_open
        have hsub : {(0 : Euc4)} ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ⊆
            (Metric.ball (0 : Euc4) ε_v ×ˢ Set.univ) ∩ (fun p : Euc4 × ℝ × ℝ => Hv p.1 p.2.1 p.2.2) ⁻¹' U := by
          rintro ⟨v, t, θ⟩ ⟨hv0, ht, _⟩
          have hv0' : v = 0 := Set.mem_singleton_iff.mp hv0
          subst hv0'
          exact ⟨⟨Metric.mem_ball_self hεv_pos, Set.mem_univ _⟩, by change Hv 0 t θ ∈ U; rw [hHv0]; exact hH_U t ht θ⟩
        obtain ⟨Uv, Vk, hUv_open, _, h0_Uv, hK_Vk, hUv_sub⟩ :=
          generalized_tube_lemma isCompact_singleton hK01 hO hsub
        obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.isOpen_iff.mp (hUv_open.inter Metric.isOpen_ball) (0 : Euc4)
          ⟨h0_Uv (Set.mem_singleton 0), Metric.mem_ball_self hεv_pos⟩
        refine ⟨min ε₁ ε_v, lt_min hε₁_pos hεv_pos, min_le_right _ _, fun v hv t ht θ => ?_⟩
        have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
        let k : ℤ := ⌊θ / (2 * Real.pi)⌋
        let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
        have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          have h1 := Int.floor_le (θ / (2 * Real.pi)); have h2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
          rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
          exact ⟨by dsimp [θ']; linarith, by dsimp [θ']; linarith⟩
        have hper_eq : Hv v t θ = Hv v t θ' :=
          periodic_eq_of_cos_sin_eq (hHv_per v t)
            (by dsimp [θ']; rw [show θ - (k : ℝ) * (2 * Real.pi) = θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
                  Real.cos_add_int_mul_two_pi])
            (by dsimp [θ']; rw [show θ - (k : ℝ) * (2 * Real.pi) = θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
                  Real.sin_add_int_mul_two_pi])
        rw [hper_eq]
        have hv_ball : v ∈ Metric.ball (0 : Euc4) ε₁ :=
          Metric.mem_ball.mpr (by rw [dist_zero_right]; exact lt_of_lt_of_le hv (min_le_left _ _))
        have hmem : (v, (t, θ')) ∈ Uv ×ˢ Vk := ⟨(hε₁_sub hv_ball).1, hK_Vk ⟨ht, hθ'_mem⟩⟩
        exact (hUv_sub hmem).2
      obtain ⟨ε₁, hε₁_pos, hε₁_le, hε₁_U⟩ := hεU
      have hε_PBox : ∃ ε₂ > 0, ε₂ ≤ ε₁ ∧ ∀ v, ‖v‖ < ε₂ → ∀ q ∈ F_all, ∀ z ∈ PBox q, Hv v z.1 z.2 ∈ (e_q q).source := by
        have h1 : ∀ q : K_cov, q ∈ F_all → ∃ εq > 0, εq ≤ ε₁ ∧ ∀ v, ‖v‖ < εq → ∀ z ∈ PBox q, Hv v z.1 z.2 ∈ (e_q q).source := by
          intro q hq
          obtain ⟨εq, hεq_pos, _, hεq_src, _⟩ := hHv_c1 (e_q q) (heq_ma q) (PBox q)
            (isCompact_Icc.prod isCompact_Icc) (hH_PBox q hq)
          exact ⟨min εq ε₁, lt_min hεq_pos hε₁_pos, min_le_right _ _, fun v hv => hεq_src v (lt_of_lt_of_le hv (min_le_left _ _))⟩
        choose εq hεq_pos hεq_le hεq_src using fun q : {q // q ∈ F_all} => h1 q.1 q.2
        let S_att : Finset {q // q ∈ F_all} := F_all.attach
        by_cases hne : S_att.Nonempty
        · let ε₂ := min ε₁ (S_att.inf' hne εq)
          refine ⟨ε₂, lt_min hε₁_pos ((Finset.lt_inf'_iff hne).mpr fun q _ => hεq_pos q), min_le_left _ _,
            fun v hv q hq => hεq_src ⟨q, hq⟩ v (lt_of_lt_of_le hv (le_trans (min_le_right _ _) (Finset.inf'_le εq (Finset.mem_attach _ _))))⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨ε₁, hε₁_pos, le_rfl, fun _ _ q hq => by have : (⟨q, hq⟩ : {q // q ∈ F_all}) ∈ S_att := Finset.mem_attach _ _; simp [hne] at this⟩
      obtain ⟨ε₂, hε₂_pos, hε₂_le, hε₂_PBox⟩ := hε_PBox
      have hε_ends : ∃ ε₃ > 0, ε₃ ≤ ε₂ ∧ ∀ v, ‖v‖ < ε₃ → ∀ q ∈ E_fin, ∀ z ∈ EBox q,
          Hv v z.1 z.2 ∈ (chartAt Euc4 (H₀ q.1.1 q.1.2)).source ∧
          deriv (fun s => (chartAt Euc4 (H₀ q.1.1 q.1.2)) (Hv v z.1 s)) z.2 ≠ 0 := by
        have h1 : ∀ q : K_ends, q ∈ E_fin → ∃ εq > 0, εq ≤ ε₂ ∧ ∀ v, ‖v‖ < εq → ∀ z ∈ EBox q,
            Hv v z.1 z.2 ∈ (chartAt Euc4 (H₀ q.1.1 q.1.2)).source ∧
            deriv (fun s => (chartAt Euc4 (H₀ q.1.1 q.1.2)) (Hv v z.1 s)) z.2 ≠ 0 := by
          intro q hq
          have hEBox_cpt : IsCompact (EBox q) := hKends_cpt.of_isClosed_subset
            (Metric.isClosed_closedBall.inter hKends_cpt.isClosed) Set.inter_subset_right
          obtain ⟨εc, hεc_pos, _, hεc_src, hεc_cont⟩ := hHv_c1 (chartAt Euc4 (H₀ q.1.1 q.1.2))
            (IsManifold.chart_mem_maximalAtlas _) (EBox q) hEBox_cpt (fun z hz => (hH_ends q hq z hz).1)
          obtain ⟨εd, hεd_pos, hεd_le, hεd_pos_val⟩ := exists_ball_pos_of_compact_pos hEBox_cpt hεc_pos
            (continuous_norm.comp_continuousOn hεc_cont)
            (fun z hz => by
              change 0 < ‖deriv (fun s => (chartAt Euc4 (H₀ q.1.1 q.1.2)) (Hv 0 z.1 s)) z.2‖
              have hEq : (fun s => (chartAt Euc4 (H₀ q.1.1 q.1.2)) (Hv 0 z.1 s)) =
                  fun s => (chartAt Euc4 (H₀ q.1.1 q.1.2)) (H z.1 s) := funext fun s => by rw [hHv0]
              rw [hEq]; exact norm_pos_iff.mpr (hH_ends q hq z hz).2)
          refine ⟨min εd ε₂, lt_min hεd_pos hε₂_pos, min_le_right _ _, fun v hv z hz => ?_⟩
          have hvd : ‖v‖ < εd := lt_of_lt_of_le hv (min_le_left _ _)
          exact ⟨hεc_src v (lt_of_lt_of_le hvd hεd_le) z hz, norm_pos_iff.mp (hεd_pos_val v hvd z hz)⟩
        choose εq hεq_pos hεq_le hεq_prop using fun q : {q // q ∈ E_fin} => h1 q.1 q.2
        let S_att : Finset {q // q ∈ E_fin} := E_fin.attach
        by_cases hne : S_att.Nonempty
        · let ε₃ := min ε₂ (S_att.inf' hne εq)
          refine ⟨ε₃, lt_min hε₂_pos ((Finset.lt_inf'_iff hne).mpr fun q _ => hεq_pos q), min_le_left _ _,
            fun v hv q hq => hεq_prop ⟨q, hq⟩ v (lt_of_lt_of_le hv (le_trans (min_le_right _ _) (Finset.inf'_le εq (Finset.mem_attach _ _))))⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨ε₂, hε₂_pos, le_rfl, fun _ _ q hq => by have : (⟨q, hq⟩ : {q // q ∈ E_fin}) ∈ S_att := Finset.mem_attach _ _; simp [hne] at this⟩
      obtain ⟨ε₃, hε₃_pos, hε₃_le, hε₃_ends⟩ := hε_ends
      have hε_S : ∃ ε₄ > 0, ε₄ ≤ ε₃ ∧ ∀ v, ‖v‖ < ε₄ → ∀ q ∈ S, ∀ z ∈ Box q,
          deriv (fun s => (e_q q) (Hv v z.1 s)) z.2 ≠ 0 := by
        have h1 : ∀ q : K_cov, q ∈ S → ∃ εq > 0, εq ≤ ε₃ ∧ ∀ v, ‖v‖ < εq → ∀ z ∈ Box q,
            deriv (fun s => (e_q q) (Hv v z.1 s)) z.2 ≠ 0 := by
          intro q hq
          have hq_Fall : q ∈ F_all := hjS_sub (Finset.mem_insert_of_mem hq)
          have hBox_cpt : IsCompact (Box q) := isCompact_Icc.prod isCompact_Icc
          have hBox_PBox : Box q ⊆ PBox q := fun z hz =>
            ⟨⟨by linarith [hz.1.1, hrtq_pos q], by linarith [hz.1.2, hrtq_pos q]⟩,
             ⟨by linarith [hz.2.1, hδθq_pos q], by linarith [hz.2.2, hδθq_pos q]⟩⟩
          obtain ⟨εc, hεc_pos, _, _, hεc_cont⟩ := hHv_c1 (e_q q) (heq_ma q) (Box q) hBox_cpt
            (fun z hz => hH_PBox q hq_Fall z (hBox_PBox hz))
          obtain ⟨εd, hεd_pos, _, hεd_pos_val⟩ := exists_ball_pos_of_compact_pos hBox_cpt hεc_pos
            (continuous_norm.comp_continuousOn hεc_cont)
            (fun z hz => by
              change 0 < ‖deriv (fun s => (e_q q) (Hv 0 z.1 s)) z.2‖
              have hEq : (fun s => (e_q q) (Hv 0 z.1 s)) = fun s => (e_q q) (H z.1 s) := funext fun s => by rw [hHv0]
              rw [hEq]; exact norm_pos_iff.mpr (hH_S q hq z hz))
          refine ⟨min εd ε₃, lt_min hεd_pos hε₃_pos, min_le_right _ _, fun v hv z hz =>
            norm_pos_iff.mp (hεd_pos_val v (lt_of_lt_of_le hv (min_le_left _ _)) z hz)⟩
        choose εq hεq_pos hεq_le hεq_prop using fun q : {q // q ∈ S} => h1 q.1 q.2
        let S_att : Finset {q // q ∈ S} := S.attach
        by_cases hne : S_att.Nonempty
        · let ε₄ := min ε₃ (S_att.inf' hne εq)
          refine ⟨ε₄, lt_min hε₃_pos ((Finset.lt_inf'_iff hne).mpr fun q _ => hεq_pos q), min_le_left _ _,
            fun v hv q hq => hεq_prop ⟨q, hq⟩ v (lt_of_lt_of_le hv (le_trans (min_le_right _ _) (Finset.inf'_le εq (Finset.mem_attach _ _))))⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨ε₃, hε₃_pos, le_rfl, fun _ _ q hq => by have : (⟨q, hq⟩ : {q // q ∈ S}) ∈ S_att := Finset.mem_attach _ _; simp [hne] at this⟩
      obtain ⟨ε₄, hε₄_pos, hε₄_le, hε₄_S⟩ := hε_S
      -- Now apply Sard `2 < 4` on `Box j` to pick `v` with `‖v‖ < ε₄` making `Hv v` an immersion on `Box j`!
      let S_euc : Set (Euc 2) := {u : Euc 2 | (u 0, u 1) ∈ Box j}
      let f_bad : Euc 2 → Euc4 := fun u =>
        -(Real.cos (u 1 - j.1.2))⁻¹ • deriv (fun s => (e_q j) (H (u 0) s)) (u 1)
      have hfbad_diff : DifferentiableOn ℝ f_bad S_euc := by
        intro u hu
        have hu_PBox : (u 0, u 1) ∈ Set.Ioo (j.1.1 - 2 * rt_q j) (j.1.1 + 2 * rt_q j) ×ˢ
            Set.Ioo (j.1.2 - δθ_q j) (j.1.2 + δθ_q j) :=
          ⟨⟨by linarith [hu.1.1, hrtq_pos j], by linarith [hu.1.2, hrtq_pos j]⟩,
           ⟨by linarith [hu.2.1, hδθq_pos j], by linarith [hu.2.2, hδθq_pos j]⟩⟩
        have hcos_pos : 0 < Real.cos (u 1 - j.1.2) := by
          apply Real.cos_pos_of_mem_Ioo
          have hlt := hδθq_lt j
          have hpos := hδθq_pos j
          exact ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩
        let F_ej : ℝ × ℝ → Euc4 := fun p => (e_q j) (H p.1 p.2)
        have hFej_cd : ContDiffAt ℝ ∞ F_ej (u 0, u 1) := by
          have hid : ContMDiffAt (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) ∞ id (u 0, u 1) :=
            contDiffAt_fst.contMDiffAt.prodMk contDiffAt_snd.contMDiffAt
          have hsrc : H (u 0) (u 1) ∈ (e_q j).source :=
            hH_PBox j hj_Fall (u 0, u 1) ⟨⟨hu_PBox.1.1.le, hu_PBox.1.2.le⟩, ⟨hu_PBox.2.1.le, hu_PBox.2.2.le⟩⟩
          exact contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas (heq_ma j)).contMDiffAt ((e_q j).open_source.mem_nhds hsrc)).comp
              (u 0, u 1) ((hH_sm (u 0, u 1)).comp (u 0, u 1) hid))
        have hFej_c2 : ContDiffAt ℝ (2 : ℕ) F_ej (u 0, u 1) := hFej_cd.of_le (by simp)
        have hfd_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ => fderiv ℝ F_ej p (0, 1)) (u 0, u 1) := by
          have h1 : ContDiffAt ℝ (1 : ℕ) (fun p : ℝ × ℝ => fderiv ℝ F_ej p) (u 0, u 1) :=
            hFej_c2.fderiv_right (m := 1) (by norm_num)
          exact ((h1.clm_apply contDiffAt_const).differentiableAt (by norm_num))
        have hev_d : (fun p : ℝ × ℝ => deriv (fun s => (e_q j) (H p.1 s)) p.2) =ᶠ[𝓝 (u 0, u 1)]
            fun p => fderiv ℝ F_ej p (0, 1) := by
          filter_upwards [hFej_c2.eventually (by norm_num)] with p hp
          have hline : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
            (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
          exact ((hp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.2 hline).deriv
        have hd_diff_pair : DifferentiableAt ℝ (fun p : ℝ × ℝ => deriv (fun s => (e_q j) (H p.1 s)) p.2) (u 0, u 1) :=
          hfd_diff.congr_of_eventuallyEq hev_d
        have hpair_diff : DifferentiableAt ℝ (fun w : Euc 2 => (w 0, w 1)) u :=
          (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).differentiableAt.prodMk
            (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).differentiableAt
        have hcoef_diff : DifferentiableAt ℝ (fun w : Euc 2 => -(Real.cos (w 1 - j.1.2))⁻¹) u :=
          (((Real.differentiableAt_cos.comp u
            ((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).differentiableAt.sub_const _)).inv
            hcos_pos.ne').neg)
        exact (hcoef_diff.smul (hd_diff_pair.comp u hpair_diff)).differentiableWithinAt
      obtain ⟨v, hv_norm, hv_not⟩ :=
        exists_small_avoiding_image_of_lt (m := 2) (n := 4) (by norm_num) hfbad_diff hε₄_pos
      have hv_e3 : ‖v‖ < ε₃ := lt_of_lt_of_le hv_norm hε₄_le
      have hv_e2 : ‖v‖ < ε₂ := lt_of_lt_of_le hv_e3 hε₃_le
      have hv_e1 : ‖v‖ < ε₁ := lt_of_lt_of_le hv_e2 hε₂_le
      have hv_ev : ‖v‖ < ε_v := lt_of_lt_of_le hv_e1 hε₁_le
      refine ⟨Hv v, hHv_sm v hv_ev, hHv_per v, ?_, ?_, hε₁_U v hv_e1, hε₂_PBox v hv_e2, hε₃_ends v hv_e3, ?_⟩
      · intro t ht θ
        rw [hHv_zero v t θ (hφ_supp t θ (Or.inl fun h => by linarith [hq_lo j, h.1]))]
        exact hH_0 t ht θ
      · intro t ht θ
        rw [hHv_zero v t θ (hφ_supp t θ (Or.inl fun h => by linarith [hq_hi j, h.2]))]
        exact hH_1 t ht θ
      · intro q hq z hz
        rcases Finset.mem_insert.mp hq with hqj | hqS
        · rw [hqj] at hz ⊢
          -- Show `deriv (fun s => (e_q j) (Hv v z.1 s)) z.2 ≠ 0` using `v ∉ f_bad '' S_euc`!
          have hz_PBox_open : z.2 ∈ Set.Ioo (j.1.2 - δθ_q j) (j.1.2 + δθ_q j) :=
            ⟨by linarith [hz.2.1, hδθq_pos j], by linarith [hz.2.2, hδθq_pos j]⟩
          have hev_s : (fun s => (e_q j) (Hv v z.1 s)) =ᶠ[𝓝 z.2]
              fun s => (e_q j) (H z.1 s) + (perSinBump j.1.2 (δθ_q j) s) • v := by
            filter_upwards [isOpen_Ioo.mem_nhds hz_PBox_open] with s hs
            have hzt : z.1 ∈ Set.Icc (j.1.1 - 2 * rt_q j) (j.1.1 + 2 * rt_q j) :=
              ⟨by linarith [hz.1.1, hrtq_pos j], by linarith [hz.1.2, hrtq_pos j]⟩
            rw [(hHv_chart v hv_ev z.1 hzt s ⟨hs.1.le, hs.2.le⟩).2]
            dsimp only [φ]
            rw [bump1D_one (hrtq_pos j) hz.1, one_mul]
          -- Wait: at `|z.2 - j.1.2| = δθ_q j / 2`, `perSinBump` STILL has derivative `cos (z.2 - j.1.2)`
          -- because `perBump = 1` on `|s - c| ≤ δ/2` AND `smoothTransition`'s derivative vanishes at `1`!
          -- EVEN SIMPLER: check `deriv (perSinBump j.1.2 (δθ_q j)) z.2` directly:
          -- Wait: for `|z.2 - c| = δ/2`, `perBump` is smooth, equal to `1` on `[-δ/2, δ/2]`, so its deriv at `±δ/2` is `0`!
          -- Let's prove `HasDerivAt (perSinBump j.1.2 (δθ_q j)) (Real.cos (z.2 - j.1.2)) z.2` for ALL `|z.2 - c| ≤ δ/2`!
          have hpb_z2 : perBump j.1.2 (δθ_q j) z.2 = 1 :=
            perBump_one_of_abs_le (hδθq_pos j) (by linarith [hδθq_lt j, Real.pi_pos])
              (abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
          have hpb_deriv0 : HasDerivAt (perBump j.1.2 (δθ_q j)) 0 z.2 := by
            have hpb_c := (contDiff_perBump j.1.2 (δθ_q j)).differentiable (by simp) z.2
            have hmax : IsLocalMax (perBump j.1.2 (δθ_q j)) z.2 :=
              Filter.Eventually.of_forall fun s => by
                change perBump j.1.2 (δθ_q j) s ≤ perBump j.1.2 (δθ_q j) z.2
                rw [hpb_z2]
                exact (perBump_Icc _ _ s).2
            rw [← hmax.deriv_eq_zero]; exact hpb_c.hasDerivAt
          have hpsb_deriv : HasDerivAt (perSinBump j.1.2 (δθ_q j)) (Real.cos (z.2 - j.1.2)) z.2 := by
            have hsin : HasDerivAt (fun s => Real.sin (s - j.1.2)) (Real.cos (z.2 - j.1.2)) z.2 := by
              have h1 := (Real.hasDerivAt_sin (z.2 - j.1.2)).comp z.2 ((hasDerivAt_id' z.2).sub_const j.1.2)
              simpa [Function.comp_def] using h1
            have hmul := hsin.mul hpb_deriv0
            rw [hpb_z2, mul_one, mul_zero, add_zero] at hmul
            exact hmul
          have hH_d : DifferentiableAt ℝ (fun s => (e_q j) (H z.1 s)) z.2 := by
            have hsrc : H z.1 z.2 ∈ (e_q j).source :=
              hH_PBox j hj_Fall z ⟨⟨by linarith [hz.1.1, hrtq_pos j], by linarith [hz.1.2, hrtq_pos j]⟩,
                ⟨by linarith [hz.2.1, hδθq_pos j], by linarith [hz.2.2, hδθq_pos j]⟩⟩
            have hcd : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ (fun s => (e_q j) (H z.1 s)) z.2 :=
              ((contMDiffOn_of_mem_maximalAtlas (heq_ma j)).contMDiffAt ((e_q j).open_source.mem_nhds hsrc)).comp z.2
                (hH_sm.comp (contMDiff_const.prodMk contMDiff_id) z.2)
            exact (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
          have hsum_d := hH_d.hasDerivAt.add (hpsb_deriv.smul_const v)
          have hderiv_eq : deriv (fun s => (e_q j) (Hv v z.1 s)) z.2 =
              deriv (fun s => (e_q j) (H z.1 s)) z.2 + Real.cos (z.2 - j.1.2) • v := by
            rw [hev_s.deriv_eq]; exact hsum_d.deriv
          rw [hderiv_eq]
          intro hzero
          have hcos_pos : 0 < Real.cos (z.2 - j.1.2) := by
            apply Real.cos_pos_of_mem_Ioo
            have hlt := hδθq_lt j
            have hpos := hδθq_pos j
            exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
          apply hv_not
          refine ⟨WithLp.toLp 2 ![z.1, z.2], ?_, ?_⟩
          · change (z.1, z.2) ∈ Box j; exact hz
          · dsimp only [f_bad]
            change -(Real.cos (z.2 - j.1.2))⁻¹ • deriv (fun s => (e_q j) (H z.1 s)) z.2 = v
            have h1 : Real.cos (z.2 - j.1.2) • v = -deriv (fun s => (e_q j) (H z.1 s)) z.2 := eq_neg_of_add_eq_zero_right hzero
            calc -(Real.cos (z.2 - j.1.2))⁻¹ • deriv (fun s => (e_q j) (H z.1 s)) z.2
                = (Real.cos (z.2 - j.1.2))⁻¹ • (-deriv (fun s => (e_q j) (H z.1 s)) z.2) := by rw [smul_neg, neg_smul]
              _ = (Real.cos (z.2 - j.1.2))⁻¹ • (Real.cos (z.2 - j.1.2) • v) := by rw [← h1]
              _ = v := by rw [smul_smul, inv_mul_cancel₀ hcos_pos.ne', one_smul]
        · exact hε₄_S v hv_norm q hqS z hz
  obtain ⟨H, hH_sm, hH_per, hH_0, hH_1, hH_U, hH_PBox, hH_ends, hH_Fall⟩ := hInd F_all Subset.rfl
  refine ⟨H, hH_sm, hH_per, hH_0, hH_1, hH_U, ?_⟩
  intro t ht θ ch hch_ma hch_src
  -- Shift `θ` into `[0, 2π]`!
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have h1 := Int.floor_le (θ / (2 * Real.pi)); have h2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
    rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
    exact ⟨by dsimp [θ']; linarith, by dsimp [θ']; linarith⟩
  have hshift : ∀ s : ℝ, H t (s - (k : ℝ) * (2 * Real.pi)) = H t s := fun s =>
    periodic_eq_of_cos_sin_eq (hH_per t)
      (by rw [show s - (k : ℝ) * (2 * Real.pi) = s + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
            Real.cos_add_int_mul_two_pi])
      (by rw [show s - (k : ℝ) * (2 * Real.pi) = s + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
            Real.sin_add_int_mul_two_pi])
  have hsrc' : H t θ' ∈ ch.source := by dsimp [θ']; rwa [hshift θ]
  have hderiv_eq : deriv (fun s => ch (H t s)) θ = deriv (fun s => ch (H t s)) θ' := by
    have hcomp : (fun s => ch (H t s)) = (fun s => ch (H t (s - (k : ℝ) * (2 * Real.pi)))) :=
      funext fun s => by rw [hshift s]
    conv_lhs => rw [hcomp]
    exact deriv_comp_sub_const (f := fun s => ch (H t s)) ((k : ℝ) * (2 * Real.pi)) θ
  rw [hderiv_eq]
  by_cases hmid : t ∈ Set.Icc (1 / 8 + η / 4) (7 / 8 - η / 4)
  · obtain ⟨q, hqF, hq_in⟩ := Set.mem_iUnion₂.mp (hFall_cov (show (t, θ') ∈ K_cov from ⟨hmid, hθ'_mem⟩))
    have hq_box : (t, θ') ∈ Box q := ⟨⟨hq_in.1.1.le, hq_in.1.2.le⟩, ⟨hq_in.2.1.le, hq_in.2.2.le⟩⟩
    have hq_pbox : (t, θ') ∈ PBox q :=
      ⟨⟨by linarith [hq_box.1.1, hrtq_pos q], by linarith [hq_box.1.2, hrtq_pos q]⟩,
       ⟨by linarith [hq_box.2.1, hδθq_pos q], by linarith [hq_box.2.2, hδθq_pos q]⟩⟩
    exact (deriv_chart_ne_zero_iff (hH_sm.comp (contMDiff_const.prodMk contMDiff_id))
      (heq_ma q) hch_ma (hH_PBox q hqF (t, θ') hq_pbox) hsrc').mp (hH_Fall q hqF (t, θ') hq_box)
  · have hend : (t, θ') ∈ K_ends := by
      refine ⟨?_, hθ'_mem⟩
      by_cases h1 : t ≤ 1 / 8 + η / 4
      · exact Or.inl ⟨ht.1, h1⟩
      · have h2 : 7 / 8 - η / 4 ≤ t := by by_contra hlt; push Not at hlt; exact hmid ⟨(not_le.mp h1).le, hlt.le⟩
        exact Or.inr ⟨h2, ht.2⟩
    obtain ⟨q, hqE, hq_ball⟩ := Set.mem_iUnion₂.mp (hEfin_cov hend)
    have hpair := hH_ends q hqE (t, θ') ⟨Metric.ball_subset_closedBall hq_ball, hend⟩
    exact (deriv_chart_ne_zero_iff (hH_sm.comp (contMDiff_const.prodMk contMDiff_id))
      (IsManifold.chart_mem_maximalAtlas _) hch_ma hpair.1 hsrc').mp hpair.2

end Part2SmoothCircleIsotopy4D

end Poincare4DModern.Outer
