import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4BodyPush_Stage3Gauge4D
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2B — Closed-Form 4D Rodrigues Upper-Hemisphere Boundary-Twist Model
(`OAI_SwarmP1BDirect_Step2_RodriguesModel4D`)

Pure `ℝ`/`ℂ`/`Euc2` closed-form model for Freedman–Quinn §1.3 boundary twists of ANY integer
degree `w : ℤ` (even or odd, zero or nonzero, no loop over `|w|`):
- Given `h(θ) = (c, s) = l4BodyPush_localizedCirclePow w θ ∈ S¹` and smooth decreasing
  `λ(r) ∈ [0, 1]` (`= 1` for `r ≤ s_a`, `= 0` for `r ≥ s_b`, unique `λ(s_*) = 1/2` with `λ'(s_*) < 0`),
  defines `v(c, s, λ) = (λ(1-λ)(1-c), -((1-λ) + λ c), -λ s) ∈ ℝ³ \ {0}` and `u = v / ‖v‖ ∈ S²`.
- Note `u.1 ≥ 0` everywhere, so `1 + u.1 ≥ 1 > 0` everywhere, yielding an explicit global `C^∞`
  positively oriented orthonormal frame `(f₁(u), f₂(u))` for `u^⊥` with `det [u | f₁ | f₂] = 1`:
  - at `λ = 0`: `u = (0, -1, 0)`, `f₁ = (1, 0, 0)`, `f₂ = (0, 0, 1)` (matches untwisted `outletChart`);
  - at `λ = 1`: `u = (0, -c, -s)`, `[f₁ | f₂] = R(-α)` in basis `((1,0,0), (0,-s,c))`
    (matches `swarmNormalGauge h ∘ outletChart` on both sides `r < 0` and `r > 0`!);
  - for `(c, s) = (1, 0)` (outside `quarterTurnArc`): `u = (0, -1, 0)`, `f₁ = (1,0,0)`, `f₂ = (0,0,1)`
    for ALL `λ ∈ [0, 1]`;
  - exact hits with `{x = y = 0}` for `r > 0`: `λ(r) = 1/2 ∧ c = -1 ∧ s = 0` — finitely many
    (`|w|`) points `(s_*, τ_j)` with `τ_j ∈ Ioo (3/16) (5/16)`, all strictly transverse with
    diagonal `2×2` normal Jacobian `det = 4 s_*² λ'(s_*) α'(τ_j) ≠ 0`!
- Also provides the globally `C^∞` null-winding phase `p1bStep2_rodNullPhase w` on `Euc2 \ {0}`
  and the perturbative `arctan` angle-lift builder `p1bStep2_angleLift_of_pos_inner`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Real
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

/-! ## Section 1 — Strict Monotonicity & Positive Derivative of `Real.smoothTransition` -/

section SmoothTransitionDeriv

lemma p1bStep2_expNegInvGlue_hasDerivAt_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * Real.exp (-x⁻¹)) x := by
  have hev : expNegInvGlue =ᶠ[𝓝 x] fun y => Real.exp (-y⁻¹) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y (hy : 0 < y) => by
      simp [expNegInvGlue, not_le.mpr hy]
  have hd : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹))
      (Real.exp (-x⁻¹) * -(-(x ^ 2)⁻¹)) x :=
    ((hasDerivAt_inv hx.ne').neg).exp
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [neg_neg, inv_pow, mul_comm]

lemma p1bStep2_smoothTransition_hasDerivAt_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt Real.smoothTransition d x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hf := p1bStep2_expNegInvGlue_hasDerivAt_pos hx0
  have hg₀ := p1bStep2_expNegInvGlue_hasDerivAt_pos h1x
  have hg : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
      (-((1 - x)⁻¹ ^ 2 * Real.exp (-(1 - x)⁻¹))) x := by
    have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      exact h.congr_deriv (by norm_num)
    exact (hg₀.comp x hsub).congr_deriv (by ring)
  have hden_pos : 0 < expNegInvGlue x + expNegInvGlue (1 - x) :=
    Real.smoothTransition.pos_denom x
  have hdiv : HasDerivAt Real.smoothTransition _ x :=
    hf.div (hf.add hg) hden_pos.ne'
  refine ⟨_, ?_, hdiv⟩
  have hfx : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, hx0.not_ge]
  have hgx : expNegInvGlue (1 - x) = Real.exp (-(1 - x)⁻¹) := by simp [expNegInvGlue, h1x.not_ge]
  rw [hfx, hgx]
  refine div_pos ?_ (sq_pos_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)))
  have hnum : x⁻¹ ^ 2 * Real.exp (-x⁻¹) * (Real.exp (-x⁻¹) + Real.exp (-(1 - x)⁻¹)) -
      Real.exp (-x⁻¹) * (x⁻¹ ^ 2 * Real.exp (-x⁻¹) + -((1 - x)⁻¹ ^ 2 * Real.exp (-(1 - x)⁻¹))) =
      (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) * (Real.exp (-x⁻¹) * Real.exp (-(1 - x)⁻¹)) := by ring
  rw [hnum]
  exact mul_pos (add_pos (sq_pos_of_pos (inv_pos.mpr hx0)) (sq_pos_of_pos (inv_pos.mpr h1x)))
    (mul_pos (Real.exp_pos _) (Real.exp_pos _))

lemma p1bStep2_smoothTransition_strictMonoOn : StrictMonoOn Real.smoothTransition (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    Real.smoothTransition.continuous.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  obtain ⟨d, hd_pos, hd⟩ := p1bStep2_smoothTransition_hasDerivAt_pos hx.1 hx.2
  rwa [hd.deriv]

lemma p1bStep2_smoothTransition_half : Real.smoothTransition (1 / 2 : ℝ) = 1 / 2 := by
  unfold Real.smoothTransition
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hp : 0 < expNegInvGlue (1 / 2 : ℝ) := expNegInvGlue.pos_of_pos (by norm_num)
  rw [h1]; field_simp [hp.ne']; ring

lemma p1bStep2_smoothTransition_eq_half_iff (x : ℝ) :
    Real.smoothTransition x = 1 / 2 ↔ x = 1 / 2 := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases le_or_gt x 0 with hx0 | hx0
      · rw [Real.smoothTransition.zero_of_nonpos hx0] at h; norm_num at h
      · have := p1bStep2_smoothTransition_strictMonoOn ⟨hx0.le, by linarith⟩
          ⟨by norm_num, by norm_num⟩ hlt
        rw [p1bStep2_smoothTransition_half] at this; linarith
    · rcases le_or_gt 1 x with hx1 | hx1
      · rw [Real.smoothTransition.one_of_one_le hx1] at h; norm_num at h
      · have := p1bStep2_smoothTransition_strictMonoOn ⟨by norm_num, by norm_num⟩
          ⟨by linarith, hx1.le⟩ hgt
        rw [p1bStep2_smoothTransition_half] at this; linarith
  · rintro rfl; exact p1bStep2_smoothTransition_half

/-- Smooth angular bump `β : ℝ → ℝ` matching `l4BodyPush_localizedCirclePow` (`0` on `≤ 3/16`,
`1` on `≥ 5/16`, strictly positive derivative on `Ioo (3/16) (5/16)`). -/
def p1bStep2_rodBeta (τ : ℝ) : ℝ :=
  Real.smoothTransition ((τ - (3 / 16 : ℝ)) / (1 / 8 : ℝ))

lemma p1bStep2_rodBeta_contDiff : ContDiff ℝ ∞ p1bStep2_rodBeta :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma p1bStep2_rodBeta_bounds (τ : ℝ) : 0 ≤ p1bStep2_rodBeta τ ∧ p1bStep2_rodBeta τ ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma p1bStep2_rodBeta_zero_of_le {τ : ℝ} (h : τ ≤ 3 / 16) : p1bStep2_rodBeta τ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma p1bStep2_rodBeta_one_of_ge {τ : ℝ} (h : 5 / 16 ≤ τ) : p1bStep2_rodBeta τ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma p1bStep2_rodBeta_hasDerivAt_pos {τ : ℝ} (h1 : 3 / 16 < τ) (h2 : τ < 5 / 16) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt p1bStep2_rodBeta d τ := by
  obtain ⟨d₀, hd₀_pos, hd₀⟩ :=
    p1bStep2_smoothTransition_hasDerivAt_pos (x := (τ - 3 / 16) / (1 / 8)) (by linarith) (by linarith)
  have hlin : HasDerivAt (fun t : ℝ => (t - (3 / 16 : ℝ)) / (1 / 8 : ℝ)) 8 τ :=
    (((hasDerivAt_id τ).sub (hasDerivAt_const τ (3 / 16 : ℝ))).div_const (1 / 8 : ℝ)).congr_deriv
      (by norm_num)
  exact ⟨d₀ * 8, by linarith, hd₀.comp τ hlin⟩

lemma p1bStep2_rodBeta_strictMonoOn :
    StrictMonoOn p1bStep2_rodBeta (Icc (3 / 16 : ℝ) (5 / 16)) := by
  intro x hx y hy hxy
  exact p1bStep2_smoothTransition_strictMonoOn
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)

/-- Smooth decreasing radial cutoff `λ(s) ∈ [0, 1]`, equal to `1` for `s ≤ s_a` (incl. `s < 0`!)
and `0` for `s ≥ s_b`, with unique midpoint `λ((s_a + s_b)/2) = 1/2` and negative derivative there. -/
def p1bStep2_rodLambda (s_a s_b s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s - s_a) / (s_b - s_a))

lemma p1bStep2_rodLambda_contDiff (s_a s_b : ℝ) : ContDiff ℝ ∞ (p1bStep2_rodLambda s_a s_b) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

lemma p1bStep2_rodLambda_bounds (s_a s_b s : ℝ) :
    0 ≤ p1bStep2_rodLambda s_a s_b s ∧ p1bStep2_rodLambda s_a s_b s ≤ 1 := by
  unfold p1bStep2_rodLambda
  exact ⟨by linarith [Real.smoothTransition.le_one ((s - s_a) / (s_b - s_a))],
    by linarith [Real.smoothTransition.nonneg ((s - s_a) / (s_b - s_a))]⟩

lemma p1bStep2_rodLambda_eq_one {s_a s_b s : ℝ} (hab : s_a < s_b) (hs : s ≤ s_a) :
    p1bStep2_rodLambda s_a s_b s = 1 := by
  unfold p1bStep2_rodLambda
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    sub_zero]

lemma p1bStep2_rodLambda_eq_zero {s_a s_b s : ℝ} (hab : s_a < s_b) (hs : s_b ≤ s) :
    p1bStep2_rodLambda s_a s_b s = 0 := by
  unfold p1bStep2_rodLambda
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith)), sub_self]

lemma p1bStep2_rodLambda_eq_half_iff {s_a s_b s : ℝ} (hab : s_a < s_b) :
    p1bStep2_rodLambda s_a s_b s = 1 / 2 ↔ s = (s_a + s_b) / 2 := by
  unfold p1bStep2_rodLambda
  have h1 : 1 - Real.smoothTransition ((s - s_a) / (s_b - s_a)) = 1 / 2 ↔
      Real.smoothTransition ((s - s_a) / (s_b - s_a)) = 1 / 2 := by constructor <;> intro h <;> linarith
  rw [h1, p1bStep2_smoothTransition_eq_half_iff, div_eq_iff (sub_ne_zero.mpr hab.ne')]
  constructor <;> intro h <;> linarith

lemma p1bStep2_rodLambda_hasDerivAt_mid_neg {s_a s_b : ℝ} (hab : s_a < s_b) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt (p1bStep2_rodLambda s_a s_b) d ((s_a + s_b) / 2) := by
  have hpos : 0 < s_b - s_a := sub_pos.mpr hab
  have harg : ((s_a + s_b) / 2 - s_a) / (s_b - s_a) = 1 / 2 := by
    field_simp [hpos.ne']; ring
  obtain ⟨d₀, hd₀_pos, hd₀⟩ :=
    p1bStep2_smoothTransition_hasDerivAt_pos (x := 1 / 2) (by norm_num) (by norm_num)
  have hlin : HasDerivAt (fun s : ℝ => (s - s_a) / (s_b - s_a)) (1 / (s_b - s_a)) ((s_a + s_b) / 2) :=
    (((hasDerivAt_id ((s_a + s_b) / 2)).sub (hasDerivAt_const _ s_a)).div_const (s_b - s_a)).congr_deriv
      (by ring)
  have hd₀' : HasDerivAt Real.smoothTransition d₀ (((s_a + s_b) / 2 - s_a) / (s_b - s_a)) := by
    rw [harg]; exact hd₀
  have hcomp : HasDerivAt (fun s : ℝ => Real.smoothTransition ((s - s_a) / (s_b - s_a)))
      (d₀ * (1 / (s_b - s_a))) ((s_a + s_b) / 2) :=
    show HasDerivAt (Real.smoothTransition ∘ fun s : ℝ => (s - s_a) / (s_b - s_a)) _ _ from
      hd₀'.comp ((s_a + s_b) / 2) hlin
  refine ⟨-(d₀ * (1 / (s_b - s_a))), neg_lt_zero.mpr (mul_pos hd₀_pos (one_div_pos.mpr hpos)), ?_⟩
  exact ((hasDerivAt_const ((s_a + s_b) / 2) (1 : ℝ)).sub hcomp).congr_deriv (by ring)

end SmoothTransitionDeriv

/-! ## Section 2 — Upper-Hemisphere Rodrigues Vector `u(c, s, λ)` & Orthonormal Frame `(f₁, f₂)` -/

section RodriguesAlgebra

abbrev R3 := ℝ × ℝ × ℝ

def p1bStep2_dot3 (p q : R3) : ℝ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2
def p1bStep2_sqNorm3 (p : R3) : ℝ := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2
def p1bStep2_det3 (u v w : R3) : ℝ :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) -
  u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
  u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

/-- Nonvanishing upper-hemisphere chord vector `v(c, s, λ) ∈ ℝ³ \ {0}`. -/
def p1bStep2_rodVec (c s lam : ℝ) : R3 :=
  (lam * (1 - lam) * (1 - c), -((1 - lam) + lam * c), -lam * s)

/-- Unit direction `u(c, s, λ) = v / ‖v‖ ∈ S²` with `u.1 ≥ 0` everywhere. -/
def p1bStep2_rodUnit (c s lam : ℝ) : R3 :=
  let v := p1bStep2_rodVec c s lam
  let n := Real.sqrt (p1bStep2_sqNorm3 v)
  (v.1 / n, v.2.1 / n, v.2.2 / n)

/-- First canonical tangent frame vector of `u^⊥` (valid on `u.1 > -1`). -/
def p1bStep2_rodF1 (u : R3) : R3 :=
  (-u.2.1, 1 - u.2.1 ^ 2 / (1 + u.1), -(u.2.1 * u.2.2) / (1 + u.1))

/-- Second canonical tangent frame vector of `u^⊥` (valid on `u.1 > -1`). -/
def p1bStep2_rodF2 (u : R3) : R3 :=
  (-u.2.2, -(u.2.1 * u.2.2) / (1 + u.1), 1 - u.2.2 ^ 2 / (1 + u.1))

lemma p1bStep2_rodVec_hit_iff {c s lam : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    ((p1bStep2_rodVec c s lam).2.1 = 0 ∧ (p1bStep2_rodVec c s lam).2.2 = 0) ↔
      (lam = 1 / 2 ∧ c = -1 ∧ s = 0) := by
  constructor
  · rintro ⟨hx, hy⟩
    simp only [p1bStep2_rodVec] at hx hy
    have hlam_ne : lam ≠ 0 := by intro h0; rw [h0] at hx; norm_num at hx
    have hs0 : s = 0 := by
      have : lam * s = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hlam_ne
    have hc_sq : c ^ 2 = 1 := by rw [hs0] at hcs; linarith
    have hc_cases : c = 1 ∨ c = -1 := sq_eq_one_iff.mp hc_sq
    rcases hc_cases with rfl | rfl
    · exfalso; linarith
    · exact ⟨by linarith, rfl, hs0⟩
  · rintro ⟨rfl, rfl, rfl⟩; simp [p1bStep2_rodVec]; norm_num

lemma p1bStep2_rodVec_sqNorm_pos {c s lam : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    0 < p1bStep2_sqNorm3 (p1bStep2_rodVec c s lam) := by
  unfold p1bStep2_sqNorm3
  by_cases hhit : (p1bStep2_rodVec c s lam).2.1 = 0 ∧ (p1bStep2_rodVec c s lam).2.2 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := (p1bStep2_rodVec_hit_iff hcs hl0 hl1).mp hhit
    simp [p1bStep2_rodVec]; norm_num
  · rw [not_and_or] at hhit
    rcases hhit with h | h
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (p1bStep2_rodVec c s lam).1,
        sq_nonneg (p1bStep2_rodVec c s lam).2.2]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (p1bStep2_rodVec c s lam).1,
        sq_nonneg (p1bStep2_rodVec c s lam).2.1]

lemma p1bStep2_rodVec_fst_nonneg {c s lam : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    0 ≤ (p1bStep2_rodVec c s lam).1 := by
  simp only [p1bStep2_rodVec]
  have hc_le : c ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
  exact mul_nonneg (mul_nonneg hl0 (by linarith)) (by linarith)

lemma p1bStep2_rodUnit_sqNorm {c s lam : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    p1bStep2_sqNorm3 (p1bStep2_rodUnit c s lam) = 1 := by
  have hp := p1bStep2_rodVec_sqNorm_pos hcs hl0 hl1
  simp only [p1bStep2_rodUnit]
  unfold p1bStep2_sqNorm3 at hp ⊢
  have hsq : Real.sqrt ((p1bStep2_rodVec c s lam).1 ^ 2 + (p1bStep2_rodVec c s lam).2.1 ^ 2 +
      (p1bStep2_rodVec c s lam).2.2 ^ 2) ^ 2 =
      (p1bStep2_rodVec c s lam).1 ^ 2 + (p1bStep2_rodVec c s lam).2.1 ^ 2 +
      (p1bStep2_rodVec c s lam).2.2 ^ 2 := Real.sq_sqrt hp.le
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hsq, div_self hp.ne']

lemma p1bStep2_rodUnit_fst_nonneg {c s lam : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    0 ≤ (p1bStep2_rodUnit c s lam).1 :=
  div_nonneg (p1bStep2_rodVec_fst_nonneg hcs hl0 hl1) (Real.sqrt_nonneg _)

lemma p1bStep2_rodUnit_lam_zero (c s : ℝ) :
    p1bStep2_rodUnit c s 0 = (0, -1, 0) := by
  simp [p1bStep2_rodUnit, p1bStep2_rodVec, p1bStep2_sqNorm3]

lemma p1bStep2_rodUnit_lam_one {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    p1bStep2_rodUnit c s 1 = (0, -c, -s) := by
  have hv : p1bStep2_rodVec c s 1 = (0, -c, -s) := by simp [p1bStep2_rodVec]
  have hsq : p1bStep2_sqNorm3 (0, -c, -s) = 1 := by simp only [p1bStep2_sqNorm3]; linarith
  simp [p1bStep2_rodUnit, hv, hsq]

lemma p1bStep2_rodUnit_id (lam : ℝ) :
    p1bStep2_rodUnit 1 0 lam = (0, -1, 0) := by
  have hv : p1bStep2_rodVec 1 0 lam = (0, -1, 0) := by
    simp [p1bStep2_rodVec]
  simp [p1bStep2_rodUnit, hv, p1bStep2_sqNorm3]

lemma p1bStep2_rodUnit_hit_iff {c s lam : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    ((p1bStep2_rodUnit c s lam).2.1 = 0 ∧ (p1bStep2_rodUnit c s lam).2.2 = 0) ↔
      (lam = 1 / 2 ∧ c = -1 ∧ s = 0) := by
  have hn : Real.sqrt (p1bStep2_sqNorm3 (p1bStep2_rodVec c s lam)) ≠ 0 :=
    (Real.sqrt_pos.mpr (p1bStep2_rodVec_sqNorm_pos hcs hl0 hl1)).ne'
  simp only [p1bStep2_rodUnit, div_eq_zero_iff, hn, or_false]
  exact p1bStep2_rodVec_hit_iff hcs hl0 hl1

lemma p1bStep2_rodUnit_at_hit :
    p1bStep2_rodUnit (-1) 0 (1 / 2) = (1, 0, 0) := by
  have hv : p1bStep2_rodVec (-1) 0 (1 / 2) = (1 / 2, 0, 0) := by simp [p1bStep2_rodVec]; norm_num
  have hrt : Real.sqrt (p1bStep2_sqNorm3 (1 / 2, 0, 0)) = 1 / 2 := by
    have h1 : p1bStep2_sqNorm3 (1 / 2, 0, 0) = (1 / 2) ^ 2 := by simp [p1bStep2_sqNorm3]
    rw [h1, Real.sqrt_sq (by norm_num)]
  simp only [p1bStep2_rodUnit]
  rw [hv, hrt]; norm_num

lemma p1bStep2_rodF1_at_std : p1bStep2_rodF1 (0, -1, 0) = (1, 0, 0) := by
  simp [p1bStep2_rodF1]

lemma p1bStep2_rodF2_at_std : p1bStep2_rodF2 (0, -1, 0) = (0, 0, 1) := by
  simp [p1bStep2_rodF2]

lemma p1bStep2_rodF1_at_rot {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    p1bStep2_rodF1 (0, -c, -s) = (c, s ^ 2, -(c * s)) := by
  simp only [p1bStep2_rodF1, add_zero, div_one, neg_neg, neg_mul_neg]
  exact Prod.ext rfl (Prod.ext (by linarith) rfl)

lemma p1bStep2_rodF2_at_rot {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    p1bStep2_rodF2 (0, -c, -s) = (s, -(c * s), c ^ 2) := by
  simp only [p1bStep2_rodF2, add_zero, div_one, neg_neg, neg_mul_neg]
  exact Prod.ext rfl (Prod.ext rfl (by linarith))

lemma p1bStep2_rodFrame_orthonormal {u : R3} (hu : p1bStep2_sqNorm3 u = 1) (ha : -1 < u.1) :
    p1bStep2_dot3 u (p1bStep2_rodF1 u) = 0 ∧
    p1bStep2_dot3 u (p1bStep2_rodF2 u) = 0 ∧
    p1bStep2_dot3 (p1bStep2_rodF1 u) (p1bStep2_rodF2 u) = 0 ∧
    p1bStep2_sqNorm3 (p1bStep2_rodF1 u) = 1 ∧
    p1bStep2_sqNorm3 (p1bStep2_rodF2 u) = 1 ∧
    p1bStep2_det3 u (p1bStep2_rodF1 u) (p1bStep2_rodF2 u) = 1 := by
  rcases u with ⟨a, x, y⟩
  have h1a : 1 + a ≠ 0 := by linarith
  have haxy : x ^ 2 + y ^ 2 = 1 - a ^ 2 := by
    simp only [p1bStep2_sqNorm3] at hu; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [p1bStep2_dot3, p1bStep2_rodF1]; field_simp [h1a]; linear_combination -x * haxy
  · simp only [p1bStep2_dot3, p1bStep2_rodF2]; field_simp [h1a]; linear_combination -y * haxy
  · simp only [p1bStep2_dot3, p1bStep2_rodF1, p1bStep2_rodF2]; field_simp [h1a]
    linear_combination x * y * haxy
  · simp only [p1bStep2_sqNorm3, p1bStep2_rodF1]; field_simp [h1a]
    linear_combination x ^ 2 * haxy
  · simp only [p1bStep2_sqNorm3, p1bStep2_rodF2]; field_simp [h1a]
    linear_combination y ^ 2 * haxy
  · simp only [p1bStep2_det3, p1bStep2_rodF1, p1bStep2_rodF2]; field_simp [h1a]
    linear_combination (a + 1) * haxy

lemma p1bStep2_det3_add_perp {u f₁ f₂ w : R3}
    (hu : p1bStep2_sqNorm3 u = 1) (h1 : p1bStep2_dot3 u f₁ = 0) (h2 : p1bStep2_dot3 u f₂ = 0)
    (h12 : p1bStep2_dot3 f₁ f₂ = 0) (hn1 : p1bStep2_sqNorm3 f₁ = 1) (hn2 : p1bStep2_sqNorm3 f₂ = 1)
    (hd : p1bStep2_det3 u f₁ f₂ = 1) (hw : p1bStep2_dot3 u w = 0) :
    p1bStep2_det3 (u.1 + w.1, u.2.1 + w.2.1, u.2.2 + w.2.2) f₁ f₂ = 1 := by
  have hcr : (f₁.2.1 * f₂.2.2 - f₁.2.2 * f₂.2.1, -(f₁.1 * f₂.2.2 - f₁.2.2 * f₂.1),
      f₁.1 * f₂.2.1 - f₁.2.1 * f₂.1) = u := by
    rcases u with ⟨ua, ux, uy⟩; rcases f₁ with ⟨a1, x1, y1⟩; rcases f₂ with ⟨a2, x2, y2⟩
    simp only [p1bStep2_dot3, p1bStep2_sqNorm3, p1bStep2_det3] at *
    have hlag : (x1 * y2 - y1 * x2) ^ 2 + (-(a1 * y2 - y1 * a2)) ^ 2 + (a1 * x2 - x1 * a2) ^ 2 =
        (a1 ^ 2 + x1 ^ 2 + y1 ^ 2) * (a2 ^ 2 + x2 ^ 2 + y2 ^ 2) - (a1 * a2 + x1 * x2 + y1 * y2) ^ 2 := by ring
    have hcn : (x1 * y2 - y1 * x2) ^ 2 + (-(a1 * y2 - y1 * a2)) ^ 2 + (a1 * x2 - x1 * a2) ^ 2 = 1 := by
      rw [hlag, hn1, hn2, h12]; norm_num
    have hdiff : (x1 * y2 - y1 * x2 - ua) ^ 2 + (-(a1 * y2 - y1 * a2) - ux) ^ 2 +
        (a1 * x2 - x1 * a2 - uy) ^ 2 = 0 := by linear_combination hcn + hu - 2 * hd
    have s1 := sq_nonneg (x1 * y2 - y1 * x2 - ua)
    have s2 := sq_nonneg (-(a1 * y2 - y1 * a2) - ux)
    have s3 := sq_nonneg (a1 * x2 - x1 * a2 - uy)
    have e1 : x1 * y2 - y1 * x2 = ua := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hdiff, s1, s2, s3]))
    have e2 : -(a1 * y2 - y1 * a2) = ux := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hdiff, s1, s2, s3]))
    have e3 : a1 * x2 - x1 * a2 = uy := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hdiff, s1, s2, s3]))
    exact Prod.ext e1 (Prod.ext e2 e3)
  have e1 : f₁.2.1 * f₂.2.2 - f₁.2.2 * f₂.2.1 = u.1 := congrArg Prod.fst hcr
  have e2 : -(f₁.1 * f₂.2.2 - f₁.2.2 * f₂.1) = u.2.1 := congrArg (fun p : R3 => p.2.1) hcr
  have e3 : f₁.1 * f₂.2.1 - f₁.2.1 * f₂.1 = u.2.2 := congrArg (fun p : R3 => p.2.2) hcr
  simp only [p1bStep2_det3, p1bStep2_dot3, p1bStep2_sqNorm3] at hw hu ⊢
  linear_combination (u.1 + w.1) * e1 + (u.2.1 + w.2.1) * e2 + (u.2.2 + w.2.2) * e3 + hu + hw

lemma p1bStep2_rodUnit_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {c s lam : E → ℝ}
    (hc : ContDiffOn ℝ ∞ c S) (hs : ContDiffOn ℝ ∞ s S) (hlam : ContDiffOn ℝ ∞ lam S)
    (hcs : ∀ x ∈ S, c x ^ 2 + s x ^ 2 = 1)
    (hl : ∀ x ∈ S, 0 ≤ lam x ∧ lam x ≤ 1) :
    ContDiffOn ℝ ∞ (fun x => p1bStep2_rodUnit (c x) (s x) (lam x)) S := by
  have hv1 : ContDiffOn ℝ ∞ (fun x => (p1bStep2_rodVec (c x) (s x) (lam x)).1) S :=
    (hlam.mul (contDiffOn_const.sub hlam)).mul (contDiffOn_const.sub hc)
  have hv2 : ContDiffOn ℝ ∞ (fun x => (p1bStep2_rodVec (c x) (s x) (lam x)).2.1) S :=
    ((contDiffOn_const.sub hlam).add (hlam.mul hc)).neg
  have hv3 : ContDiffOn ℝ ∞ (fun x => (p1bStep2_rodVec (c x) (s x) (lam x)).2.2) S :=
    hlam.neg.mul hs
  have hsq : ContDiffOn ℝ ∞ (fun x => p1bStep2_sqNorm3 (p1bStep2_rodVec (c x) (s x) (lam x))) S :=
    ((hv1.pow 2).add (hv2.pow 2)).add (hv3.pow 2)
  have hne : ∀ x ∈ S, p1bStep2_sqNorm3 (p1bStep2_rodVec (c x) (s x) (lam x)) ≠ 0 :=
    fun x hx => (p1bStep2_rodVec_sqNorm_pos (hcs x hx) (hl x hx).1 (hl x hx).2).ne'
  have hn : ContDiffOn ℝ ∞ (fun x => Real.sqrt (p1bStep2_sqNorm3 (p1bStep2_rodVec (c x) (s x) (lam x)))) S :=
    hsq.sqrt hne
  have hnne : ∀ x ∈ S, Real.sqrt (p1bStep2_sqNorm3 (p1bStep2_rodVec (c x) (s x) (lam x))) ≠ 0 :=
    fun x hx => (Real.sqrt_pos.mpr (p1bStep2_rodVec_sqNorm_pos (hcs x hx) (hl x hx).1 (hl x hx).2)).ne'
  exact (hv1.div hn hnne).prodMk ((hv2.div hn hnne).prodMk (hv3.div hn hnne))

lemma p1bStep2_rodF1_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {u : E → R3} (hu : ContDiffOn ℝ ∞ u S) (ha : ∀ x ∈ S, -1 < (u x).1) :
    ContDiffOn ℝ ∞ (fun x => p1bStep2_rodF1 (u x)) S := by
  have h1 := contDiff_fst.comp_contDiffOn hu
  have h2 := (contDiff_fst.comp contDiff_snd).comp_contDiffOn hu
  have h3 := (contDiff_snd.comp contDiff_snd).comp_contDiffOn hu
  have hd : ∀ x ∈ S, 1 + (u x).1 ≠ 0 := fun x hx => by linarith [ha x hx]
  exact h2.neg.prodMk
    ((contDiffOn_const.sub ((h2.pow 2).div (contDiffOn_const.add h1) hd)).prodMk
      ((h2.mul h3).neg.div (contDiffOn_const.add h1) hd))

lemma p1bStep2_rodF2_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {u : E → R3} (hu : ContDiffOn ℝ ∞ u S) (ha : ∀ x ∈ S, -1 < (u x).1) :
    ContDiffOn ℝ ∞ (fun x => p1bStep2_rodF2 (u x)) S := by
  have h1 := contDiff_fst.comp_contDiffOn hu
  have h2 := (contDiff_fst.comp contDiff_snd).comp_contDiffOn hu
  have h3 := (contDiff_snd.comp contDiff_snd).comp_contDiffOn hu
  have hd : ∀ x ∈ S, 1 + (u x).1 ≠ 0 := fun x hx => by linarith [ha x hx]
  exact h3.neg.prodMk
    (((h2.mul h3).neg.div (contDiffOn_const.add h1) hd).prodMk
      (contDiffOn_const.sub ((h3.pow 2).div (contDiffOn_const.add h1) hd)))

end RodriguesAlgebra

/-! ## Section 3 — Transverse Hit Finiteness & Normal Jacobian Determinant -/

section RodriguesHits

lemma p1bStep2_cos_eq_neg_one_exists_int {x : ℝ} (h : Real.cos (2 * π * x) = -1) :
    ∃ k : ℤ, x = (k : ℝ) + 1 / 2 := by
  obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp h
  refine ⟨k, ?_⟩
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpi
  linarith

lemma p1bStep2_rod_hit_props {w : ℤ} {s_a s_b s τ : ℝ} (hab : s_a < s_b)
    (hx : (p1bStep2_rodUnit (Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta τ))
        (Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta τ))
        (p1bStep2_rodLambda s_a s_b s)).2.1 = 0)
    (hy : (p1bStep2_rodUnit (Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta τ))
        (Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta τ))
        (p1bStep2_rodLambda s_a s_b s)).2.2 = 0) :
    s = (s_a + s_b) / 2 ∧
    τ ∈ Ioo (3 / 16 : ℝ) (5 / 16) ∧
    w ≠ 0 ∧
    Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta τ) = -1 ∧
    Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta τ) = 0 ∧
    ∃ k : ℤ, (w : ℝ) * p1bStep2_rodBeta τ = (k : ℝ) + 1 / 2 := by
  have hbl := p1bStep2_rodLambda_bounds s_a s_b s
  obtain ⟨hlam, hcos, hsin⟩ :=
    (p1bStep2_rodUnit_hit_iff (Real.cos_sq_add_sin_sq _) hbl.1 hbl.2).mp ⟨hx, hy⟩
  have hs : s = (s_a + s_b) / 2 := (p1bStep2_rodLambda_eq_half_iff hab).mp hlam
  have hcos' : Real.cos (2 * π * ((w : ℝ) * p1bStep2_rodBeta τ)) = -1 := by
    convert hcos using 2; ring
  obtain ⟨k, hk⟩ := p1bStep2_cos_eq_neg_one_exists_int hcos'
  have hnotInt : ∀ m : ℤ, (m : ℝ) ≠ (k : ℝ) + 1 / 2 := fun m hm => by
    have h2 : ((2 * m : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h2z : 2 * m = 2 * k + 1 := Int.cast_injective h2
    omega
  have hw : w ≠ 0 := fun h0 => hnotInt 0 (by simpa [h0] using hk)
  have hτ1 : 3 / 16 < τ := by
    by_contra hle; push Not at hle
    rw [p1bStep2_rodBeta_zero_of_le hle, mul_zero] at hk
    exact hnotInt 0 (by simpa using hk)
  have hτ2 : τ < 5 / 16 := by
    by_contra hle; push Not at hle
    rw [p1bStep2_rodBeta_one_of_ge hle, mul_one] at hk
    exact hnotInt w hk
  exact ⟨hs, ⟨hτ1, hτ2⟩, hw, hcos, hsin, k, hk⟩

lemma p1bStep2_rod_hits_finite (w : ℤ) {s_a s_b : ℝ} (hab : s_a < s_b) :
    {p : ℝ × ℝ |
      (p1bStep2_rodUnit (Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta p.2))
        (Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta p.2))
        (p1bStep2_rodLambda s_a s_b p.1)).2.1 = 0 ∧
      (p1bStep2_rodUnit (Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta p.2))
        (Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta p.2))
        (p1bStep2_rodLambda s_a s_b p.1)).2.2 = 0}.Finite := by
  let S := {p : ℝ × ℝ |
      (p1bStep2_rodUnit (Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta p.2))
        (Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta p.2))
        (p1bStep2_rodLambda s_a s_b p.1)).2.1 = 0 ∧
      (p1bStep2_rodUnit (Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta p.2))
        (Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta p.2))
        (p1bStep2_rodLambda s_a s_b p.1)).2.2 = 0}
  let f : ℝ × ℝ → ℤ := fun p => ⌊(w : ℝ) * p1bStep2_rodBeta p.2⌋
  have hf_inj : InjOn f S := by
    intro p hp q hq hEq
    obtain ⟨hps, hpτ, hw, _, _, kp, hkp⟩ := p1bStep2_rod_hit_props hab hp.1 hp.2
    obtain ⟨hqs, hqτ, _, _, _, kq, hkq⟩ := p1bStep2_rod_hit_props hab hq.1 hq.2
    have hfp : f p = kp := by
      dsimp only [f]; rw [hkp, Int.floor_eq_iff]; constructor <;> linarith
    have hfq : f q = kq := by
      dsimp only [f]; rw [hkq, Int.floor_eq_iff]; constructor <;> linarith
    have hkeq : kp = kq := hfp.symm.trans (hEq.trans hfq)
    have hbeq : p1bStep2_rodBeta p.2 = p1bStep2_rodBeta q.2 := by
      have hwR : (w : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hw
      exact mul_left_cancel₀ hwR (hkp.trans (by rw [hkeq, ← hkq]))
    have hτeq : p.2 = q.2 :=
      p1bStep2_rodBeta_strictMonoOn.injOn ⟨hpτ.1.le, hpτ.2.le⟩ ⟨hqτ.1.le, hqτ.2.le⟩ hbeq
    exact Prod.ext (hps.trans hqs.symm) hτeq
  have hf_maps : MapsTo f S (Set.Icc (-|w| - 1 : ℤ) (|w| + 1)) := by
    intro p hp
    have hb := p1bStep2_rodBeta_bounds p.2
    have hw_bd : |((w : ℝ) * p1bStep2_rodBeta p.2)| ≤ (|w| : ℝ) := by
      rw [abs_mul, abs_of_nonneg hb.1]
      nlinarith [hb.2, abs_nonneg (w : ℝ)]
    obtain ⟨hl, hu⟩ := abs_le.mp hw_bd
    have hfl := Int.floor_le ((w : ℝ) * p1bStep2_rodBeta p.2)
    have hfu := Int.lt_floor_add_one ((w : ℝ) * p1bStep2_rodBeta p.2)
    have h1 : ((-|w| - 1 : ℤ) : ℝ) ≤ (f p : ℝ) := by push_cast; linarith
    have h2 : (f p : ℝ) ≤ ((|w| + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact ⟨Int.cast_le.mp h1, Int.cast_le.mp h2⟩
  exact Set.Finite.of_finite_image ((Set.finite_Icc (-|w| - 1 : ℤ) (|w| + 1)).subset
    (image_subset_iff.mpr hf_maps)) hf_inj

/-- At every hit `(s_*, τ₀)` (`s_* = (s_a + s_b)/2 > 0`), the `2×2` normal map
`(s, τ) ↦ (s * u_x, s * u_y)` has a **diagonal, bijective** Fréchet derivative! -/
lemma p1bStep2_rod_hit_normal_hasFDerivAt {w : ℤ} {s_a s_b s τ : ℝ}
    (hsa_pos : 0 < s_a) (hab : s_a < s_b)
    (hx : (p1bStep2_rodUnit (Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta τ))
        (Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta τ))
        (p1bStep2_rodLambda s_a s_b s)).2.1 = 0)
    (hy : (p1bStep2_rodUnit (Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta τ))
        (Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta τ))
        (p1bStep2_rodLambda s_a s_b s)).2.2 = 0) :
    let G : ℝ × ℝ → ℝ × ℝ := fun p =>
      let u := p1bStep2_rodUnit (Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta p.2))
        (Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta p.2))
        (p1bStep2_rodLambda s_a s_b p.1)
      (p.1 * u.2.1, p.1 * u.2.2)
    ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧
      HasFDerivAt G
        ((a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, τ) := by
  intro G
  obtain ⟨hs, hτ, hw, hcos, hsin, _⟩ := p1bStep2_rod_hit_props hab hx hy
  subst hs
  set s_m := (s_a + s_b) / 2
  have hsm_pos : 0 < s_m := by dsimp [s_m]; linarith
  have hlam_val : p1bStep2_rodLambda s_a s_b s_m = 1 / 2 := (p1bStep2_rodLambda_eq_half_iff hab).mpr rfl
  obtain ⟨dl, hdl_neg, hdl⟩ := p1bStep2_rodLambda_hasDerivAt_mid_neg hab
  obtain ⟨db, hdb_pos, hdb⟩ := p1bStep2_rodBeta_hasDerivAt_pos hτ.1 hτ.2
  let α : ℝ → ℝ := fun t => 2 * π * (w : ℝ) * p1bStep2_rodBeta t
  have hαd : HasDerivAt α (2 * π * (w : ℝ) * db) τ := hdb.const_mul _
  have hα_ne : 2 * π * (w : ℝ) * db ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hw)) hdb_pos.ne'
  let cF : ℝ × ℝ → ℝ := fun p => Real.cos (α p.2)
  let sF : ℝ × ℝ → ℝ := fun p => Real.sin (α p.2)
  let lF : ℝ × ℝ → ℝ := fun p => p1bStep2_rodLambda s_a s_b p.1
  let vx : ℝ × ℝ → ℝ := fun p => (p1bStep2_rodVec (cF p) (sF p) (lF p)).2.1
  let vy : ℝ × ℝ → ℝ := fun p => (p1bStep2_rodVec (cF p) (sF p) (lF p)).2.2
  let nF : ℝ × ℝ → ℝ := fun p => Real.sqrt (p1bStep2_sqNorm3 (p1bStep2_rodVec (cF p) (sF p) (lF p)))
  let qF : ℝ × ℝ → ℝ := fun p => p.1 / nF p
  have hcF_d : HasFDerivAt cF (0 : ℝ × ℝ →L[ℝ] ℝ) (s_m, τ) := by
    have h1 := ((Real.hasDerivAt_cos (α τ)).comp τ hαd).comp_hasFDerivAt (s_m, τ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    refine h1.congr_fderiv ?_
    ext <;> simp [hsin, α]
  have hsF_d : HasFDerivAt sF ((-(2 * π * (w : ℝ) * db)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s_m, τ) := by
    have h1 := ((Real.hasDerivAt_sin (α τ)).comp τ hαd).comp_hasFDerivAt (s_m, τ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    refine h1.congr_fderiv ?_
    ext <;> simp [hcos, α]
  have hlF_d : HasFDerivAt lF (dl • ContinuousLinearMap.fst ℝ ℝ ℝ) (s_m, τ) := by
    have h1 := hdl.comp_hasFDerivAt (s_m, τ) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    refine h1.congr_fderiv ?_; ext <;> simp
  have hvx_d : HasFDerivAt vx ((2 * dl) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s_m, τ) := by
    have h1 := (((hasFDerivAt_const (1 : ℝ) (s_m, τ)).sub hlF_d).add (hlF_d.mul hcF_d)).neg
    refine h1.congr_fderiv ?_
    ext <;> simp [cF, lF, α, hcos, hlam_val]; ring
  have hvy_d : HasFDerivAt vy (((1 / 2 : ℝ) * (2 * π * (w : ℝ) * db)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s_m, τ) := by
    have h1 := (hlF_d.neg).mul hsF_d
    refine h1.congr_fderiv ?_
    ext <;> simp [sF, lF, α, hsin, hlam_val]
  have hsq_pos : ∀ p : ℝ × ℝ, 0 < p1bStep2_sqNorm3 (p1bStep2_rodVec (cF p) (sF p) (lF p)) := fun p =>
    p1bStep2_rodVec_sqNorm_pos (Real.cos_sq_add_sin_sq _)
      (p1bStep2_rodLambda_bounds s_a s_b p.1).1 (p1bStep2_rodLambda_bounds s_a s_b p.1).2
  have hn_cd : ContDiff ℝ ∞ nF := by
    have hcd_c : ContDiff ℝ ∞ cF := Real.contDiff_cos.comp (contDiff_const.mul (p1bStep2_rodBeta_contDiff.comp contDiff_snd))
    have hcd_s : ContDiff ℝ ∞ sF := Real.contDiff_sin.comp (contDiff_const.mul (p1bStep2_rodBeta_contDiff.comp contDiff_snd))
    have hcd_l : ContDiff ℝ ∞ lF := (p1bStep2_rodLambda_contDiff s_a s_b).comp contDiff_fst
    have hv1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => lF p * (1 - lF p) * (1 - cF p)) :=
      (hcd_l.mul (contDiff_const.sub hcd_l)).mul (contDiff_const.sub hcd_c)
    have hv2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => -((1 - lF p) + lF p * cF p)) :=
      ((contDiff_const.sub hcd_l).add (hcd_l.mul hcd_c)).neg
    have hv3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => -lF p * sF p) :=
      hcd_l.neg.mul hcd_s
    exact (((hv1.pow 2).add (hv2.pow 2)).add (hv3.pow 2)).sqrt fun p => (hsq_pos p).ne'
  have hq_cd : ContDiff ℝ ∞ qF :=
    contDiff_fst.div hn_cd fun p => (Real.sqrt_pos.mpr (hsq_pos p)).ne'
  have hq_d : DifferentiableAt ℝ qF (s_m, τ) :=
    hq_cd.differentiable (by simp) (s_m, τ)
  have hn_val : nF (s_m, τ) = 1 / 2 := by
    have hv : p1bStep2_rodVec (cF (s_m, τ)) (sF (s_m, τ)) (lF (s_m, τ)) = (1 / 2, 0, 0) := by
      simp [p1bStep2_rodVec, cF, sF, lF, α, hcos, hsin, hlam_val]; norm_num
    simp only [nF, hv, p1bStep2_sqNorm3]
    have h1 : (1 / 2 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = (1 / 2) ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hq_val : qF (s_m, τ) = 2 * s_m := by simp [qF, hn_val]; ring
  have hvx_val : vx (s_m, τ) = 0 := by simp [vx, p1bStep2_rodVec, cF, lF, α, hcos, hlam_val]; norm_num
  have hvy_val : vy (s_m, τ) = 0 := by simp [vy, p1bStep2_rodVec, sF, lF, α, hsin, hlam_val]
  have hG1 : HasFDerivAt (fun p => qF p * vx p) ((4 * s_m * dl) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s_m, τ) := by
    refine (hq_d.hasFDerivAt.mul hvx_d).congr_fderiv ?_
    ext <;> simp [hq_val, hvx_val]; ring
  have hG2 : HasFDerivAt (fun p => qF p * vy p) ((s_m * (2 * π * (w : ℝ) * db)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s_m, τ) := by
    refine (hq_d.hasFDerivAt.mul hvy_d).congr_fderiv ?_
    ext <;> simp [hq_val, hvy_val]; ring
  have hG_eq : G = fun p => (qF p * vx p, qF p * vy p) := by
    funext p; apply Prod.ext <;> simp [G, p1bStep2_rodUnit, qF, nF, vx, vy, cF, sF, lF, α, mul_div_assoc', div_mul_eq_mul_div]
  rw [hG_eq]
  exact ⟨4 * s_m * dl, s_m * (2 * π * (w : ℝ) * db),
    mul_ne_zero (mul_ne_zero (by norm_num) hsm_pos.ne') hdl_neg.ne,
    mul_ne_zero hsm_pos.ne' hα_ne, hG1.prodMk hG2⟩

end RodriguesHits

/-! ## Section 4 — Smooth Localized Circle Power, Null Phase & Perturbative Angle Lift -/

section PhaseAndAngleLift

/-- Smooth null-winding real phase `φ(u) = 2π w (τ - β(τ))` on `Euc2 \ {0}` (zero branch cut across `ℝ₊`!). -/
def p1bStep2_rodNullPhase (w : ℤ) (u : Euc2) : ℝ :=
  let θ := argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm u))
  2 * π * (w : ℝ) * (θ - p1bStep2_rodBeta θ)

lemma p1bStep2_circleParam_val (t : ℝ) :
    (circleParam t).val = Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) := by
  change (Real.fourierChar t : ℂ) = _
  rw [Real.fourierChar_apply]

lemma p1bStep2_radialDirection_smoothAt_euc {u : Euc2} (hu : u ≠ 0) :
    SmoothAt (fun x : Euc2 => radialDirection (complexToEuc2CLE_A8.symm x)) u := by
  have hz : complexToEuc2CLE_A8.symm u ≠ 0 := by
    intro h0; exact hu (by simpa using congrArg complexToEuc2CLE_A8 h0)
  exact (SmoothAt.of_contDiff complexToEuc2CLE_A8.symm.contDiff).thenComp
    (SmoothAt.radialDirection_smoothAt hz)

lemma p1bStep2_rodNullPhase_contDiffOn (w : ℤ) :
    ContDiffOn ℝ ∞ (p1bStep2_rodNullPhase w) {u : Euc2 | u ≠ 0} := by
  refine fun u hu => (ContDiffAt.contDiffWithinAt ?_)
  have hrad := p1bStep2_radialDirection_smoothAt_euc hu
  set s₀ : unitCircle := radialDirection (complexToEuc2CLE_A8.symm u)
  by_cases hs : s₀ = circleParam 0
  · let V : Set unitCircle := circleParam '' Ioo (-(1 / 16 : ℝ)) (1 / 16 : ℝ)
    have hV_o : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ ⟨t, ht, hEq⟩ =>
      hEq ▸ (localDiffeoAt_circleParam t).image_mem_nhds (isOpen_Ioo.mem_nhds ht)
    have hs₀_V : s₀ ∈ V := hs ▸ ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hne : s₀ ≠ circleParam (-(1 / 2 : ℝ)) := by
      rw [hs]; intro h
      have h0 := (circleParam_eq_of_close (show |(0 : ℝ) - (-(1 / 2 : ℝ))| < 1 by norm_num)).mp h
      norm_num at h0
    have hloc_sm : SmoothAt
        (fun x : Euc2 => 2 * π * (w : ℝ) * argumentLift (-(1 / 2 : ℝ)) (radialDirection (complexToEuc2CLE_A8.symm x))) u :=
      (hrad.thenComp (smoothAt_argumentLift hne)).thenComp
        (SmoothAt.of_contDiff (contDiff_const.mul contDiff_id))
    have hev : p1bStep2_rodNullPhase w =ᶠ[𝓝 u]
        fun x : Euc2 => 2 * π * (w : ℝ) * argumentLift (-(1 / 2 : ℝ)) (radialDirection (complexToEuc2CLE_A8.symm x)) := by
      refine Filter.eventually_of_mem (hrad.continuousAt.preimage_mem_nhds (hV_o.mem_nhds hs₀_V)) fun x hx => ?_
      rcases hx with ⟨t, ⟨ht1, ht2⟩, htx⟩
      simp only [p1bStep2_rodNullPhase, ← htx,
        argumentLift_circleParam (show t ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) from ⟨by linarith, by linarith⟩)]
      by_cases ht0 : 0 ≤ t
      · rw [argumentLift_circleParam ⟨ht0, by linarith⟩,
          p1bStep2_rodBeta_zero_of_le (by linarith), sub_zero]
      · push Not at ht0
        have heq1 : circleParam t = circleParam (1 + t) := by
          rw [circleParam_add, circleParam_one, one_mul]
        rw [heq1, argumentLift_circleParam ⟨by linarith, by linarith⟩,
          p1bStep2_rodBeta_one_of_ge (by linarith)]
        ring
    exact hloc_sm.contDiffAt.congr_of_eventuallyEq hev
  · have harg : SmoothAt (fun x : Euc2 => argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm x))) u :=
      hrad.thenComp (smoothAt_argumentLift hs)
    have hcd_arg : ContDiffAt ℝ ∞ (fun x : Euc2 => argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm x))) u :=
      harg.contDiffAt
    exact contDiffAt_const.mul (hcd_arg.sub (p1bStep2_rodBeta_contDiff.contDiffAt.comp u hcd_arg))

lemma p1bStep2_rodNullPhase_cos_sin (w : ℤ) (u : Euc2) :
    let rad := radialDirection (complexToEuc2CLE_A8.symm u)
    let cw := (OAIBridge.circlePow w rad).val
    let ch := (l4BodyPush_localizedCirclePow w rad).val
    Real.cos (p1bStep2_rodNullPhase w u) = cw.re * ch.re + cw.im * ch.im ∧
    Real.sin (p1bStep2_rodNullPhase w u) = cw.im * ch.re - cw.re * ch.im := by
  intro rad cw ch
  set t := argumentLift 0 rad
  have hrad_eq : rad = circleParam t := (circleParam_argumentLift 0 rad).symm
  have hcw : cw = Complex.exp (((2 * π * (w : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    change rad.val ^ w = _
    rw [hrad_eq, p1bStep2_circleParam_val, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  have hch : ch = Complex.exp (((2 * π * (w : ℝ) * p1bStep2_rodBeta t : ℝ) : ℂ) * Complex.I) := by
    change (l4BodyPush_localizedCirclePow w rad).val = _
    unfold l4BodyPush_localizedCirclePow p1bStep2_rodBeta
    rw [p1bStep2_circleParam_val]
    congr 1; push_cast; ring
  have hcw_re : cw.re = Real.cos (2 * π * (w : ℝ) * t) := by rw [hcw, Complex.exp_ofReal_mul_I_re]
  have hcw_im : cw.im = Real.sin (2 * π * (w : ℝ) * t) := by rw [hcw, Complex.exp_ofReal_mul_I_im]
  have hch_re : ch.re = Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta t) := by rw [hch, Complex.exp_ofReal_mul_I_re]
  have hch_im : ch.im = Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta t) := by rw [hch, Complex.exp_ofReal_mul_I_im]
  have hsub : p1bStep2_rodNullPhase w u =
      2 * π * (w : ℝ) * t - 2 * π * (w : ℝ) * p1bStep2_rodBeta t := by
    simp only [p1bStep2_rodNullPhase, t, rad]; ring
  rw [hsub, Real.cos_sub, Real.sin_sub, hcw_re, hcw_im, hch_re, hch_im]
  exact ⟨by ring, by ring⟩

lemma p1bStep2_localizedCirclePow_contDiffOn_euc (w : ℤ) :
    ContDiffOn ℝ ∞
      (fun u : Euc2 => (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val)
      {u : Euc2 | u ≠ 0} := by
  have hcw_cd : ContDiffOn ℝ ∞
      (fun u : Euc2 => (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val)
      {u : Euc2 | u ≠ 0} := by
    intro u hu
    have hz : complexToEuc2CLE_A8.symm u ≠ 0 := fun h0 =>
      hu (by simpa using congrArg complexToEuc2CLE_A8 h0)
    have hunit : ContDiffAt ℝ ∞
        (fun x : Euc2 => ‖complexToEuc2CLE_A8.symm x‖⁻¹ • complexToEuc2CLE_A8.symm x) u :=
      (((contDiffAt_id.comp u complexToEuc2CLE_A8.symm.contDiff.contDiffAt).norm ℝ hz).inv
        (norm_ne_zero_iff.mpr hz)).smul complexToEuc2CLE_A8.symm.contDiff.contDiffAt
    have hune : ‖complexToEuc2CLE_A8.symm u‖⁻¹ • complexToEuc2CLE_A8.symm u ≠ 0 :=
      smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hz)) hz
    have hpow : ∀ M : ℤ, ContDiffAt ℝ ∞
        (fun x : Euc2 => (‖complexToEuc2CLE_A8.symm x‖⁻¹ • complexToEuc2CLE_A8.symm x) ^ M) u := by
      intro M; cases M with
      | ofNat n => exact hunit.pow n
      | negSucc n => exact (hunit.pow (n + 1)).inv (pow_ne_zero (n + 1) hune)
    have hev : (fun x : Euc2 => (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm x))).val) =ᶠ[𝓝 u]
        fun x : Euc2 => (‖complexToEuc2CLE_A8.symm x‖⁻¹ • complexToEuc2CLE_A8.symm x) ^ w :=
      Filter.eventually_of_mem ((isOpen_ne (x := (0 : Euc2))).mem_nhds hu) fun x hx => by
        have hxz : complexToEuc2CLE_A8.symm x ≠ 0 := fun h0 =>
          hx (by simpa using congrArg complexToEuc2CLE_A8 h0)
        change (radialDirection (complexToEuc2CLE_A8.symm x)).val ^ w = _
        rw [radialDirection_val hxz]
    exact ((hpow w).congr_of_eventuallyEq hev).contDiffWithinAt
  have hexp_cd : ContDiffOn ℝ ∞
      (fun u : Euc2 => Complex.exp (((-p1bStep2_rodNullPhase w u : ℝ) : ℂ) * Complex.I))
      {u : Euc2 | u ≠ 0} :=
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn (p1bStep2_rodNullPhase_contDiffOn w).neg).mul
      contDiffOn_const).cexp
  refine (hcw_cd.mul hexp_cd).congr fun u _ => ?_
  have ⟨hc, hs⟩ := p1bStep2_rodNullPhase_cos_sin w u
  set cw := (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val
  set ch := (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val
  have hcw_sq : cw.re ^ 2 + cw.im ^ 2 = 1 := by
    have h1 : ‖cw‖ = 1 := unitSphere.unit _
    have h2 := Complex.normSq_eq_norm_sq cw; rw [h1, one_pow, Complex.normSq_apply] at h2; nlinarith
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg, hc, hs]
  · linear_combination -ch.re * hcw_sq
  · linear_combination -ch.im * hcw_sq

/-- Perturbative exact `C^∞` angle lift: if `⟨A(u) e₀, (cos φ(u), sin φ(u))⟩ > 0` on `S`, then
`θ(u) := φ(u) + arctan (q(u) / p(u))` is `C^∞` and satisfies exact `cos θ, sin θ` for `A(u) e₀ / ‖A(u) e₀‖`! -/
lemma p1bStep2_angleLift_of_pos_inner {S : Set Euc2}
    {a0 a1 φ : Euc2 → ℝ}
    (ha0 : ContDiffOn ℝ ∞ a0 S) (ha1 : ContDiffOn ℝ ∞ a1 S) (hφ : ContDiffOn ℝ ∞ φ S)
    (hpos : ∀ u ∈ S, 0 < a0 u * Real.cos (φ u) + a1 u * Real.sin (φ u)) :
    let p := fun u => a0 u * Real.cos (φ u) + a1 u * Real.sin (φ u)
    let q := fun u => -(a0 u) * Real.sin (φ u) + a1 u * Real.cos (φ u)
    let θ := fun u => φ u + Real.arctan (q u / p u)
    ContDiffOn ℝ ∞ θ S ∧
    (∀ u ∈ S, Real.cos (θ u) = a0 u / Real.sqrt (a0 u ^ 2 + a1 u ^ 2) ∧
      Real.sin (θ u) = a1 u / Real.sqrt (a0 u ^ 2 + a1 u ^ 2)) := by
  intro p q θ
  have hp_cd : ContDiffOn ℝ ∞ p S :=
    (ha0.mul (Real.contDiff_cos.comp_contDiffOn hφ)).add (ha1.mul (Real.contDiff_sin.comp_contDiffOn hφ))
  have hq_cd : ContDiffOn ℝ ∞ q S :=
    (ha0.neg.mul (Real.contDiff_sin.comp_contDiffOn hφ)).add (ha1.mul (Real.contDiff_cos.comp_contDiffOn hφ))
  have hθ_cd : ContDiffOn ℝ ∞ θ S :=
    hφ.add (Real.contDiff_arctan.comp_contDiffOn (hq_cd.div hp_cd fun u hu => (hpos u hu).ne'))
  refine ⟨hθ_cd, fun u hu => ?_⟩
  have hpu : 0 < p u := hpos u hu
  have hcs : Real.cos (φ u) ^ 2 + Real.sin (φ u) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ u)
  have hlag : p u ^ 2 + q u ^ 2 = a0 u ^ 2 + a1 u ^ 2 := by
    dsimp only [p, q]
    nlinarith [hcs, sq_nonneg (a0 u), sq_nonneg (a1 u)]
  have hden : Real.sqrt (1 + (q u / p u) ^ 2) = Real.sqrt (a0 u ^ 2 + a1 u ^ 2) / p u := by
    have h1 : 1 + (q u / p u) ^ 2 = (a0 u ^ 2 + a1 u ^ 2) / p u ^ 2 := by
      field_simp [hpu.ne']; linarith [hlag]
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hpu.le]
  have hcos_at : Real.cos (Real.arctan (q u / p u)) = p u / Real.sqrt (a0 u ^ 2 + a1 u ^ 2) := by
    rw [Real.cos_arctan, hden]
    have hr : 0 < Real.sqrt (a0 u ^ 2 + a1 u ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hpu, sq_nonneg (q u), hlag])
    field_simp [hpu.ne', hr.ne']
  have hsin_at : Real.sin (Real.arctan (q u / p u)) = q u / Real.sqrt (a0 u ^ 2 + a1 u ^ 2) := by
    rw [Real.sin_arctan, hden]
    have hr : 0 < Real.sqrt (a0 u ^ 2 + a1 u ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hpu, sq_nonneg (q u), hlag])
    field_simp [hpu.ne', hr.ne']
  have hr_ne : Real.sqrt (a0 u ^ 2 + a1 u ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith [hpu, sq_nonneg (q u), hlag])).ne'
  dsimp only [θ]
  rw [Real.cos_add, Real.sin_add, hcos_at, hsin_at]
  constructor
  · field_simp [hr_ne]; dsimp only [p, q]; linear_combination a0 u * hcs
  · field_simp [hr_ne]; dsimp only [p, q]; linear_combination a1 u * hcs

end PhaseAndAngleLift

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_rodFrame_orthonormal
#print axioms Poincare4DModern.Core.p1bStep2_rodNullPhase_contDiffOn
#print axioms Poincare4DModern.Core.p1bStep2_angleLift_of_pos_inner
