import ActualBoundaryPsiStripH
import DifferentialGeometry.Topology.PlanarJordan.Crosscut
import DifferentialGeometry.Topology.PlanarJordan.RegionRecognition
import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorFilledBandBoundary
import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorLocalCutBoundary

/-!
# E2.7c: the arcs cutting the outside kept region into two Jordan cells

Same task (CL-ACTUAL-BOUNDARY-PSI), `E2-SOURCE-CHART-DESIGN.md` step 4. The library outside kept region is
`closedBall 0 3 \ interior filledBand`, and `filledBand = closure (inside contour)`. The contour consists of:
* the two ribbon edges (`edge false`, the outer edge, and `edge true`, the inner one);
* the two long port arcs.

This file builds the explicit cut arcs in the library plane `E2`:
* the semicircles `SU`, `SD` of radius `3`;
* the real segments `KR = [5/4, 3]` and `KL = [-3, -5/4]`;
* the port sub-arcs:
  * `AUR` (port `+1`, angles `2π → 5π/2 - r/2`);
  * `ADR` (port `+1`, angles `2π → π/2 + r/2`);
  * `AUL` (port `-1`, angles `π/2 + r/2 → π`);
  * `ADL` (port `-1`, angles `5π/2 - r/2 → π`).

It proves that each piece is an arc and computes **every pairwise meet** that the crosscut construction needs. The
endpoints are the four ribbon attachment points of the library (`edge_eq_longArc_iff`).

Not claimed: the cells themselves (next file), any map, E2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.OutsideCells

open Set Metric Topology
open Poincare4D.CoreFramedTubeBridge GeneratorOutsideCutQuad

abbrev E2 := Schoenflies.Plane

/-! ### Exponential injectivity -/

theorem exp_I_eq_iff (α β : ℝ) :
    Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I) ↔ ∃ n : ℤ, α = β + n * (2 * Real.pi) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]; push_cast; ring

/-- Two angles at distance `< 2π` with the same exponential are equal. -/
theorem eq_of_exp_I_eq {α β : ℝ} (h : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I))
    (hab : |α - β| < 2 * Real.pi) : α = β := by
  obtain ⟨n, hn⟩ := (exp_I_eq_iff α β).mp h
  have hp := Real.pi_pos
  have hn' : |(n : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
    rw [show α - β = n * (2 * Real.pi) by linarith, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi)] at hab
    exact hab
  have h1 : |(n : ℝ)| < 1 := by nlinarith
  have h0 : n = 0 := by
    have h1' := abs_lt.mp (show |n| < 1 by exact_mod_cast h1)
    omega
  rw [hn, h0]; simp

/-! ### The explicit pieces -/

/-- A circle arc, from angle `θ₁` to angle `θ₂`. -/
def circSeg (c : ℂ) (R θ₁ θ₂ : ℝ) : C(unitInterval, ℂ) :=
  ⟨fun t => c + (R : ℂ) * Complex.exp (((θ₁ + (t : ℝ) * (θ₂ - θ₁) : ℝ) : ℂ) * Complex.I), by fun_prop⟩

/-- A real segment from `a` to `b`. -/
def lineSeg (a b : ℝ) : C(unitInterval, ℂ) := ⟨fun t => ((a + (t : ℝ) * (b - a) : ℝ) : ℂ), by fun_prop⟩

/-- Into the library plane. -/
def toE (g : C(unitInterval, ℂ)) : C(unitInterval, E2) :=
  ⟨fun t => GeneratorOutsideCutQuad.repr (g t), GeneratorOutsideCutQuad.repr.continuous.comp g.continuous⟩

theorem circSeg_injective {c : ℂ} {R θ₁ θ₂ : ℝ} (hR : R ≠ 0) (hθ : θ₁ ≠ θ₂) (h2 : |θ₂ - θ₁| < 2 * Real.pi) :
    Function.Injective (circSeg c R θ₁ θ₂) := by
  intro t s hts
  have h := add_left_cancel hts
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have he := mul_left_cancel₀ hR' h
  have ht0 := t.2.1; have ht1 := t.2.2; have hs0 := s.2.1; have hs1 := s.2.2
  have hab : |(θ₁ + (t : ℝ) * (θ₂ - θ₁)) - (θ₁ + (s : ℝ) * (θ₂ - θ₁))| < 2 * Real.pi := by
    rw [show (θ₁ + (t : ℝ) * (θ₂ - θ₁)) - (θ₁ + (s : ℝ) * (θ₂ - θ₁)) = ((t : ℝ) - s) * (θ₂ - θ₁) by ring, abs_mul]
    have : |(t : ℝ) - s| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc |(t : ℝ) - s| * |θ₂ - θ₁| ≤ 1 * |θ₂ - θ₁| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ < 2 * Real.pi := by linarith
  have heq := eq_of_exp_I_eq he hab
  have hne : θ₂ - θ₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
  apply Subtype.ext
  have : ((t : ℝ) - s) * (θ₂ - θ₁) = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · linarith
  · exact absurd h' hne

theorem lineSeg_injective {a b : ℝ} (hab : a ≠ b) : Function.Injective (lineSeg a b) := by
  intro t s hts
  have h := Complex.ofReal_injective hts
  have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  apply Subtype.ext
  have : ((t : ℝ) - s) * (b - a) = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · linarith
  · exact absurd h' hne

theorem isArc_toE {g : C(unitInterval, ℂ)} (hg : Function.Injective g) :
    Schoenflies.IsArcBetween (range (toE g)) (GeneratorOutsideCutQuad.repr (g 0)) (GeneratorOutsideCutQuad.repr (g 1)) :=
  GeneratorLocalCutBoundary.isArcBetween_range (toE g) (GeneratorOutsideCutQuad.repr.injective.comp hg)

theorem mem_range_toE {g : C(unitInterval, ℂ)} {z : E2} :
    z ∈ range (toE g) ↔ ∃ t, GeneratorOutsideCutQuad.repr (g t) = z := Iff.rfl

theorem circSeg_zero (c : ℂ) (R θ₁ θ₂ : ℝ) :
    circSeg c R θ₁ θ₂ 0 = c + (R : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) := by
  simp [circSeg]

theorem circSeg_one (c : ℂ) (R θ₁ θ₂ : ℝ) :
    circSeg c R θ₁ θ₂ 1 = c + (R : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) := by
  simp [circSeg]

theorem lineSeg_zero (a b : ℝ) : lineSeg a b 0 = (a : ℂ) := by simp [lineSeg]

theorem lineSeg_one (a b : ℝ) : lineSeg a b 1 = (b : ℂ) := by simp [lineSeg]

/-- A point of a circle arc: the angle is between the end angles. -/
theorem circSeg_angle {c : ℂ} {R θ₁ θ₂ : ℝ} (t : unitInterval) :
    ∃ θ, min θ₁ θ₂ ≤ θ ∧ θ ≤ max θ₁ θ₂ ∧ circSeg c R θ₁ θ₂ t = c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  have ht0 := t.2.1; have ht1 := t.2.2
  refine ⟨θ₁ + (t : ℝ) * (θ₂ - θ₁), ?_, ?_, rfl⟩
  · rcases le_total θ₁ θ₂ with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  · rcases le_total θ₁ θ₂ with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith

theorem norm_sub_circSeg (c : ℂ) {R : ℝ} (hR : 0 ≤ R) (θ₁ θ₂ : ℝ) (t : unitInterval) :
    ‖circSeg c R θ₁ θ₂ t - c‖ = R := by
  show ‖c + (R : ℂ) * Complex.exp _ - c‖ = R
  rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hR]

theorem lineSeg_im (a b : ℝ) (t : unitInterval) : (lineSeg a b t).im = 0 := by simp [lineSeg]

theorem lineSeg_re_mem (a b : ℝ) (t : unitInterval) :
    min a b ≤ (lineSeg a b t).re ∧ (lineSeg a b t).re ≤ max a b := by
  simp only [lineSeg, ContinuousMap.coe_mk, Complex.ofReal_re]
  have ht0 := t.2.1; have ht1 := t.2.2
  rcases le_total a b with h | h
  · simp only [min_eq_left h, max_eq_right h]; constructor <;> nlinarith
  · simp only [min_eq_right h, max_eq_left h]; constructor <;> nlinarith

/-! ### Points of circles -/

theorem same_circle_angle {c : ℂ} {R θ φ : ℝ} (hR : R ≠ 0)
    (h : c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = c + (R : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) :
    ∃ n : ℤ, θ = φ + n * (2 * Real.pi) :=
  (exp_I_eq_iff θ φ).mp (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR) (add_left_cancel h))

/-! ### The specific pieces -/

variable (r : ℝ)

/-- The upper semicircle of radius `3`, from `3` to `-3`. -/
def semiU : C(unitInterval, ℂ) := circSeg 0 3 0 Real.pi
/-- The lower semicircle of radius `3`, from `3` to `-3`. -/
def semiD : C(unitInterval, ℂ) := circSeg 0 3 0 (-Real.pi)
/-- `κ_R`, from `3` to `5/4`. -/
def kapR : C(unitInterval, ℂ) := lineSeg 3 (5 / 4)
/-- `κ_L`, from `-5/4` to `-3`. -/
def kapL : C(unitInterval, ℂ) := lineSeg (-5 / 4) (-3)
/-- Port `+1`, upper: angles `2π → 5π/2 - r/2`, from `5/4` to the outer attachment. -/
def aUR : C(unitInterval, ℂ) := circSeg 1 (1 / 4) (2 * Real.pi) (5 * Real.pi / 2 - r / 2)
/-- Port `-1`, upper: angles `π/2 + r/2 → π`, from the outer attachment to `-5/4`. -/
def aUL : C(unitInterval, ℂ) := circSeg (-1) (1 / 4) (Real.pi / 2 + r / 2) Real.pi
/-- Port `+1`, lower: angles `2π → π/2 + r/2`, from `5/4` to the inner attachment. -/
def aDR : C(unitInterval, ℂ) := circSeg 1 (1 / 4) (2 * Real.pi) (Real.pi / 2 + r / 2)
/-- Port `-1`, lower: angles `5π/2 - r/2 → π`, from the inner attachment to `-5/4`. -/
def aDL : C(unitInterval, ℂ) := circSeg (-1) (1 / 4) (5 * Real.pi / 2 - r / 2) Real.pi

variable {r}

theorem semiU_injective : Function.Injective semiU :=
  circSeg_injective (by norm_num) (ne_of_lt Real.pi_pos) (by rw [sub_zero, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos])

theorem semiD_injective : Function.Injective semiD :=
  circSeg_injective (by norm_num) (by linarith [Real.pi_pos])
    (by rw [sub_zero, abs_neg, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos])

theorem kapR_injective : Function.Injective kapR := lineSeg_injective (by norm_num)
theorem kapL_injective : Function.Injective kapL := lineSeg_injective (by norm_num)

section ports
variable (hr0 : 0 < r) (hrpi : r < Real.pi)
include hr0 hrpi

theorem aUR_injective : Function.Injective (aUR r) :=
  circSeg_injective (by norm_num) (by linarith) (by rw [abs_lt]; constructor <;> linarith)
theorem aUL_injective : Function.Injective (aUL r) :=
  circSeg_injective (by norm_num) (by linarith) (by rw [abs_lt]; constructor <;> linarith)
theorem aDR_injective : Function.Injective (aDR r) :=
  circSeg_injective (by norm_num) (by linarith) (by rw [abs_lt]; constructor <;> linarith)
theorem aDL_injective : Function.Injective (aDL r) :=
  circSeg_injective (by norm_num) (by linarith) (by rw [abs_lt]; constructor <;> linarith)

end ports

/-! ### Basic values -/

theorem exp_two_pi_mul_I' : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [show (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]

theorem exp_pi_mul_I' : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I

theorem semiU_zero : semiU 0 = 3 := by rw [semiU, circSeg_zero]; simp
theorem semiU_one : semiU 1 = -3 := by rw [semiU, circSeg_one, exp_pi_mul_I']; push_cast; ring
theorem semiD_zero : semiD 0 = 3 := by rw [semiD, circSeg_zero]; simp
theorem semiD_one : semiD 1 = -3 := by
  rw [semiD, circSeg_one, show ((-Real.pi : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]; push_cast; ring
theorem kapR_zero : kapR 0 = 3 := by rw [kapR, lineSeg_zero]; norm_num
theorem kapR_one : kapR 1 = 5 / 4 := by rw [kapR, lineSeg_one]; norm_num
theorem kapL_zero : kapL 0 = -5 / 4 := by rw [kapL, lineSeg_zero]; push_cast; ring
theorem kapL_one : kapL 1 = -3 := by rw [kapL, lineSeg_one]; norm_num
theorem aUR_zero : aUR r 0 = 5 / 4 := by rw [aUR, circSeg_zero, exp_two_pi_mul_I']; norm_num
theorem aDR_zero : aDR r 0 = 5 / 4 := by rw [aDR, circSeg_zero, exp_two_pi_mul_I']; norm_num
theorem aUL_one : aUL r 1 = -5 / 4 := by rw [aUL, circSeg_one, exp_pi_mul_I']; norm_num
theorem aDL_one : aDL r 1 = -5 / 4 := by rw [aDL, circSeg_one, exp_pi_mul_I']; norm_num

/-- The library long arc in angle form. -/
theorem longArc_eq (b : Bool) (u : unitInterval) :
    (longArc (r := r) b u : ℂ) = GlobalSelfPlumbing.center b +
      ((1 / 4 : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 + r / 2 + (2 * Real.pi - r) * (u : ℝ) : ℝ) : ℂ) * Complex.I) := by
  show GlobalSelfPlumbing.center b + GlobalSelfPlumbing.portRadius • (Complex.I *
    (Circle.exp (r / 2 + (2 * Real.pi - r) * (u : ℝ)) : ℂ)) = _
  rw [Circle.coe_exp, Complex.real_smul]
  congr 1
  rw [show ((Real.pi / 2 + r / 2 + (2 * Real.pi - r) * (u : ℝ) : ℝ) : ℂ) * Complex.I =
      (Real.pi / 2 : ℂ) * Complex.I + ((r / 2 + (2 * Real.pi - r) * (u : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_div_two_mul_I]

/-! ### Integer windows -/

theorem int_not_between {n k : ℤ} (h1 : (k : ℝ) < n) (h2 : (n : ℝ) < k + 1) : False := by
  have h3 : k < n := by exact_mod_cast h1
  have h4 : n < k + 1 := by exact_mod_cast h2
  omega

theorem int_eq_of_between {n k : ℤ} (h1 : (k : ℝ) - 1 < n) (h2 : (n : ℝ) < k + 1) : n = k := by
  have h3 : k - 1 < n := by exact_mod_cast h1
  have h4 : n < k + 1 := by exact_mod_cast h2
  omega

/-! ### Norm facts -/

theorem norm_semiU (t : unitInterval) : ‖semiU t‖ = 3 := by
  have h := norm_sub_circSeg (0 : ℂ) (by norm_num : (0 : ℝ) ≤ 3) 0 Real.pi t
  rwa [sub_zero] at h

theorem norm_semiD (t : unitInterval) : ‖semiD t‖ = 3 := by
  have h := norm_sub_circSeg (0 : ℂ) (by norm_num : (0 : ℝ) ≤ 3) 0 (-Real.pi) t
  rwa [sub_zero] at h

theorem dist_aUR (t : unitInterval) : ‖aUR r t - 1‖ = 1 / 4 := norm_sub_circSeg _ (by norm_num) _ _ t
theorem dist_aDR (t : unitInterval) : ‖aDR r t - 1‖ = 1 / 4 := norm_sub_circSeg _ (by norm_num) _ _ t
theorem dist_aUL (t : unitInterval) : ‖aUL r t - (-1)‖ = 1 / 4 := norm_sub_circSeg _ (by norm_num) _ _ t
theorem dist_aDL (t : unitInterval) : ‖aDL r t - (-1)‖ = 1 / 4 := norm_sub_circSeg _ (by norm_num) _ _ t

theorem norm_le_of_port {z c : ℂ} (hc : ‖c‖ = 1) (h : ‖z - c‖ = 1 / 4) : ‖z‖ ≤ 5 / 4 := by
  have := norm_add_le (z - c) c
  rw [sub_add_cancel] at this
  linarith

theorem kapR_real (u : unitInterval) : ∃ x : ℝ, 5 / 4 ≤ x ∧ x ≤ 3 ∧ kapR u = x := by
  refine ⟨(kapR u).re, ?_, ?_, ?_⟩
  · have := (lineSeg_re_mem 3 (5 / 4) u).1; rw [min_eq_right (by norm_num)] at this; exact this
  · have := (lineSeg_re_mem 3 (5 / 4) u).2; rw [max_eq_left (by norm_num)] at this; exact this
  · exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact lineSeg_im _ _ u)

theorem kapL_real (u : unitInterval) : ∃ x : ℝ, -3 ≤ x ∧ x ≤ -5 / 4 ∧ kapL u = x := by
  refine ⟨(kapL u).re, ?_, ?_, ?_⟩
  · have := (lineSeg_re_mem (-5 / 4) (-3) u).1; rw [min_eq_right (by norm_num)] at this; exact this
  · have := (lineSeg_re_mem (-5 / 4) (-3) u).2; rw [max_eq_left (by norm_num)] at this; exact this
  · exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact lineSeg_im _ _ u)

theorem norm_real_sub_one {x : ℝ} (h : ‖(x : ℂ) - 1‖ = 1 / 4) : |x - 1| = 1 / 4 := by
  rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at h; exact h

theorem norm_real_add_one {x : ℝ} (h : ‖(x : ℂ) - (-1)‖ = 1 / 4) : |x + 1| = 1 / 4 := by
  rw [show (x : ℂ) - (-1) = ((x + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at h; exact h

/-! ### The edges -/

section edges
variable (hr0 : 0 < r) (hrpi : r < Real.pi) (hstrip : r ≤ GeneratorOutsideRibbon.radius)
include hr0 hrpi hstrip

omit hrpi in
theorem edge_upper (s : Bool) (t : unitInterval) : 0 < (edge hr0 hstrip s t).im :=
  GeneratorOutsideRibbon.ribbon_upper _

omit hrpi in
theorem norm_edge (s : Bool) (t : unitInterval) : ‖edge hr0 hstrip s t‖ < 3 :=
  GeneratorOutsideRibbon.ribbon_norm_lt_three _

omit hrpi in
theorem edge_port_time (s b : Bool) (t : unitInterval)
    (h : ‖edge hr0 hstrip s t - GlobalSelfPlumbing.center b‖ = 1 / 4) : t = if b then 1 else 0 := by
  have hd : dist (GeneratorOutsideRibbon.ribbon (t, Set.inclusion (closedBall_subset_closedBall hstrip)
      (endNormal hr0 s))) (GlobalSelfPlumbing.center b) = GlobalSelfPlumbing.portRadius := by
    rw [dist_eq_norm]; exact h
  exact GeneratorSeifertPhase.ribbon_meets_port_time _ b hd

theorem edge_false_zero : edge hr0 hstrip false 0 = aUR r 1 := by
  rw [(edge_eq_longArc_iff hr0 hrpi hstrip false false 0 1).mpr ⟨rfl, rfl⟩, longArc_eq, aUR, circSeg_one]
  simp only [GlobalSelfPlumbing.center, Bool.false_eq_true, ↓reduceIte, Set.Icc.coe_one]
  congr 3; push_cast; ring

theorem edge_false_one : edge hr0 hstrip false 1 = aUL r 0 := by
  rw [(edge_eq_longArc_iff hr0 hrpi hstrip false true 1 0).mpr ⟨rfl, rfl⟩, longArc_eq, aUL, circSeg_zero]
  simp only [GlobalSelfPlumbing.center, ↓reduceIte, Set.Icc.coe_zero]
  congr 3; push_cast; ring

theorem edge_true_zero : edge hr0 hstrip true 0 = aDR r 1 := by
  rw [(edge_eq_longArc_iff hr0 hrpi hstrip true false 0 0).mpr ⟨rfl, rfl⟩, longArc_eq, aDR, circSeg_one]
  simp only [GlobalSelfPlumbing.center, Bool.false_eq_true, ↓reduceIte, Set.Icc.coe_zero]
  congr 3; push_cast; ring

theorem edge_true_one : edge hr0 hstrip true 1 = aDL r 0 := by
  rw [(edge_eq_longArc_iff hr0 hrpi hstrip true true 1 1).mpr ⟨rfl, rfl⟩, longArc_eq, aDL, circSeg_zero]
  simp only [GlobalSelfPlumbing.center, ↓reduceIte, Set.Icc.coe_one]
  congr 3; push_cast; ring

omit hrpi in
theorem edges_ne (t u : unitInterval) : edge hr0 hstrip false t ≠ edge hr0 hstrip true u := by
  intro he
  have hp := injective_strip hstrip he
  have hn := congrArg (fun p : SmallStrip r => (p.2 : ℝ)) hp
  change -r = r at hn
  linarith

end edges

/-! ### The pairwise meets, in `ℂ` -/

theorem unit_eq_zero {t : unitInterval} (h : (t : ℝ) = 0) : t = 0 := Subtype.ext h
theorem unit_eq_one {t : unitInterval} (h : (t : ℝ) = 1) : t = 1 := Subtype.ext h

/-- The two semicircles meet only in `±3`. -/
theorem meet_semiU_semiD {t u : unitInterval} (h : semiU t = semiD u) : semiU t = 3 ∨ semiU t = -3 := by
  obtain ⟨n, hn⟩ := same_circle_angle (by norm_num : (3 : ℝ) ≠ 0) h
  have hp := Real.pi_pos
  have ht0 := t.2.1; have ht1 := t.2.2; have hu0 := u.2.1; have hu1 := u.2.2
  have hk : ((t : ℝ) + u - 2 * n) * Real.pi = 0 := by linarith
  have hk' : (t : ℝ) + u = 2 * n := by
    rcases mul_eq_zero.mp hk with h' | h'
    · linarith
    · linarith
  rcases lt_or_ge (n : ℝ) (1 / 2) with hn2 | hn2
  · have hn0 : n = 0 := int_eq_of_between (by push_cast; linarith) (by push_cast; linarith)
    rw [hn0] at hk'; push_cast at hk'
    left; rw [unit_eq_zero (show (t : ℝ) = 0 by linarith), semiU_zero]
  · have hn1 : n = 1 := int_eq_of_between (by push_cast; linarith) (by push_cast; linarith)
    rw [hn1] at hk'; push_cast at hk'
    right; rw [unit_eq_one (show (t : ℝ) = 1 by linarith), semiU_one]

theorem real_eq_of_norm {x : ℝ} {z : ℂ} (hz : z = x) (h : ‖z‖ = 3) (hx : 0 < x) : z = 3 := by
  rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] at h; rw [hz, h]; norm_num

theorem real_eq_of_norm_neg {x : ℝ} {z : ℂ} (hz : z = x) (h : ‖z‖ = 3) (hx : x < 0) : z = -3 := by
  rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx] at h
  rw [hz, show x = -3 by linarith]; norm_num

theorem meet_semi_kapR {z : ℂ} (hz : ‖z‖ = 3) {u : unitInterval} (h : z = kapR u) : z = 3 := by
  obtain ⟨x, hx1, _, hx⟩ := kapR_real u
  exact real_eq_of_norm (h.trans hx) hz (by linarith)

theorem meet_semi_kapL {z : ℂ} (hz : ‖z‖ = 3) {u : unitInterval} (h : z = kapL u) : z = -3 := by
  obtain ⟨x, _, hx2, hx⟩ := kapL_real u
  exact real_eq_of_norm_neg (h.trans hx) hz (by linarith)

theorem not_semi_port {z c : ℂ} (hz : ‖z‖ = 3) (hc : ‖c‖ = 1) (h : ‖z - c‖ = 1 / 4) : False := by
  have := norm_le_of_port hc h; linarith

theorem norm_one_c : ‖(1 : ℂ)‖ = 1 := norm_one
theorem norm_neg_one_c : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]

theorem kapR_ne_kapL (t u : unitInterval) : kapR t ≠ kapL u := by
  intro h
  obtain ⟨x, hx1, _, hx⟩ := kapR_real t
  obtain ⟨y, _, hy2, hy⟩ := kapL_real u
  rw [hx, hy] at h
  have := Complex.ofReal_injective h; linarith

/-- `κ_R` meets port `+1` only in `5/4`. -/
theorem meet_kapR_portR {u : unitInterval} {z : ℂ} (h : z = kapR u) (hd : ‖z - 1‖ = 1 / 4) : z = 5 / 4 := by
  obtain ⟨x, hx1, _, hx⟩ := kapR_real u
  rw [h, hx] at hd ⊢
  have := norm_real_sub_one hd
  rw [abs_of_nonneg (by linarith)] at this
  rw [show x = 5 / 4 by linarith]; push_cast; ring

theorem not_kapR_portL {u : unitInterval} {z : ℂ} (h : z = kapR u) (hd : ‖z - (-1)‖ = 1 / 4) : False := by
  obtain ⟨x, hx1, _, hx⟩ := kapR_real u
  rw [h, hx] at hd
  have := norm_real_add_one hd
  rw [abs_of_nonneg (by linarith)] at this; linarith

theorem meet_kapL_portL {u : unitInterval} {z : ℂ} (h : z = kapL u) (hd : ‖z - (-1)‖ = 1 / 4) : z = -5 / 4 := by
  obtain ⟨x, _, hx2, hx⟩ := kapL_real u
  rw [h, hx] at hd ⊢
  have := norm_real_add_one hd
  rw [abs_of_nonpos (by linarith)] at this
  rw [show x = -5 / 4 by linarith]; push_cast; ring

theorem not_kapL_portR {u : unitInterval} {z : ℂ} (h : z = kapL u) (hd : ‖z - 1‖ = 1 / 4) : False := by
  obtain ⟨x, _, hx2, hx⟩ := kapL_real u
  rw [h, hx] at hd
  have := norm_real_sub_one hd
  rw [abs_of_nonpos (by linarith)] at this; linarith

theorem not_ports {z : ℂ} (h1 : ‖z - 1‖ = 1 / 4) (h2 : ‖z - (-1)‖ = 1 / 4) : False := by
  have := norm_sub_le (z - (-1)) (z - 1)
  rw [show z - (-1) - (z - 1) = (2 : ℂ) by ring, h1, h2] at this
  norm_num at this

theorem not_kap_upper {z : ℂ} (hz : 0 < z.im) {x : ℝ} (h : z = x) : False := by
  rw [h, Complex.ofReal_im] at hz; exact lt_irrefl 0 hz

/-- The two upper/lower arcs of port `+1` meet only in `5/4`. -/
theorem meet_aUR_aDR (hr0 : 0 < r) (hrpi : r < Real.pi) {t u : unitInterval} (h : aUR r t = aDR r u) :
    aUR r t = 5 / 4 := by
  obtain ⟨n, hn⟩ := same_circle_angle (by norm_num : (1 / 4 : ℝ) ≠ 0) h
  have hp := Real.pi_pos
  have ht0 := t.2.1; have ht1 := t.2.2; have hu0 := u.2.1; have hu1 := u.2.2
  -- `θ = 2π + t (π/2 - r/2) ∈ [2π, 5π/2 - r/2]`, `φ = 2π - u (3π/2 - r/2) ∈ [π/2 + r/2, 2π]`
  have hA : (2 * Real.pi + (t : ℝ) * (5 * Real.pi / 2 - r / 2 - 2 * Real.pi)) -
      (2 * Real.pi + (u : ℝ) * (Real.pi / 2 + r / 2 - 2 * Real.pi)) = n * (2 * Real.pi) := by linarith
  have hlo : 0 ≤ (t : ℝ) * (Real.pi / 2 - r / 2) + (u : ℝ) * (3 * Real.pi / 2 - r / 2) := by
    have := mul_nonneg ht0 (show 0 ≤ Real.pi / 2 - r / 2 by linarith)
    have := mul_nonneg hu0 (show 0 ≤ 3 * Real.pi / 2 - r / 2 by linarith)
    linarith
  have hhi : (t : ℝ) * (Real.pi / 2 - r / 2) + (u : ℝ) * (3 * Real.pi / 2 - r / 2) ≤ 2 * Real.pi - r := by
    have := mul_le_of_le_one_left (show 0 ≤ Real.pi / 2 - r / 2 by linarith) ht1
    have := mul_le_of_le_one_left (show 0 ≤ 3 * Real.pi / 2 - r / 2 by linarith) hu1
    linarith
  have hn0 : n = 0 := by
    apply int_eq_of_between
    · push_cast
      by_contra hc; have hc' := not_lt.mp hc
      nlinarith
    · push_cast
      by_contra hc; have hc' := not_lt.mp hc
      nlinarith
  rw [hn0] at hA; push_cast at hA
  have hsum : (t : ℝ) * (Real.pi / 2 - r / 2) + (u : ℝ) * (3 * Real.pi / 2 - r / 2) = 0 := by linarith
  have ht : (t : ℝ) * (Real.pi / 2 - r / 2) = 0 := by
    have := mul_nonneg ht0 (show 0 ≤ Real.pi / 2 - r / 2 by linarith)
    have := mul_nonneg hu0 (show 0 ≤ 3 * Real.pi / 2 - r / 2 by linarith)
    linarith
  have ht' : (t : ℝ) = 0 := by
    rcases mul_eq_zero.mp ht with h' | h'
    · exact h'
    · linarith
  rw [unit_eq_zero ht', aUR_zero]

/-- The two arcs of port `-1` meet only in `-5/4`. -/
theorem meet_aUL_aDL (hr0 : 0 < r) (hrpi : r < Real.pi) {t u : unitInterval} (h : aUL r t = aDL r u) :
    aUL r t = -5 / 4 := by
  obtain ⟨n, hn⟩ := same_circle_angle (by norm_num : (1 / 4 : ℝ) ≠ 0) h
  have hp := Real.pi_pos
  have ht0 := t.2.1; have ht1 := t.2.2; have hu0 := u.2.1; have hu1 := u.2.2
  -- `θ = π/2 + r/2 + t (π/2 - r/2) ∈ [π/2 + r/2, π]`, `φ = 5π/2 - r/2 - u (3π/2 - r/2) ∈ [π, 5π/2 - r/2]`
  have hlo : 0 ≤ (1 - (t : ℝ)) * (Real.pi / 2 - r / 2) + (1 - (u : ℝ)) * (3 * Real.pi / 2 - r / 2) := by
    have := mul_nonneg (show 0 ≤ 1 - (t : ℝ) by linarith) (show 0 ≤ Real.pi / 2 - r / 2 by linarith)
    have := mul_nonneg (show 0 ≤ 1 - (u : ℝ) by linarith) (show 0 ≤ 3 * Real.pi / 2 - r / 2 by linarith)
    linarith
  have hhi : (1 - (t : ℝ)) * (Real.pi / 2 - r / 2) + (1 - (u : ℝ)) * (3 * Real.pi / 2 - r / 2) ≤ 2 * Real.pi - r := by
    have := mul_le_of_le_one_left (show 0 ≤ Real.pi / 2 - r / 2 by linarith) (show 1 - (t : ℝ) ≤ 1 by linarith)
    have := mul_le_of_le_one_left (show 0 ≤ 3 * Real.pi / 2 - r / 2 by linarith) (show 1 - (u : ℝ) ≤ 1 by linarith)
    linarith
  have hA : (Real.pi / 2 + r / 2 + (t : ℝ) * (Real.pi - (Real.pi / 2 + r / 2))) -
      (5 * Real.pi / 2 - r / 2 + (u : ℝ) * (Real.pi - (5 * Real.pi / 2 - r / 2))) = n * (2 * Real.pi) := by linarith
  have hn0 : n = 0 := by
    apply int_eq_of_between
    · push_cast
      by_contra hc; have hc' := not_lt.mp hc
      nlinarith
    · push_cast
      by_contra hc; have hc' := not_lt.mp hc
      nlinarith
  rw [hn0] at hA; push_cast at hA
  have ht : (1 - (t : ℝ)) * (Real.pi / 2 - r / 2) = 0 := by
    have := mul_nonneg (show 0 ≤ 1 - (t : ℝ) by linarith) (show 0 ≤ Real.pi / 2 - r / 2 by linarith)
    have := mul_nonneg (show 0 ≤ 1 - (u : ℝ) by linarith) (show 0 ≤ 3 * Real.pi / 2 - r / 2 by linarith)
    nlinarith
  have ht' : (t : ℝ) = 1 := by
    rcases mul_eq_zero.mp ht with h' | h'
    · linarith
    · linarith
  rw [unit_eq_one ht', aUL_one]

/-! ### Edges against port arcs -/

theorem no_int_pos_window {n : ℤ} {d : ℝ} (hd : d = n * (2 * Real.pi)) (h1 : 0 < d) (h2 : d < 2 * Real.pi) :
    False := by
  have hp := Real.pi_pos
  apply int_not_between (n := n) (k := 0)
  · push_cast; by_contra hc; have hc' := not_lt.mp hc; nlinarith
  · push_cast; by_contra hc; have hc' := not_lt.mp hc; nlinarith

theorem no_int_neg_window {n : ℤ} {d : ℝ} (hd : d = n * (2 * Real.pi)) (h1 : -(2 * Real.pi) < d) (h2 : d < 0) :
    False := by
  have hp := Real.pi_pos
  apply int_not_between (n := n) (k := -1)
  · push_cast; by_contra hc; have hc' := not_lt.mp hc; nlinarith
  · push_cast; by_contra hc; have hc' := not_lt.mp hc; nlinarith

section edgemeets
variable (hr0 : 0 < r) (hrpi : r < Real.pi) (hstrip : r ≤ GeneratorOutsideRibbon.radius)
include hr0 hrpi hstrip

omit hrpi in
theorem edge_time_of_aUR {s : Bool} {t u : unitInterval} (h : edge hr0 hstrip s t = aUR r u) : t = 0 := by
  have := edge_port_time hr0 hstrip s false t (by rw [h]; exact dist_aUR u); simpa using this
omit hrpi in
theorem edge_time_of_aDR {s : Bool} {t u : unitInterval} (h : edge hr0 hstrip s t = aDR r u) : t = 0 := by
  have := edge_port_time hr0 hstrip s false t (by rw [h]; exact dist_aDR u); simpa using this
omit hrpi in
theorem edge_time_of_aUL {s : Bool} {t u : unitInterval} (h : edge hr0 hstrip s t = aUL r u) : t = 1 := by
  have := edge_port_time hr0 hstrip s true t (by rw [h, GlobalSelfPlumbing.center]; exact dist_aUL u)
  simpa using this
omit hrpi in
theorem edge_time_of_aDL {s : Bool} {t u : unitInterval} (h : edge hr0 hstrip s t = aDL r u) : t = 1 := by
  have := edge_port_time hr0 hstrip s true t (by rw [h, GlobalSelfPlumbing.center]; exact dist_aDL u)
  simpa using this

omit hrpi in
/-- The outer edge meets the upper arc of port `+1` only at its start. -/
theorem meet_edgeF_aUR {t u : unitInterval} (h : edge hr0 hstrip false t = aUR r u) :
    edge hr0 hstrip false t = edge hr0 hstrip false 0 := by
  rw [edge_time_of_aUR hr0 hstrip h]

omit hrpi in
theorem meet_edgeF_aUL {t u : unitInterval} (h : edge hr0 hstrip false t = aUL r u) :
    edge hr0 hstrip false t = edge hr0 hstrip false 1 := by
  rw [edge_time_of_aUL hr0 hstrip h]

omit hrpi in
theorem meet_edgeT_aDR {t u : unitInterval} (h : edge hr0 hstrip true t = aDR r u) :
    edge hr0 hstrip true t = edge hr0 hstrip true 0 := by
  rw [edge_time_of_aDR hr0 hstrip h]

omit hrpi in
theorem meet_edgeT_aDL {t u : unitInterval} (h : edge hr0 hstrip true t = aDL r u) :
    edge hr0 hstrip true t = edge hr0 hstrip true 1 := by
  rw [edge_time_of_aDL hr0 hstrip h]

theorem not_edgeF_aDR (t u : unitInterval) : edge hr0 hstrip false t ≠ aDR r u := by
  intro h
  have ht := edge_time_of_aDR hr0 hstrip h
  rw [ht, edge_false_zero hr0 hrpi hstrip, aUR, circSeg_one] at h
  obtain ⟨n, hn⟩ := same_circle_angle (by norm_num : (1 / 4 : ℝ) ≠ 0) h
  have hp := Real.pi_pos
  have hu0 := u.2.1; have hu1 := u.2.2
  have e1 := mul_nonneg hu0 (show 0 ≤ 3 * Real.pi / 2 - r / 2 by linarith)
  have e2 := mul_le_of_le_one_left (show 0 ≤ 3 * Real.pi / 2 - r / 2 by linarith) hu1
  exact no_int_pos_window (n := n) (d := 5 * Real.pi / 2 - r / 2 - (2 * Real.pi + (u : ℝ) * (Real.pi / 2 + r / 2 - 2 * Real.pi)))
    (by linarith) (by nlinarith) (by nlinarith)

theorem not_edgeF_aDL (t u : unitInterval) : edge hr0 hstrip false t ≠ aDL r u := by
  intro h
  have ht := edge_time_of_aDL hr0 hstrip h
  rw [ht, edge_false_one hr0 hrpi hstrip, aUL, circSeg_zero] at h
  obtain ⟨n, hn⟩ := same_circle_angle (by norm_num : (1 / 4 : ℝ) ≠ 0) h
  have hp := Real.pi_pos
  have hu0 := u.2.1; have hu1 := u.2.2
  have e1 := mul_nonneg hu0 (show 0 ≤ 3 * Real.pi / 2 - r / 2 by linarith)
  have e2 := mul_le_of_le_one_left (show 0 ≤ 3 * Real.pi / 2 - r / 2 by linarith) hu1
  exact no_int_neg_window (n := n)
    (d := Real.pi / 2 + r / 2 - (5 * Real.pi / 2 - r / 2 + (u : ℝ) * (Real.pi - (5 * Real.pi / 2 - r / 2))))
    (by linarith) (by nlinarith) (by nlinarith)

theorem not_edgeT_aUR (t u : unitInterval) : edge hr0 hstrip true t ≠ aUR r u := by
  intro h
  have ht := edge_time_of_aUR hr0 hstrip h
  rw [ht, edge_true_zero hr0 hrpi hstrip, aDR, circSeg_one] at h
  obtain ⟨n, hn⟩ := same_circle_angle (by norm_num : (1 / 4 : ℝ) ≠ 0) h
  have hp := Real.pi_pos
  have hu0 := u.2.1; have hu1 := u.2.2
  have e1 := mul_nonneg hu0 (show 0 ≤ Real.pi / 2 - r / 2 by linarith)
  have e2 := mul_le_of_le_one_left (show 0 ≤ Real.pi / 2 - r / 2 by linarith) hu1
  exact no_int_neg_window (n := n)
    (d := Real.pi / 2 + r / 2 - (2 * Real.pi + (u : ℝ) * (5 * Real.pi / 2 - r / 2 - 2 * Real.pi)))
    (by linarith) (by nlinarith) (by nlinarith)

theorem not_edgeT_aUL (t u : unitInterval) : edge hr0 hstrip true t ≠ aUL r u := by
  intro h
  have ht := edge_time_of_aUL hr0 hstrip h
  rw [ht, edge_true_one hr0 hrpi hstrip, aDL, circSeg_zero] at h
  obtain ⟨n, hn⟩ := same_circle_angle (by norm_num : (1 / 4 : ℝ) ≠ 0) h
  have hp := Real.pi_pos
  have hu0 := u.2.1; have hu1 := u.2.2
  have e1 := mul_nonneg hu0 (show 0 ≤ Real.pi / 2 - r / 2 by linarith)
  have e2 := mul_le_of_le_one_left (show 0 ≤ Real.pi / 2 - r / 2 by linarith) hu1
  exact no_int_pos_window (n := n)
    (d := 5 * Real.pi / 2 - r / 2 - (Real.pi / 2 + r / 2 + (u : ℝ) * (Real.pi - (Real.pi / 2 + r / 2))))
    (by linarith) (by nlinarith) (by nlinarith)

end edgemeets

end Poincare4D.ActualBoundaryPsi.OutsideCells
