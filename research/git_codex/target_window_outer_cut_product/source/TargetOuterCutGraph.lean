import TargetMarkedCellCeiling

/-! Literal outer component of the real cut, with no prescribed boundary certificate. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.BingShrinking.Whitehead

def realOuterCut (s : Bool) : Set (cell s false false) :=
  {z | z.val.2.re = 0 ∧ 1 + grooveRadius ≤ archBRadius z.val}

def outerCutClearance (θ : ℝ) : ℝ :=
  Real.sqrt (max ((1 + grooveRadius)^2 - (max (128*((2*Real.pi+θB)-θ)) 0)^2) 0)

theorem continuous_outerCutClearance : Continuous outerCutClearance := by
  unfold outerCutClearance
  fun_prop

theorem outerCutClearance_nonneg (θ : ℝ) : 0 ≤ outerCutClearance θ := Real.sqrt_nonneg _

theorem outerCutClearance_sq (θ : ℝ) :
    outerCutClearance θ ^ 2 =
      max ((1 + grooveRadius)^2 - (max (128*((2*Real.pi+θB)-θ)) 0)^2) 0 :=
  Real.sq_sqrt (le_max_right _ _)

theorem outerCutClearance_le (θ : ℝ) : outerCutClearance θ ≤ 1 + grooveRadius := by
  have h := Real.sqrt_le_sqrt (show
    max ((1 + grooveRadius)^2 - (max (128*((2*Real.pi+θB)-θ)) 0)^2) 0 ≤
      (1 + grooveRadius)^2 from max_le
        (by nlinarith [sq_nonneg (max (128*((2*Real.pi+θB)-θ)) 0)]) (sq_nonneg _))
  simpa only [outerCutClearance, Real.sqrt_sq (by norm_num [grooveRadius] : 0 ≤ 1 + grooveRadius)] using h

theorem outerCutClearance_lt_eight (θ : ℝ) : outerCutClearance θ < 8 := by
  have h := outerCutClearance_le θ
  norm_num [grooveRadius] at h
  linarith

theorem outer_radius_iff_clearance (θ y : ℝ) (hy : 0 ≤ y) :
    1 + grooveRadius ≤ archBRadius (θ, (y : ℂ)*I) ↔ outerCutClearance θ ≤ y := by
  have hR : 0 ≤ archBRadius (θ, (y : ℂ)*I) := Real.sqrt_nonneg _
  have hs : archBRadius (θ, (y : ℂ)*I)^2 =
      y^2 + (max (128*((2*Real.pi+θB)-θ)) 0)^2 := by
    simp only [archBRadius, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
    exact Real.sq_sqrt (by positivity)
  have hg := outerCutClearance_sq θ
  have hg0 := outerCutClearance_nonneg θ
  have hmax := le_max_left ((1+grooveRadius)^2-(max (128*((2*Real.pi+θB)-θ)) 0)^2) 0
  have hr : 0 < 1 + grooveRadius := by norm_num [grooveRadius]
  constructor
  · intro h
    have hsq : (1+grooveRadius)^2 ≤ y^2+(max (128*((2*Real.pi+θB)-θ)) 0)^2 := by nlinarith
    have hm : max ((1+grooveRadius)^2-(max (128*((2*Real.pi+θB)-θ)) 0)^2) 0 ≤ y^2 :=
      max_le (by linarith) (sq_nonneg y)
    nlinarith
  · intro h
    nlinarith

theorem aOutside_of_outer_real_cut (θ y : ℝ) (hy : 0 ≤ y)
    (hb : 1+grooveRadius ≤ archBRadius (θ, (y : ℂ)*I)) :
    aOutside (θ, (y : ℂ)*I) := by
  by_cases hθ : θ ≤ 2*Real.pi+θA
  · have hm : max (128*(θ-(2*Real.pi+θA))) 0 = 0 := max_eq_right (by linarith)
    norm_num [aOutside, archARadius, hm, grooveRadius]
    nlinarith [sq_nonneg y]
  · have hm : max (128*((2*Real.pi+θB)-θ)) 0 = 0 := by
      apply max_eq_right
      unfold θA θB at *
      linarith
    have hr : archBRadius (θ, (y : ℂ)*I) = y := by
      simp [archBRadius, hm, Real.sqrt_sq hy]
    rw [hr] at hb
    have hs := sq_nonneg (archARadius (θ, (y : ℂ)*I)-1)
    dsimp [aOutside]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    norm_num [grooveRadius] at hb ⊢
    nlinarith

theorem target_real_outer_iff (s : Bool) (θ y : ℝ) :
    (θ, (y : ℂ)*I) ∈ cell s false false ∧
      1+grooveRadius ≤ archBRadius (θ, (y : ℂ)*I) ↔
    θ ∈ windowInterval ∧ outerCutClearance θ ≤ y ∧ y ≤ 8 := by
  constructor
  · rintro ⟨⟨ht, hq⟩, hb⟩
    obtain ⟨hw, hn, _, _⟩ := (targetWindowCoord_iff_two_grooves s _).mp ht
    have hy : 0 ≤ y := by simpa [quadrant, sgn] using hq.2
    have hy8 : y ≤ 8 := by simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy] using hn
    exact ⟨hw, (outer_radius_iff_clearance θ y hy).mp hb, hy8⟩
  · rintro ⟨hw, hg, hy8⟩
    have hy : 0 ≤ y := (outerCutClearance_nonneg θ).trans hg
    have hb := (outer_radius_iff_clearance θ y hy).mpr hg
    refine ⟨⟨?_, by simp [quadrant, sgn, hy]⟩, hb⟩
    apply (targetWindowCoord_iff_two_grooves s _).mpr
    refine ⟨hw, ?_, aOutside_of_outer_real_cut θ y hy hb, ?_⟩
    · simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy] using hy8
    · change grooveRadius^2 ≤ (archBRadius (θ, (y : ℂ)*I)-1)^2+((y : ℂ)*I).re^2
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, zero_mul, sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      have hr : 0 ≤ grooveRadius := by norm_num [grooveRadius]
      nlinarith

/-- Exact ordinary graph domain of the original outer real cut. -/
def outerGraphDomain : Set (ℝ × ℝ) :=
  {p | p.1 ∈ windowInterval ∧ outerCutClearance p.1 ≤ p.2 ∧ p.2 ≤ 8}

end Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
