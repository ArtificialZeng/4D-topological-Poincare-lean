import OutsideStripTarget
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOutsideStripImmersion
open Set GlobalSelfPlumbing BoundaryPeriodicOutside

def dxT (t u : ℝ) : ℝ := -12*hump t + (1/4:ℝ)*(-3+30*hump t)*Real.sin (u/2)
def dxU (t u : ℝ) : ℝ := -(1-2*t)*(1/4+(5/4:ℝ)*hump t)*Real.cos (u/2)/2
def dyT (t u : ℝ) : ℝ := (1-2*t)*((3/4:ℝ)*Real.cos (u/2)-8*u*hump t)
def dyU (t u : ℝ) : ℝ := -(1/4+(3/4:ℝ)*hump t)*Real.sin (u/2)/2-4*(hump t)^2
def jacobian (t u : ℝ) : ℝ := dxT t u * dyU t u - dxU t u * dyT t u

/-- A quantitative certificate on the entire prescribed strip, not just its centre. -/
theorem polynomial_jacobian_pos (h a s c u : ℝ)
    (hh : 0 ≤ h) (hh' : h ≤ 1/4) (ha : a^2 = 1-4*h)
    (hs : |s| ≤ 1/32) (hc : |c| ≤ 1) (hsc : s^2+c^2=1)
    (hu : |u| ≤ 1/16) :
    0 < 48*h^3 + (3/32:ℝ)*a^2*(1+5*h)*c^2 +
      (3/2:ℝ)*h*(1+5*h-20*h^2)*s +
      (1/32:ℝ)*(3-30*h)*(1+3*h)*s^2 -
      a^2*(1+5*h)*h*c*u := by
  have hsq : h^2 ≤ h/4 := by nlinarith
  have hsmall : 0 ≤ 1+5*h-20*h^2 := by nlinarith
  have hlarge : 1+5*h-20*h^2 ≤ 9/4 := by nlinarith [sq_nonneg h]
  have hlin0 : 0 ≤ (3/2:ℝ)*h*(1+5*h-20*h^2) := by positivity
  have hlin1 : (3/2:ℝ)*h*(1+5*h-20*h^2) ≤ 27/32 := by
    calc
      _ ≤ (3/2:ℝ)*(1/4)*(9/4) :=
        mul_le_mul (by nlinarith) hlarge hsmall (by norm_num)
      _ = _ := by norm_num
  have hlin : |(3/2:ℝ)*h*(1+5*h-20*h^2)*s| ≤ 27/1024 := by
    rw [abs_mul, abs_of_nonneg hlin0]
    calc
      _ ≤ (27/32:ℝ)*(1/32) := mul_le_mul hlin1 hs (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hs2 : s^2 ≤ 1/1024 := by
    have h := (abs_le.mp hs)
    nlinarith [sq_nonneg (s+1/32), sq_nonneg (s-1/32)]
  have hquad0 : |3-30*h| ≤ 9/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hquad1 : |1+3*h| ≤ 7/4 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hquad : |(1/32:ℝ)*(3-30*h)*(1+3*h)*s^2| ≤ 63/262144 := by
    simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ)<1/32)]
    have hs2' : |s|^2 ≤ 1/1024 := by simpa only [sq_abs] using hs2
    calc
      _ ≤ ((1/32:ℝ)*(9/2)*(7/4))*(1/1024) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hquad0 (by norm_num))
          hquad1 (abs_nonneg _) (by norm_num)) hs2' (sq_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hah : a^2*h ≤ 1/16 := by nlinarith [sq_nonneg (h-1/8)]
  have hprod0 : 0 ≤ a^2*(1+5*h)*h := by positivity
  have hprod1 : a^2*(1+5*h)*h ≤ 9/64 := by
    calc
      _ = (a^2*h)*(1+5*h) := by ring
      _ ≤ (1/16:ℝ)*(9/4) := mul_le_mul hah (by linarith) (by linarith) (by norm_num)
      _ = _ := by norm_num
  have hprod : |a^2*(1+5*h)*h*c*u| ≤ 9/1024 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hprod0]
    calc
      _ ≤ ((9/64:ℝ)*1)*(1/16) :=
        mul_le_mul (mul_le_mul hprod1 hc (abs_nonneg _) (by norm_num))
          hu (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hc2 : (15/16:ℝ) ≤ c^2 := by linarith
  have hmain : (45/1024:ℝ) ≤ 48*h^3 + (3/32:ℝ)*a^2*(1+5*h)*c^2 := by
    by_cases hsplit : 1/8 ≤ h
    · have h3 : (1/512:ℝ) ≤ h^3 := by
        have h2 : (1/64:ℝ) ≤ h^2 := by nlinarith
        have := mul_le_mul h2 hsplit (by norm_num : (0:ℝ)≤1/8) (sq_nonneg h)
        nlinarith
      have hpos : 0 ≤ (3/32:ℝ)*a^2*(1+5*h)*c^2 := by positivity
      linarith
    · have ha2 : (1/2:ℝ) ≤ a^2 := by linarith
      have hmult : (45/1024:ℝ) ≤ (3/32:ℝ)*a^2*(1+5*h)*c^2 := by
        calc
          _ = ((3/32:ℝ)*(1/2)*1)*(15/16) := by norm_num
          _ ≤ _ := mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left ha2 (by norm_num))
              (by linarith : (1:ℝ)≤1+5*h) (by norm_num) (by positivity))
            hc2 (by norm_num) (by positivity)
      have h3 : 0 ≤ h^3 := by positivity
      linarith
  have hl := (abs_le.mp hlin).1
  have hq := (abs_le.mp hquad).1
  have hp := (abs_le.mp hprod).2
  linarith

theorem jacobian_pos {t u : ℝ} (ht : t ∈ Icc 0 1) (hu : |u| ≤ BoundaryPeriodicLocal.gap/2) :
    0 < jacobian t u := by
  have hh : 0 ≤ hump t := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hh' : hump t ≤ 1/4 := by dsimp [hump]; nlinarith [sq_nonneg (t-1/2)]
  have ha : (1-2*t)^2 = 1-4*hump t := by unfold hump; ring
  have hu' : |u| ≤ 1/16 := by
    norm_num [BoundaryPeriodicLocal.gap,portRadius,normalRadius] at hu ⊢
    exact hu
  have hs : |Real.sin (u/2)| ≤ 1/32 := by
    calc
      _ ≤ |u/2| := Real.abs_sin_le_abs
      _ = |u|/2 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      _ ≤ _ := by linarith
  have hp := polynomial_jacobian_pos (hump t) (1-2*t) (Real.sin (u/2))
    (Real.cos (u/2)) u hh hh' ha hs (Real.abs_cos_le_one _) (Real.sin_sq_add_cos_sq _) hu'
  convert hp using 1
  dsimp [jacobian,dxT,dxU,dyT,dyU]
  ring

end Poincare4D.ActualOutsideStripImmersion
