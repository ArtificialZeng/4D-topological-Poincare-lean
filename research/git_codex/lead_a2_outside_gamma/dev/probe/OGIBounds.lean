import PCA2OutsideCase9
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.OGI
open BoundaryPeriodicOutside

def j11 (t u : ℝ) := -12*hump t + (30*hump t-3)*Real.sin (u/2)/4
def j12 (t u : ℝ) := -(1-2*t)*(1+5*hump t)*Real.cos (u/2)/8
def j21 (t u : ℝ) := (1-2*t)*(3*Real.cos (u/2)/4-8*u*hump t)
def j22 (t u : ℝ) := -(1+3*hump t)*Real.sin (u/2)/8-4*(hump t)^2

theorem trig_bounds {u : ℝ} (hu : |u| ≤ 1/16) :
    |Real.sin (u/2)| ≤ 1/32 ∧ 1023/1024 ≤ Real.cos (u/2) ∧
      Real.cos (u/2) ≤ 1 := by
  have hu' := abs_le.mp hu
  have hhalf : |u/2| ≤ 1/32 := by rw [abs_le]; constructor <;> linarith
  have hs := (Real.abs_sin_le_abs (x := u/2)).trans hhalf
  have hc := Real.one_sub_sq_div_two_le_cos (x := u/2)
  have hsq : (u/2)^2 ≤ (1/32:ℝ)^2 := by nlinarith [(abs_le.mp hhalf).1, (abs_le.mp hhalf).2]
  exact ⟨hs, by nlinarith, Real.cos_le_one _⟩

/-- Exact diagonal and cross-term bounds for P J on the left half. -/
theorem coefficient_bounds {t u : ℝ} (ht : t ∈ Icc 0 (1/2)) (hu : |u| ≤ 1/16) :
    11*hump t+(1-2*t)/32 ≤ -j11 t u+j21 t u/10 ∧
    hump t/10+(1-2*t)/256 ≤ -j12 t u/10-j22 t u/6 ∧
    |-j12 t u+j22 t u/10-j11 t u/10-j21 t u/6| ≤
      2*hump t+(1-2*t)/256 := by
  obtain ⟨hs,hc,hc1⟩ := trig_bounds hu
  have hs' := abs_le.mp hs
  have hu' := abs_le.mp hu
  generalize hhdef : hump t = h at *
  generalize hxdef : 1-2*t = x at *
  have hh : 0 ≤ h := hhdef ▸ hump_nonneg ⟨ht.1, by linarith [ht.2]⟩
  have hh1 : h ≤ 1/4 := hhdef ▸ hump_le_quarter t
  have hx : 0 ≤ x := by linarith [ht.2]
  have hx1 : x ≤ 1 := by linarith [ht.1]
  have hid : x^2+4*h=1 := by rw [← hxdef, ← hhdef]; unfold hump; ring
  have hxx : x^2 ≤ x := by nlinarith
  have hxh : x*h ≤ x/4 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hh1)]
  have hslo : -(30*h+3)/128 ≤ -(30*h-3)*Real.sin (u/2)/4 := by
    nlinarith [mul_nonneg hh (sub_nonneg.mpr hs'.2),
      mul_nonneg hh (sub_nonneg.mpr hs'.1)]
  have hcprod : x*(3*(1023/1024)/4-8*(1/16)*h) ≤
      x*(3*Real.cos (u/2)/4-8*u*h) := by
    have := mul_nonneg (mul_nonneg hx hh) (sub_nonneg.mpr hu'.2)
    have := mul_nonneg hx (sub_nonneg.mpr hc)
    nlinarith
  have ha : 11*h+x/32 ≤ 12*h-(30*h-3)*Real.sin (u/2)/4 +
      x*(3*Real.cos (u/2)/4-8*u*h)/10 := by nlinarith
  have hdprod : x*(1+5*h)*(1023/1024)/80 ≤ x*(1+5*h)*Real.cos (u/2)/80 := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (mul_nonneg hx (by positivity))) (by norm_num)
  have hsprod : -(1+3*h)/1536 ≤ (1+3*h)*Real.sin (u/2)/48 := by
    nlinarith [mul_nonneg (show 0 ≤ 1+3*h by positivity) (sub_nonneg.mpr hs'.1)]
  have hpoly : h/10+x/256 ≤ x*(1+5*h)*(1023/1024)/80 -(1+3*h)/1536+2*h^2/3 := by
    have he : h=(1-x^2)/4 := by linarith
    rw [he]
    have hb : 0 ≤ (159/10240:ℝ)*(1-x)^4 +
        (28279/327680:ℝ)*x*(1-x)^3 + (106063/983040:ℝ)*x^2*(1-x)^2 +
        (1663/491520:ℝ)*x^3*(1-x) + (1949/245760:ℝ)*x^4 := by positivity
    nlinarith only [hb]
  have hd : h/10+x/256 ≤ x*(1+5*h)*Real.cos (u/2)/80 +
      (1+3*h)*Real.sin (u/2)/48+2*h^2/3 := by linarith
  have hxhc : 0 ≤ x*h*Real.cos (u/2) ∧ x*h*Real.cos (u/2) ≤ h := by
    constructor
    · positivity
    · have hxhc : x*Real.cos (u/2) ≤ 1 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hc1)]
      nlinarith [mul_nonneg hh (sub_nonneg.mpr hxhc)]
  have hxu : -(h/16) ≤ x*u*h ∧ x*u*h ≤ h/16 := by
    have hxh1 : x*h ≤ h := by nlinarith [mul_nonneg hh (sub_nonneg.mpr hx1)]
    constructor <;> nlinarith [mul_nonneg (mul_nonneg hx hh) (sub_nonneg.mpr hu'.1),
      mul_nonneg (mul_nonneg hx hh) (sub_nonneg.mpr hu'.2)]
  have hss : -(1/512+63*h/2560) ≤ (1/16-63*h/80)*Real.sin (u/2) ∧
      (1/16-63*h/80)*Real.sin (u/2) ≤ 1/512+63*h/2560 := by
    constructor <;> nlinarith [mul_nonneg hh (sub_nonneg.mpr hs'.1),
      mul_nonneg hh (sub_nonneg.mpr hs'.2)]
  have hh2 : h^2 ≤ h/4 := by nlinarith
  have hb : |h*(6/5+5*x*Real.cos (u/2)/8+4*x*u/3-2*h/5)+
      (1/16-63*h/80)*Real.sin (u/2)| ≤ 2*h+x/256 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg h]
  dsimp [j11,j12,j21,j22]
  rw [hhdef, hxdef]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [ha]
  · nlinarith only [hd]
  · convert hb using 2 <;> ring

end Poincare4D.ParentCollarLead.OGI
