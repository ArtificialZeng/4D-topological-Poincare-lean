import ExcisionTakeoverTarget
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical
namespace Poincare4D.RectangleExcisionTakeover
open RectangleRadialExcision ActualIntegerFramingObstruction

theorem rectangle_closed : IsClosed rectangle := by
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)))

theorem rectangle_strict_interior {q : ℂ}
    (h0 : 0 < q.re) (h1 : q.re < 1) (h2 : 0 < q.im) (h3 : q.im < 2) :
    q ∈ interior rectangle := by
  let U : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im < 2}
  have ho : IsOpen U := by
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))))
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ho.mem_nhds ⟨h0,h1,h2,h3⟩)
    (fun z hz => ⟨hz.1.le,hz.2.1.le,hz.2.2.1.le,hz.2.2.2.le⟩))

theorem center_interior (τ : ℝ) (h0 : 0 < τ) (h1 : τ < 1) : center τ ∈ interior rectangle := by
  exact rectangle_strict_interior h0 h1 (by norm_num [RectangleRadialExcision.center])
    (by norm_num [RectangleRadialExcision.center])

-- Membership in the open segment is enough; no alternate radial homeomorphism is used.
theorem rectangle_convex : Convex ℝ rectangle := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0,hx1,hx2,hx3⟩
  rcases hy with ⟨hy0,hy1,hy2,hy3⟩
  simp only [rectangle, mem_ofPred_eq, Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im]
  change 0 ≤ a*x.re+b*y.re ∧ a*x.re+b*y.re ≤ 1 ∧
    0 ≤ a*x.im+b*y.im ∧ a*x.im+b*y.im ≤ 2
  constructor
  · positivity
  constructor
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx1),mul_nonneg hb (sub_nonneg.mpr hy1)]
  constructor
  · positivity
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx3),mul_nonneg hb (sub_nonneg.mpr hy3)]

theorem radius_pos {τ : ℝ} (S : ScalarInput τ) (z : Circle) : 0 < radius τ z :=
  inv_pos.mpr (S.1 z)

theorem ray_mem_iff {τ : ℝ} (S : ScalarInput τ) (z : Circle) (s : ℝ) (hs : 0 ≤ s) :
    center τ+(s:ℂ)*(z:ℂ) ∈ rectangle ↔ s ≤ radius τ z := by
  rw [S.2.2 z s hs]
  simpa [radius,div_eq_mul_inv] using ((le_div_iff₀ (S.1 z)) : s ≤ 1 / gauge τ z ↔ s * gauge τ z ≤ 1).symm

theorem ray_norm {τ s : ℝ} (hs : 0 ≤ s) (z : Circle) :
    ‖center τ+(s:ℂ)*(z:ℂ)-center τ‖=s := by
  rw [add_sub_cancel_left, norm_mul]
  simp [Complex.norm_real, abs_of_nonneg hs]

theorem ray_ne_center {τ s : ℝ} (hs : 0 < s) (z : Circle) :
    center τ+(s:ℂ)*(z:ℂ)≠center τ := by
  intro h
  have hn := ray_norm (τ:=τ) hs.le z
  rw [h,sub_self,norm_zero] at hn
  linarith

theorem small_circle_mem {τ r : ℝ} (hr : 0 < r) (hτ : r < τ) (h1 : r < 1-τ)
    (hquarter : r < (1/4 : ℝ)) (z : Circle) :
    center τ+(r:ℂ)*(z:ℂ)  ∈  rectangle := by
  have hre : -1 ≤ (z:ℂ).re ∧ (z:ℂ).re ≤ 1 := by
    constructor
    · simpa using (abs_le.mp (Complex.abs_re_le_norm (z:ℂ))).1
    · simpa using Complex.re_le_norm (z:ℂ)
  have him : -1 ≤ (z:ℂ).im ∧ (z:ℂ).im ≤ 1 := by
    constructor
    · simpa using (abs_le.mp (Complex.abs_im_le_norm (z:ℂ))).1
    · simpa using Complex.im_le_norm (z:ℂ)
  simp only [rectangle, mem_ofPred_eq, RectangleRadialExcision.center, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  change 0 ≤ τ+r*(z:ℂ).re ∧ τ+r*(z:ℂ).re ≤ 1 ∧
    0 ≤ 1/4+r*(z:ℂ).im ∧ 1/4+r*(z:ℂ).im ≤ 2
  constructor
  · nlinarith [mul_nonneg hr.le (by linarith : 0 ≤ (z:ℂ).re+1)]
  constructor
  · nlinarith [mul_nonneg hr.le (by linarith : 0 ≤ 1-(z:ℂ).re)]
  constructor
  · nlinarith [mul_nonneg hr.le (by linarith : 0 ≤ (z:ℂ).im+1)]
  · nlinarith [mul_nonneg hr.le (by linarith : 0 ≤ 1-(z:ℂ).im)]
end Poincare4D.RectangleExcisionTakeover
