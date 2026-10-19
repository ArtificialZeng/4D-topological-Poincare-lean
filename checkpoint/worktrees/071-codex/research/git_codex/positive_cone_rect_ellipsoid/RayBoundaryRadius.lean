import ConeGaugeHomeomorph

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped NNReal
namespace Poincare4D.PositiveConeGauge
variable {m : ℕ}

/-- Energy radius of the ORIGINAL rectangular boundary on this anisotropic ray.
Only the nonzero values encode direction; the origin value is a positive
bounded placeholder and is never used as a continuity assertion. -/
def rayRadius (r₀ h : ℝ) (w : Cone m) : ℝ :=
  if w=0 then r₀ else Real.sqrt (energy w)/gauge r₀ h w

theorem rayRadius_pos (r₀ h : ℝ) (hr₀ : 0<r₀) (hh : 0<h) (w : Cone m) :
    0<rayRadius r₀ h w := by
  by_cases hw : w=0
  · simpa [rayRadius,hw] using hr₀
  · simp only [rayRadius,ite_eq_right hw]
    exact div_pos (Real.sqrt_pos.2 (energy_pos w hw)) (gauge_pos r₀ h hr₀ hh w hw)

theorem rectangle_energy_bound (r₀ h : ℝ) (hr₀ : 0≤r₀) (w : Cone m)
    (hw : w∈rectangle r₀ h) : energy w≤r₀^2+2*h := by
  have hsq := (sq_le_sq₀ (norm_nonneg w.1) hr₀).2 hw.1
  change ‖w.1‖^2+2*(w.2:ℝ)≤r₀^2+2*h
  linarith only [hsq,hw.2]

theorem rayRadius_le (r₀ h : ℝ) (hr₀ : 0<r₀) (hh : 0<h) (w : Cone m) :
    rayRadius r₀ h w≤Real.sqrt (r₀^2+2*h) := by
  have houter : Real.sqrt (r₀^2+2*h)^2=r₀^2+2*h := Real.sq_sqrt (by positivity)
  by_cases hw : w=0
  · simp only [rayRadius,ite_eq_left hw]
    nlinarith only [houter,hh,hr₀,Real.sqrt_nonneg (r₀^2+2*h)]
  · have hB := gauge_pos r₀ h hr₀ hh w hw
    let y := dilate (gauge r₀ h w)⁻¹ w
    have hyB : gauge r₀ h y=1 := by
      dsimp [y]
      rw [gauge_dilate r₀ h _ (inv_pos.2 hB).le,inv_mul_cancel₀ hB.ne']
    have hyrect : y∈rectangle r₀ h := (gauge_le_one_iff r₀ h hr₀ hh y).mp hyB.le
    have hybound := rectangle_energy_bound r₀ h hr₀.le y hyrect
    have hsq : energy y=(rayRadius r₀ h w)^2 := by
      dsimp [y]
      rw [energy_dilate]
      simp only [rayRadius,ite_eq_right hw,div_pow,Real.sq_sqrt (energy_nonneg w),inv_pow]
      ring
    rw [hsq] at hybound
    have hR := (rayRadius_pos r₀ h hr₀ hh w).le
    nlinarith only [hybound,houter,hR,Real.sqrt_nonneg (r₀^2+2*h)]

theorem rayRadius_dilate (r₀ h a : ℝ) (ha : 0<a) (w : Cone m) :
    rayRadius r₀ h (dilate a w)=rayRadius r₀ h w := by
  by_cases hw : w=0
  · simp [hw]
  · have hd := dilate_ne_zero a ha.ne' w hw
    simp only [rayRadius,ite_eq_right hw,ite_eq_right hd]
    rw [energy_dilate,gauge_dilate r₀ h a ha.le,
      Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le]
    field_simp

theorem continuousAt_rayRadius (r₀ h : ℝ) (hr₀ : 0<r₀) (hh : 0<h)
    (w : Cone m) (hw : w≠0) : ContinuousAt (rayRadius r₀ h) w := by
  have hc := (Real.continuous_sqrt.comp continuous_energy).continuousAt.div
    (continuous_gauge r₀ h).continuousAt (gauge_pos r₀ h hr₀ hh w hw).ne'
  apply hc.congr_of_eventuallyEq
  have hne : ∀ᶠ z : Cone m in 𝓝 w,z≠0 := isClosed_singleton.isOpen_compl.mem_nhds hw
  filter_upwards [hne] with z hz
  exact ite_eq_right hz

theorem radius_le_rayRadius_iff (r₀ h : ℝ) (hr₀ : 0<r₀) (hh : 0<h) (w : Cone m) :
    Real.sqrt (energy w)≤rayRadius r₀ h w ↔ w∈rectangle r₀ h := by
  by_cases hw : w=0
  · simp [hw,rayRadius,rectangle,hr₀.le,hh.le]
  · rw [rayRadius,ite_eq_right hw,le_div_iff₀ (gauge_pos r₀ h hr₀ hh w hw),
      ←gauge_le_one_iff r₀ h hr₀ hh]
    have hρ := Real.sqrt_pos.2 (energy_pos w hw)
    constructor <;> intro ht <;> nlinarith only [hρ,ht]

#print axioms rayRadius_le
end Poincare4D.PositiveConeGauge
