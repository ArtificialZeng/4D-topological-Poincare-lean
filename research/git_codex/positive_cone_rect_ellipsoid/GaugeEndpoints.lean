import PositiveConeGauge

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped NNReal
namespace Poincare4D.PositiveConeGauge
variable {m : ℕ}

theorem gauge_le_one_iff (r₀ h : ℝ) (hr₀ : 0<r₀) (hh : 0<h) (w : Cone m) :
    gauge r₀ h w≤1 ↔ w∈rectangle r₀ h := by
  constructor
  · intro hg
    change ‖w.1‖≤r₀ ∧ (w.2:ℝ)≤h
    constructor
    · have hdiv := (le_max_left _ _).trans hg
      simpa using (div_le_iff₀ hr₀).mp hdiv
    · have hsqrt := (le_max_right _ _).trans hg
      have hd : (w.2:ℝ)/h≤1 := by
        have hsq := (Real.sqrt_le_iff).mp hsqrt
        simpa only [one_pow] using hsq.2
      simpa using (div_le_iff₀ hh).mp hd
  · rintro ⟨hv,ht⟩
    apply max_le
    · exact (div_le_iff₀ hr₀).mpr (by simpa using hv)
    · apply Real.sqrt_le_iff.mpr
      refine ⟨by norm_num,?_⟩
      norm_num
      exact (div_le_iff₀ hh).mpr (by simpa using ht)

theorem forward_one_energy (r₀ h r₁ : ℝ) (w : Cone m) :
    energy (forward r₀ h r₁ 1 w)=r₁^2*(gauge r₀ h w)^2 := by
  by_cases hw : w=0
  · simp [hw]
  · change energy (dilate (factor r₀ h r₁ 1 w) w)=_
    rw [energy_dilate]
    have hfactor : factor r₀ h r₁ 1 w = r₁*gauge r₀ h w/Real.sqrt (energy w) := by
      simp [factor,alpha,hw]
    rw [hfactor, div_pow,Real.sq_sqrt (energy_nonneg w)]
    field_simp [(energy_pos w hw).ne']

theorem forward_one_mem_iff (r₀ h r₁ : ℝ) (hr₀ : 0<r₀) (hh : 0<h) (hr₁ : 0<r₁)
    (w : Cone m) :
    forward r₀ h r₁ 1 w∈ellipsoid r₁ ↔ w∈rectangle r₀ h := by
  change energy (forward r₀ h r₁ 1 w)≤r₁^2 ↔ _
  rw [forward_one_energy, ←gauge_le_one_iff r₀ h hr₀ hh]
  have hB := gauge_nonneg r₀ h w
  have hR : 0<r₁^2 := sq_pos_of_pos hr₁
  constructor
  · intro hs
    have hb : (gauge r₀ h w)^2≤1 := by nlinarith only [hs,hR]
    nlinarith only [hb,hB]
  · intro hB1
    have hb : (gauge r₀ h w)^2≤1 := by nlinarith only [hB1,hB]
    nlinarith only [hb,hR]

end Poincare4D.PositiveConeGauge
