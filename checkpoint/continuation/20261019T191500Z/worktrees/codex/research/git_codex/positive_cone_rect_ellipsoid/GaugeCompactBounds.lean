import PositiveConeGauge

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped NNReal
namespace Poincare4D.PositiveConeGauge
variable {m : ℕ}

theorem continuous_energy : Continuous (energy (m:=m)) :=
  continuous_fst.norm.pow 2 |>.add ((NNReal.continuous_coe.comp continuous_snd).const_mul 2)

theorem continuous_gauge (r₀ h : ℝ) : Continuous (gauge (m:=m) r₀ h) :=
  (continuous_fst.norm.div_const r₀).max
    (Real.continuous_sqrt.comp ((NNReal.continuous_coe.comp continuous_snd).div_const h))

theorem unit_energy_nonempty : ({w : Cone m | energy w=1} : Set (Cone m)).Nonempty := by
  refine ⟨(0,1/2),?_⟩
  norm_num [energy]

theorem unit_energy_compact : IsCompact {w : Cone m | energy w=1} := by
  have hc : IsClosed {w : Cone m | energy w=1} :=
    isClosed_eq continuous_energy continuous_const
  apply ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).prod
    (isCompact_Icc (a:=(0:ℝ≥0)) (b:=1))).of_isClosed_subset hc
  intro w hw
  have ht : 0≤(w.2:ℝ) := by positivity
  change ‖w.1‖^2+2*(w.2:ℝ)=1 at hw
  refine ⟨?_,⟨by positivity,?_⟩⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith only [hw,ht,norm_nonneg w.1]
  · apply NNReal.coe_le_coe.mp
    change (w.2:ℝ)≤1
    nlinarith only [hw,sq_nonneg ‖w.1‖]

theorem alpha_on_unit (r₀ h r₁ : ℝ) (w : Cone m) (hw : energy w=1) :
    alpha r₀ h r₁ w = r₁*gauge r₀ h w := by
  have hn : w≠0 := by intro h; subst w; simp at hw
  simp [alpha,hn,hw]

theorem exists_alpha_bounds (r₀ h r₁ : ℝ) (hr₀ : 0<r₀) (hh : 0<h) (hr₁ : 0<r₁) :
    ∃ c C : ℝ, 0<c ∧ c≤1 ∧ 1≤C ∧
      ∀ w : Cone m, c≤alpha r₀ h r₁ w ∧ alpha r₀ h r₁ w≤C := by
  let f : Cone m → ℝ := fun w => r₁*gauge r₀ h w
  have hf : Continuous f := (continuous_gauge r₀ h).const_mul r₁
  obtain ⟨lo,hlo,hmin⟩ := unit_energy_compact.exists_isMinOn unit_energy_nonempty hf.continuousOn
  obtain ⟨hi,hhi,hmax⟩ := unit_energy_compact.exists_isMaxOn unit_energy_nonempty hf.continuousOn
  have hloeq : alpha r₀ h r₁ lo=f lo := alpha_on_unit r₀ h r₁ lo hlo
  have hloc : 0<f lo := hloeq ▸ alpha_pos r₀ h r₁ hr₀ hh hr₁ lo
  refine ⟨min 1 (f lo),max 1 (f hi),lt_min (by norm_num) hloc,
    min_le_left _ _,le_max_left _ _,?_⟩
  intro w
  by_cases hw : w=0
  · simp only [alpha,ite_eq_left hw]
    exact ⟨min_le_left _ _,le_max_left _ _⟩
  · let a := (Real.sqrt (energy w))⁻¹
    have hs : 0<Real.sqrt (energy w) := Real.sqrt_pos.2 (energy_pos w hw)
    have ha : 0<a := inv_pos.2 hs
    have he : energy (dilate a w)=1 := by
      rw [energy_dilate]
      dsimp [a]
      rw [inv_pow,Real.sq_sqrt (energy_nonneg w)]
      exact inv_mul_cancel₀ (energy_pos w hw).ne'
    have hα : alpha r₀ h r₁ w=f (dilate a w) := by
      rw [←alpha_dilate r₀ h r₁ a ha w,alpha_on_unit r₀ h r₁ (dilate a w) he]
    rw [hα]
    exact ⟨(min_le_right _ _).trans (hmin he),
      (hmax he).trans (le_max_right _ _)⟩

theorem exists_factor_bounds (r₀ h r₁ : ℝ) (hr₀ : 0<r₀) (hh : 0<h) (hr₁ : 0<r₁) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ s : unitInterval, ∀ w : Cone m,
      c≤factor r₀ h r₁ s w ∧ factor r₀ h r₁ s w≤C := by
  obtain ⟨c,C,hc,hc1,hC1,hB⟩ := exists_alpha_bounds (m:=m) r₀ h r₁ hr₀ hh hr₁
  refine ⟨c,C,hc,lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hC1,?_⟩
  intro s w
  have hs₀ := s.property.1
  have hs₁ := s.property.2
  obtain ⟨hca,haC⟩ := hB w
  dsimp [factor]
  constructor
  · nlinarith only [hca,hc1,hs₀,hs₁]
  · nlinarith only [haC,hC1,hs₀,hs₁]

end Poincare4D.PositiveConeGauge
