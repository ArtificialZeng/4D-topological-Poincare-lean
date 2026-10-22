import NegativeLocalTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualNegativeLocalWinding
open ActualIntegerFramingObstruction ActualFramingCoordinateNaturality

theorem derivative_error_radius (f : ℂ→ℂ) (p : ℂ) (A : ℂ≃L[ℝ]ℂ)
    (hz : f p=0) (hd : HasFDerivAt f (A : ℂ→L[ℝ]ℂ) p) :
    ∃ δ : ℝ, 0<δ ∧ ∀ v : ℂ, 0<‖v‖ → ‖v‖<δ → ‖f (p+v)-A v‖<‖A v‖ := by
  let C : ℝ := ‖(A.symm : ℂ→L[ℝ]ℂ)‖+1
  have hC : 0<C := by dsimp [C]; positivity
  have he := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).bound (show 0<(1/(2*C):ℝ) by positivity)
  obtain ⟨δ,hδ,hbound⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨δ,hδ,?_⟩
  intro v hv hvδ
  have hb := hbound (show v∈ball (0:ℂ) δ by simpa [mem_ball,dist_zero_right] using hvδ)
  have hb' : ‖f (p+v)-A v‖≤‖v‖/(2*C) := by simpa [hz,div_eq_mul_inv,mul_comm] using hb
  have hb'' := (le_div_iff₀ (show 0<2*C by positivity)).mp hb'
  have hinv : ‖v‖≤‖(A.symm : ℂ→L[ℝ]ℂ)‖*‖A v‖ := by
    simpa using (A.symm : ℂ→L[ℝ]ℂ).le_opNorm (A v)
  have hAv : 0<‖A v‖ := norm_pos_iff.mpr (fun heq=>
    (norm_pos_iff.mp hv) (A.injective (heq.trans (map_zero A).symm)))
  have hcAv : 0<C*‖A v‖ := mul_pos hC hAv
  have hinv' : ‖v‖≤C*‖A v‖ := by dsimp [C]; nlinarith
  nlinarith

theorem straight_nonzero (a e : ℂ) (he : ‖e‖<‖a‖) (t : I) : (1-(t:ℝ)) • e+a≠0 := by
  intro hz
  have ha : a= -((1-(t:ℝ)) • e) := eq_neg_of_add_eq_zero_right hz
  have hn : ‖a‖=(1-(t:ℝ))*‖e‖ := by rw [ha,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.property.2)]
  have ht := t.property.1
  have hne := norm_nonneg e
  nlinarith

theorem radial_norm (r : ℝ) (hr : 0<r) (z : Circle) : ‖(r:ℂ)*(z:ℂ)‖=r := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  simp

theorem linear_standard_value (A : ℂ≃L[ℝ]ℂ) (z : Circle) :
    (linearLoop A (standardTwist 1) z).val=A (z:ℂ) := by
  simp [linearLoop,standardTwist,phaseInclusion]
end Poincare4D.ActualNegativeLocalWinding
