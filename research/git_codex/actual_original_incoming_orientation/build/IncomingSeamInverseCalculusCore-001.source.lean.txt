import IncomingSeamSignsTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Filter Metric Topology

/-- A local inverse germ inherits the sign of an actual forward derivative.
Actual seam producers below supply all hypotheses from their literal formulas. -/
lemma inverse_det_positive_of_actual_germ (F Q : (ℂ × ℂ) → (ℂ × ℂ)) (q : ℂ × ℂ)
    (hF : DifferentiableAt ℝ F q) (hQ : DifferentiableAt ℝ Q (F q))
    (hEq : (Q ∘ F) =ᶠ[𝓝 q] id)
    (hp : 0 < LinearMap.det (fderiv ℝ F q).toLinearMap) :
    0 < LinearMap.det (fderiv ℝ Q (F q)).toLinearMap := by
  have hD := hEq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp q hQ hF,fderiv_id] at hD
  have hMul := congrArg (fun L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) => LinearMap.det L.toLinearMap) hD
  change LinearMap.det ((fderiv ℝ Q (F q)).toLinearMap.comp (fderiv ℝ F q).toLinearMap) =
    LinearMap.det (LinearMap.id : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ)) at hMul
  rw [LinearMap.det_comp,LinearMap.det_id] at hMul
  exact (mul_pos_iff_of_pos_right hp).mp (by rw [hMul]; exact zero_lt_one)

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.inverse_det_positive_of_actual_germ
