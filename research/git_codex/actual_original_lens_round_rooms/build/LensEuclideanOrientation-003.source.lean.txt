import ScaledStripCharts
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms

theorem euclidean_conjugate_det (L : ℂ →L[ℝ] ℂ) :
    (euclideanCoordinates.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (L.comp euclideanCoordinates.symm.toContinuousLinearEquiv.toContinuousLinearMap)).det = L.det := by
  exact LinearMap.det_conj (L : ℂ →ₗ[ℝ] ℂ) euclideanCoordinates.toLinearEquiv

theorem euclidean_chart_derivative (p : ℂ) (R : ℝ) (hR : R ≠ 0)
    (hp : p ∈ sourceStrip) :
    HasFDerivAt (euclideanStripChart p R hR)
      (euclideanCoordinates.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((R • stripDerivative p).comp
          euclideanCoordinates.symm.toContinuousLinearEquiv.toContinuousLinearMap)) 0 := by
  have ht : HasFDerivAt (fun u : ℂ => p + u) (1 : ℂ →L[ℝ] ℂ) 0 := by
    convert (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_add p using 1
    rfl
  have hp0 : HasFDerivAt stripF (stripDerivative p) (p + 0) := by
    simpa only [add_zero] using hasFDerivAt_stripF hp
  have hf := (hp0.comp 0 ht).const_smul R
  have hm : HasFDerivAt (fun u : ℂ => R • stripF (p + u)) (R • stripDerivative p)
      (euclideanCoordinates.symm (0 : EuclideanSpace ℝ (Fin 2))) := by
    convert hf using 1 <;> first | rfl | simp only [map_zero, ContinuousLinearMap.comp_id]
  have hc := euclideanCoordinates.toContinuousLinearEquiv.hasFDerivAt.comp 0
    (hm.comp 0 euclideanCoordinates.symm.toContinuousLinearEquiv.hasFDerivAt)
  convert hc using 1
  · funext u
    exact euclideanStripChart_apply p R hR u

theorem euclidean_chart_det_negative (p : ℂ) (R : ℝ) (hR : 0 < R)
    (hp : p ∈ sourceStrip) :
    (fderiv ℝ (euclideanStripChart p R (ne_of_gt hR)) 0).det < 0 := by
  rw [(euclidean_chart_derivative p R (ne_of_gt hR) hp).fderiv, euclidean_conjugate_det]
  have h := scaled_strip_det_negative hR hp
  change (fderiv ℝ (R • stripF) p).det < 0 at h
  rwa [((hasFDerivAt_stripF hp).const_smul R).fderiv] at h
end Poincare4D.ActualOriginalLensRoundRooms
