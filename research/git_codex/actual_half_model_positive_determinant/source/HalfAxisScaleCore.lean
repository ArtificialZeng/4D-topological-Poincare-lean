import LocalFamilyNativeOrientationTarget
import Mathlib.LinearAlgebra.Determinant

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualHalfModelPositiveDeterminant
open Set Function Metric Topology
open InteriorHalfSpace (E4 euclideanProduct)
open HalfSpaceCollar (E3)
open GlobalSelfPlumbing (Ambient)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas

/-- Actual first-axis scaling through the existing four-dimensional splitting. -/
def axisScale (c : ℝ) : E4 →L[ℝ] E4 :=
  euclideanProduct.symm.toContinuousLinearMap.comp
    (((c • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ E3)).comp
      euclideanProduct.toContinuousLinearMap)

lemma axisScale_apply (c : ℝ) (v : E4) :
    axisScale c v = euclideanProduct.symm (c*(euclideanProduct v).1,(euclideanProduct v).2) := by
  rfl

lemma axisScale_det (c : ℝ) : LinearMap.det (axisScale c).toLinearMap = c := by
  have h := LinearMap.det_conj
    (LinearMap.prodMap (c • LinearMap.id : ℝ →ₗ[ℝ] ℝ) (LinearMap.id : E3 →ₗ[ℝ] E3))
    euclideanProduct.symm.toLinearEquiv
  change LinearMap.det (axisScale c).toLinearMap = _ at h
  rw [h,LinearMap.det_prodMap]
  simp

end Poincare4D.ActualHalfModelPositiveDeterminant
#print axioms Poincare4D.ActualHalfModelPositiveDeterminant.axisScale_det
