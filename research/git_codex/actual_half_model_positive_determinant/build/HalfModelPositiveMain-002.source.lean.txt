import HalfExpLogJacobianCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualHalfModelPositiveDeterminant
open Set Function Metric Topology
open InteriorHalfSpace (E4 euclideanProduct)
open HalfSpaceCollar (E3)
open GlobalSelfPlumbing (Ambient)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas

/-- Actual physical derivative conjugated by A, with no sign assumption on A. -/
def ambientConjugate (D : Ambient →L[ℝ] Ambient) : E4 →L[ℝ] E4 :=
  ambientEquiv.toContinuousLinearMap.comp (D.comp ambientEquiv.symm.toContinuousLinearMap)

lemma ambientConjugate_det (D : Ambient →L[ℝ] Ambient) :
    LinearMap.det (ambientConjugate D).toLinearMap = LinearMap.det D.toLinearMap := by
  exact LinearMap.det_conj D.toLinearMap ambientEquiv.toLinearEquiv

lemma physical_conjugate_hasFDerivAt (τ : Ambient → Ambient) (v : E4)
    (hτ : DifferentiableAt ℝ τ (ambientEquiv.symm v)) :
    HasFDerivAt (fun z : E4 => ambientEquiv (τ (ambientEquiv.symm z)))
      (ambientConjugate (fderiv ℝ τ (ambientEquiv.symm v))) v :=
  ambientEquiv.hasFDerivAt.comp v (hτ.hasFDerivAt.comp v ambientEquiv.symm.hasFDerivAt)

/-- Exact frozen pointwise analytic supplier. Derivative positivity is taken
ONLY at the typed actual physical point; A's orientation sign is irrelevant. -/
theorem halfModelCoordinatePositiveTarget_holds :
    ActualLocalFamilyNativeOrientation.halfModelCoordinatePositiveTarget := by
  intro τ y hy hτ hPositive
  let L := ambientConjugate (fderiv ℝ τ (ambientEquiv.symm (logMap y)))
  have hL : 0 < LinearMap.det L.toLinearMap := by
    rw [ambientConjugate_det]
    exact hPositive
  have hPhysical : HasFDerivAt (fun z : E4 => ambientEquiv (τ (ambientEquiv.symm z))) L (logMap y) :=
    physical_conjugate_hasFDerivAt τ (logMap y) hτ
  have hAll := (expMap_hasFDerivAt (ambientEquiv (τ (ambientEquiv.symm (logMap y))))).comp y
    (hPhysical.comp y (logMap_hasFDerivAt y hy))
  have hExpDet : 0 < LinearMap.det
      (axisScale (Real.exp ((ambientEquiv (τ (ambientEquiv.symm (logMap y)))) 0))).toLinearMap := by
    rw [←(expMap_hasFDerivAt (ambientEquiv (τ (ambientEquiv.symm (logMap y))))).fderiv]
    exact expMap_fderiv_det_pos _
  have hLogDet : 0 < LinearMap.det (axisScale ((y 0)⁻¹)).toLinearMap := by
    rw [←(logMap_hasFDerivAt y hy).fderiv]
    exact logMap_fderiv_det_pos y hy
  change 0 < LinearMap.det (fderiv ℝ
    (expMap ∘ (fun z : E4 => ambientEquiv (τ (ambientEquiv.symm z))) ∘ logMap) y).toLinearMap
  rw [hAll.fderiv]
  change 0 < LinearMap.det
    ((axisScale (Real.exp ((ambientEquiv (τ (ambientEquiv.symm (logMap y)))) 0))).toLinearMap.comp
      (L.toLinearMap.comp (axisScale ((y 0)⁻¹)).toLinearMap))
  rw [LinearMap.det_comp,LinearMap.det_comp]
  exact mul_pos hExpDet (mul_pos hL hLogDet)

end Poincare4D.ActualHalfModelPositiveDeterminant
#print axioms Poincare4D.ActualHalfModelPositiveDeterminant.halfModelCoordinatePositiveTarget_holds
