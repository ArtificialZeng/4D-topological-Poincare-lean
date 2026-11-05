import NativeSpherePositiveFrameGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Classical Matrix
namespace Poincare4D.ActualNativeSpherePositiveFrame
open DifferentialGeometry.Topology (CellBoundary)
open ActualSmoothMorseNormalProducts (E2)
open ManifoldRelativeImmersion (JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualCompressionCapSign (positiveFrame inclusionD outwardDet)
open ActualNativeChartMixedCoefficient (sourceFrameCoordinates outwardDet_source_factor)
open ActualNativeChartGlobalSignBridge
open ActualNativeSpherePlaneCoefficientUnit (positive_frame_spans actual_native_sphere_plane_coefficient_unit)
open ActualIntersectionSign
  (R2 R4 SourceMatrix euclideanCoordinates2 euclideanCoordinates4 localSign_sources_pos)

private def frameColumns {ι : Type} (L : E2 →ₗ[ℝ] (ι → ℝ)) (u w : E2) :
    Matrix ι (Fin 2) ℝ :=
  Matrix.of fun i j => L (if j = 0 then u else w) i

private def frameChange (q t : R2) : SourceMatrix :=
  Matrix.of fun i j => if j = 0 then q i else t i

private theorem frameColumns_change {ι : Type} (L : E2 →ₗ[ℝ] (ι → ℝ))
    (r s u w : E2) (q t : R2)
    (hu : u = q 0 • r + q 1 • s) (hw : w = t 0 • r + t 1 • s) :
    frameColumns L u w = frameColumns L r s * frameChange q t := by
  ext i j
  fin_cases j <;>
    simp [frameColumns, frameChange, Matrix.mul_apply, Fin.sum_univ_two, hu, hw, mul_comm]

private theorem sourceFrameCoordinates_eq_columns (u w : E2) :
    sourceFrameCoordinates u w = frameColumns euclideanCoordinates2.toLinearEquiv.toLinearMap u w := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem orientedSpherePlaneCoefficientFrameInvariantTarget_holds :
    orientedSpherePlaneCoefficientFrameInvariantTarget := by
  intro X _ _ _ _ oX S g p y h r s u w hrs huw
  obtain ⟨q, hq⟩ := positive_frame_spans p r s hrs u
  obtain ⟨t, ht⟩ := positive_frame_spans p r s hrs w
  let P := frameChange q t
  have hsource : sourceFrameCoordinates u w = sourceFrameCoordinates r s * P := by
    rw [sourceFrameCoordinates_eq_columns, sourceFrameCoordinates_eq_columns]
    exact frameColumns_change _ r s u w q t hq.symm ht.symm
  have hout : outwardDet p (inclusionD p u) (inclusionD p w) =
      outwardDet p (inclusionD p r) (inclusionD p s) * P.det := by
    rw [outwardDet_source_factor p u w, hsource, Matrix.det_mul,
      outwardDet_source_factor p r s, mul_assoc]
  have hP : 0 < P.det := by
    unfold positiveFrame at hrs huw
    rw [hout] at huw
    exact (mul_pos_iff_of_pos_left hrs).mp huw
  let L : E2 →ₗ[ℝ] R4 := euclideanCoordinates4.toLinearEquiv.toLinearMap.comp
    (mfderiv SphereModel JFour S p).toLinearMap
  have hNative : sphereNativeColumns S p u w = sphereNativeColumns S p r s * P := by
    change frameColumns L u w = frameColumns L r s * P
    exact frameColumns_change L r s u w q t hq.symm ht.symm
  have hSign := localSign_sources_pos (sphereNativeColumns S p r s)
    (planeNativeColumns S g p y h) P (1 : SourceMatrix) hP (by simp)
  rw [Matrix.mul_one] at hSign
  unfold orientedSpherePlaneCoefficient
  rw [hNative, hSign]

theorem nativeSpherePlaneCoefficientCommonUnitTarget_holds :
    nativeSpherePlaneCoefficientCommonUnitTarget := by
  intro X _ _ _ _ oX S g p y h hS hg hmix
  obtain ⟨r, s, hrs⟩ := spherePositiveFrameExistsTarget_holds p
  refine ⟨orientedSpherePlaneCoefficient oX S g p y h r s, ?_, ?_⟩
  · exact actual_native_sphere_plane_coefficient_unit X oX S g p y h hS hg hmix r s hrs
  · intro u w huw
    exact orientedSpherePlaneCoefficientFrameInvariantTarget_holds X oX S g p y h r s u w hrs huw

#print axioms orientedSpherePlaneCoefficientFrameInvariantTarget_holds
#print axioms nativeSpherePlaneCoefficientCommonUnitTarget_holds
end Poincare4D.ActualNativeSpherePositiveFrame
