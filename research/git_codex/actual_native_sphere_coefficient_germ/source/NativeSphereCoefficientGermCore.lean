import NativeSphereCoefficientGermTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeSphereCoefficientGerm
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeChartGlobalSignBridge
open ActualIntersectionSign (euclideanCoordinates4)
open ActualImmersionSelfPairs (tangentTransport)

/-- The sphere germ gives the same native columns and physical value. Both
opposing columns already use the derivative of the same plane at the same point. -/
theorem nativeSphereCoefficientGermTarget_holds : nativeSphereCoefficientGermTarget := by
  intro X _ _ _ _ oX S S0 g p y h h0 hGerm u w
  have hsphere : sphereNativeColumns S p u w = sphereNativeColumns S0 p u w := by
    unfold sphereNativeColumns
    rw [hGerm.mfderiv_eq (I := SphereModel) (I' := JFour)]
    rfl
  have hplane : planeNativeColumns S g p y h = planeNativeColumns S0 g p y h0 := by
    ext i j
    let v := mfderiv IPlane JFour g y (if j = 0 then (1 : ℂ) else Complex.I)
    change euclideanCoordinates4 (tangentTransport h.symm v) i =
      euclideanCoordinates4 (tangentTransport h0.symm v) i
    have hleft := ActualLocalPairTransversality.tangentTransport_apply_native h.symm v
    have hright := ActualLocalPairTransversality.tangentTransport_apply_native h0.symm v
    exact congrArg (fun z => euclideanCoordinates4 z i) (hleft.trans hright.symm)
  unfold orientedSpherePlaneCoefficient
  rw [hsphere, hplane, hGerm.eq_of_nhds]

end Poincare4D.ActualNativeSphereCoefficientGerm
#print axioms Poincare4D.ActualNativeSphereCoefficientGerm.nativeSphereCoefficientGermTarget_holds
