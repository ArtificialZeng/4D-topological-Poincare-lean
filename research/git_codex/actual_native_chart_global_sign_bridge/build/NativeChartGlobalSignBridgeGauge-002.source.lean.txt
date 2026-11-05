import NativeChartGlobalSignBridgeChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeChartGlobalSignBridge
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open ManifoldRelativeImmersion (JFour IPlane ICoord)
open ActualNativeChartMixedNonsingular ActualNativeOrientationNextSpec
open ActualNativeEndpointOrientation ActualIntersectionSign ActualNativeChartMixedCoefficient
open ActualOrientedPlumbingSigns ActualSphereCoorientationIndex TransverseSphereIntersections
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- Conjugation uses precisely the two original ordered real coordinate bases. -/
theorem chartForwardFrame_det
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (x : chartSourceOpen c) :
    LinearMap.det (chartForwardFrame c x).toLinearMap=(actualChartMatrix c x.val).det := by
  have hc := LinearMap.det_conj (chartForwardFrame c x).toLinearMap euclideanCoordinates4.toLinearEquiv
  have he : (euclideanCoordinates4.toLinearEquiv : NativeFour →ₗ[ℝ] R4).comp
      ((chartForwardFrame c x).toLinearMap.comp
        (euclideanCoordinates4.toLinearEquiv.symm : R4 →ₗ[ℝ] NativeFour))=
      (chartCoordinates c x.val).toLinearMap := by
    apply LinearMap.ext
    intro z
    change euclideanCoordinates4 (euclideanCoordinates4.symm
      (complexPairContinuousEquiv (restrictedChartDerivative c x (euclideanCoordinates4.symm z))))=
      complexPairCoordinates (mfderiv JFour ICoord c x.val (euclideanCoordinates4.symm z))
    rw [ContinuousLinearEquiv.apply_symm_apply,restrictedChartDerivative_apply]
    rfl
  rw [he] at hc
  exact hc.symm.trans ((LinearMap.det_toMatrix' _).symm.trans
    (congrArg Matrix.det (chartCoordinates_matrix c x.val)))

theorem native_frame_inverse_sign (F : NativeFour ≃L[ℝ] NativeFour) :
    ((SignType.sign (LinearMap.det F.symm.toLinearMap) : SignType) : ℤ)=
      ((SignType.sign (LinearMap.det F.toLinearMap) : SignType) : ℤ) := by
  have hp : LinearMap.det F.symm.toLinearMap * LinearMap.det F.toLinearMap=1 := by
    have he : F.symm.toLinearMap.comp F.toLinearMap=LinearMap.id := by
      apply LinearMap.ext
      intro z
      exact F.symm_apply_apply z
    have hh := congrArg LinearMap.det he
    simpa only [LinearMap.det_comp,LinearMap.det_id] using hh
  have hf : LinearMap.det F.toLinearMap≠0 := F.toLinearEquiv.isUnit_det'.ne_zero
  have hi : LinearMap.det F.symm.toLinearMap≠0 := F.symm.toLinearEquiv.isUnit_det'.ne_zero
  rcases hf.lt_or_gt with hn|hpos <;> rcases hi.lt_or_gt with hin|hip
  · rw [sign_neg hin,sign_neg hn]
  · exfalso
    nlinarith
  · exfalso
    nlinarith
  · rw [sign_pos hip,sign_pos hpos]

omit [T2Space X] in
/-- Identification with agreement of two REAL smooth orientations. Neither
native preferred-chart correction factor is assumed continuous. -/
theorem actual_gauge_eq_orientation_agreement
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (x : chartSourceOpen c) :
    actualChartOrientationGauge oX c x.val=
      (if (ambientRestrictedOrientation oX c).val x=(chartReferencePullback c).val x
        then (1:ℤ) else -1) := by
  have h := native_orientation_comparison
    ((ambientSmoothOrientation oX).val x.val) (chartForwardFrame c x).symm
  change nativeOrientationCorrection oX x.val *
    ((SignType.sign (LinearMap.det (chartForwardFrame c x).symm.toLinearMap) : SignType) : ℤ)=
      (if (ambientSmoothOrientation oX).val x.val=
        Orientation.map _ (chartForwardFrame c x).symm.toLinearEquiv standardNativeOrientation
        then 1 else -1) at h
  rw [native_frame_inverse_sign,chartForwardFrame_det] at h
  rw [chartReferencePullback_value]
  exact h

omit [T2Space X] in
theorem actual_gauge_locallyConstant
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) :
    IsLocallyConstant (fun x : c.source=>actualChartOrientationGauge oX c x.val) := by
  have h := (actual_orientation_agreement_locallyConstant oX c).comp
    (fun p : Prop=>if p then (1:ℤ) else -1)
  have he : (fun x : c.source=>actualChartOrientationGauge oX c x.val)=
      (fun x : chartSourceOpen c=>if
        (ambientRestrictedOrientation oX c).val x=(chartReferencePullback c).val x
        then (1:ℤ) else -1) := by
    funext x
    exact actual_gauge_eq_orientation_agreement oX c x
  rw [he]
  exact h

end Poincare4D.ActualNativeChartGlobalSignBridge
#print axioms Poincare4D.ActualNativeChartGlobalSignBridge.actual_gauge_locallyConstant
