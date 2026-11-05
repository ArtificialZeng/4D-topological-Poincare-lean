import NativeChartGlobalSignBridgeAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeChartGlobalSignBridge
open Set Function Filter Topology
open scoped Manifold ContDiff Classical Matrix
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (JFour IPlane ICoord)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeChartMixedCoefficient ActualNativeOrientationNextSpec
open ActualIntersectionSign ActualImmersionSelfPairs
open ActualSphereCoorientationIndex TransverseSphereIntersections

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem chartCoordinates_mulVec
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (x : X) (z : NativeFour) :
    actualChartMatrix c x *ᵥ euclideanCoordinates4 z=
      complexPairCoordinates (mfderiv JFour ICoord c x z) := by
  rw [←chartCoordinates_matrix,derivativeMatrix,LinearMap.toMatrix'_mulVec]
  change complexPairCoordinates (mfderiv JFour ICoord c x
    (euclideanCoordinates4.symm (euclideanCoordinates4 z)))=_
  rw [ContinuousLinearEquiv.symm_apply_apply]

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem actual_sphere_chart_columns
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (S : CellBoundary 3 → X) (p : CellBoundary 3) (u w : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.of fun i j=>complexPairCoordinates
      (nativeChartSphereFirst c S p (if j=0 then u else w)) i)=
      actualChartMatrix c (S p)*sphereNativeColumns S p u w := by
  ext i j
  change complexPairCoordinates (mfderiv JFour ICoord c (S p)
    (mfderiv SphereModel JFour S p (if j=0 then u else w))) i=
      (actualChartMatrix c (S p) *ᵥ euclideanCoordinates4
        (mfderiv SphereModel JFour S p (if j=0 then u else w))) i
  exact congrFun (chartCoordinates_mulVec c (S p)
    (mfderiv SphereModel JFour S p (if j=0 then u else w))).symm i

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem actual_plane_chart_columns
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (S : CellBoundary 3 → X) (g : ℂ → X) (p : CellBoundary 3) (y : ℂ) (h : S p=g y) :
    complexSheetMatrix (nativeChartSphereSecond c S g p y h)=
      actualChartMatrix c (S p)*planeNativeColumns S g p y h := by
  ext i j
  change complexPairCoordinates (mfderiv JFour ICoord c (S p)
    ((ActualImmersionSelfPairs.tangentTransport h.symm).toContinuousLinearMap
      (mfderiv IPlane JFour g y (if j=0 then (1:ℂ) else Complex.I)))) i=
      (actualChartMatrix c (S p) *ᵥ euclideanCoordinates4
        ((ActualImmersionSelfPairs.tangentTransport h.symm).toContinuousLinearMap
          (mfderiv IPlane JFour g y (if j=0 then (1:ℂ) else Complex.I)))) i
  exact congrFun (chartCoordinates_mulVec c (S p)
    ((ActualImmersionSelfPairs.tangentTransport h.symm).toContinuousLinearMap
      (mfderiv IPlane JFour g y (if j=0 then (1:ℂ) else Complex.I)))).symm i

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem native_chart_coefficient_actual_matrix
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (S : CellBoundary 3 → X) (g : ℂ → X) (p : CellBoundary 3) (y : ℂ) (h : S p=g y)
    (u w : EuclideanSpace ℝ (Fin 2)) :
    nativeChartSphereFrameCoefficient c S g p y h u w=
      ((SignType.sign (actualChartMatrix c (S p)).det : SignType) : ℤ)*
        localSign (sphereNativeColumns S p u w) (planeNativeColumns S g p y h) := by
  unfold nativeChartSphereFrameCoefficient
  rw [actual_sphere_chart_columns,actual_plane_chart_columns]
  simp [localSign,jointMatrix_ambient_mul,Matrix.det_mul,sign_mul]

omit [T2Space X] in
theorem actual_global_coefficient_dictionary
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (S : CellBoundary 3 → X) (g : ℂ → X)
    (p : CellBoundary 3) (y : ℂ) (h : S p=g y) (hc : S p∈c.source)
    (u w : EuclideanSpace ℝ (Fin 2)) :
    orientedSpherePlaneCoefficient oX S g p y h u w=
      actualChartOrientationGauge oX c (S p)*
        nativeChartSphereFrameCoefficient c S g p y h u w := by
  rw [native_chart_coefficient_actual_matrix]
  have hd := actualChartMatrix_det_ne_zero c (S p) hc
  rcases hd.lt_or_gt with hn|hp
  · simp [orientedSpherePlaneCoefficient,actualChartOrientationGauge,sign_neg hn]
  · simp [orientedSpherePlaneCoefficient,actualChartOrientationGauge,sign_pos hp]

end Poincare4D.ActualNativeChartGlobalSignBridge
#print axioms Poincare4D.ActualNativeChartGlobalSignBridge.actual_global_coefficient_dictionary
