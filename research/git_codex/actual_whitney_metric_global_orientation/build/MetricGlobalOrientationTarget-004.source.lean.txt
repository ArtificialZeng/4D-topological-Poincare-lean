import LegacyEndpointSignTransportCompat
import NativeMeetingEndpointCriterion
import NativeEndpointOrientationRawConsumer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualWhitneyMetricGlobalOrientation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ManifoldRelativeImmersion TransverseSphereIntersections ActualIntersectionSign ActualSheetCoefficients
open ActualWhitneyMeetingEndpointSignComparison
open ActualNativeOrientationNextSpec ActualNativeEndpointOrientation
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- Actual metric-source frame on the SECOND original curve, retaining source transport. -/
def rightSourceFrame (_E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : E2 →L[ℝ] E2 :=
  (chartTangentEquiv 𝓘(ℝ,E2) (sourceSphere (γR t))).toContinuousLinearMap.comp
    ((mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) cellSphereDiffeomorph (γR t)).comp
    ((((ContinuousLinearMap.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γR t 1))+
      ((ContinuousLinearMap.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight
        (CanonicalSphereArcNormal.canonicalNativeNormal γR t))).comp
      (euclideanCoordinates2 : E2 →L[ℝ] R2)))

def rightSourceMatrix (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : SourceMatrix :=
  sourceJacobianMatrix (rightSourceFrame E t)

omit [T2Space X] in
/-- Actual physical endpoint equality, already supplied by the original geometry. -/
theorem endpointMeeting (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (ht : t=0 ∨ t=1) : normalSlice O T a (γL t)=normalSlice Q S b (γR t) :=
  (ActualEndpointIntersectionCoefficients.originalEndpointIntersectionTarget_holds A γL γR E t ht).1

/-- Globally oriented actual chart coefficient with BOTH original outward source frames. -/
def globalMetricCoefficient (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) (ht : t=0 ∨ t=1) : ℤ :=
  nativeOrientationCorrection oX (A.arcs.leftExtension t) *
    actualMeetingCoefficient E t (γR t) (endpointMeeting E t ht) *
    integerSign (sourceArcMatrix E t).det * integerSign (rightSourceMatrix E t).det

/-- Explicit metric-coordinate correction along the actual SECOND tube. Its
endpoint equality is output, not silently assumed from invertibility. -/
def globalMetricCorrection (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : ℤ :=
  nativeOrientationCorrection oX (A.arcs.leftExtension t) *
    integerSign (normalBallMatrix b).det * integerSign (tubeAmbientMatrix Q S b (γR t)).det *
    integerSign (rightSourceMatrix E t).det

/-- Exact real-convention comparison and common genuine orientation conversion.
No opposite geometric coefficient, vanishing sum, success frame or compatibility input. -/
def metricGlobalOrientationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (_W : OpenWholeCollar O T Q S a b E),
    globalMetricCorrection oX E 0=globalMetricCorrection oX E 1 ∧
    (globalMetricCorrection oX E 0=1 ∨ globalMetricCorrection oX E 0= -1) ∧
    (∀ (t : ℝ) (ht : t=0 ∨ t=1),
      (rightSourceMatrix E t).det≠0 ∧
      globalMetricCoefficient oX E t ht=orientedEndpointCoefficient oX E t ∧
      globalMetricCorrection oX E t=correctedEndpointFactor oX E t ∧
      globalMetricCorrection oX E 0 * globalMetricCoefficient oX E t ht=
        integerSign (ActualWholeWhitneyBoundarySection.forwardNormalDeterminant E t)) ∧
    (ActualWholeWhitneyBoundarySection.EndpointCompatibility E ↔
      globalMetricCoefficient oX E 0 (Or.inl rfl)+globalMetricCoefficient oX E 1 (Or.inr rfl)=0)

end Poincare4D.ActualWhitneyMetricGlobalOrientation
#print axioms Poincare4D.ActualWhitneyMetricGlobalOrientation.metricGlobalOrientationTarget
