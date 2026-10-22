import IntegerBoundaryClassGeometry
import ZeroPrescribedTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualIntegerBoundaryClass
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ActualImmersionSelfPairs ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualNativeTwistRoom ActualNativeTwistFitting
open ActualFramingCoordinateNaturality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}


variable {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}


open ActualPrescribedFramingConsumerSpec ActualIntegerGlobalInsertionSpec

open ActualIntegerFrequencyTwistPatch ActualIntegerFrequencyQuotient
open ActualGlobalBoundaryTwistInsertion ClosedBoundaryTwistPatch ActualBoundaryTwistStrip EndpointFlatTwistStrip

variable {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}


open ActualIntegerPrescribedSection

theorem integerOriginalBoundaryClass_raw_consumer :
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B), LiteralTheta theta →
    ∀ (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ) (m : ℤ)
      (V D Vg : Set ActualBoundaryTwistStrip.Plane),
      multiFittingLaws room U τ ε m V → multiInsertionLaws room U τ ε η m V D Vg →
      B'.beta = multiReplacement room τ ε η D m →
      OriginalGeometricBoundaryClass B B' theta ∧
      ∀ (P : IntegerPrescribedData B B' theta) (e : Lens ≃ₜ ClosedDisk)
        (he : BoundaryComparison e) (w : Circle),
        (integerInsertedSigma P e he).value w =
          Submodule.Quotient.mk (originalCurveAtDisk (E:=E) B' theta.sign (circleFrontier e he w))
 :=
  integerOriginalBoundaryClassTarget_holds (X:=X) (E:=E) (W:=W) (F:=F) (N:=N)

/-- The actual zero-selected correction uses this same geometric boundary
class; no replacement of disk, frequency, old theta or circle marking occurs. -/
theorem original_zero_boundary_class (B : ProtectedGenericDisk W.collar F N)
    (theta : WholeBoundarySection B) (hlit : LiteralTheta theta)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (Dold : WholeBoundaryIntegerData B e he theta)
    (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ) (m : ℤ)
    (Z : ActualOriginalZeroPrescribedFraming.ZeroPrescribedCorrection B theta e he Dold room Ui τ ε m) :
    OriginalGeometricBoundaryClass B Z.disk theta ∧
    ∀ w : Circle, (integerInsertedSigma Z.prescribed e he).value w =
      Submodule.Quotient.mk (originalCurveAtDisk (E:=E) Z.disk theta.sign (circleFrontier e he w)) := by
  have h := integerOriginalBoundaryClassTarget_holds B Z.disk theta hlit room Ui τ ε Z.eta m
    Z.V Z.domain Z.Vg Z.fitting Z.insertion Z.same_map
  exact ⟨h.1, h.2 Z.prescribed e he⟩

#print axioms integerOriginalBoundaryClass_raw_consumer
#print axioms original_zero_boundary_class
end Poincare4D.ActualIntegerBoundaryClass
