import IntegerNativeBoundaryCore
import TwoSignNative
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerCommonOrientation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualWholeBoundaryInteger
open ActualGlobalBoundaryTwistInsertion ActualNormalQuotientBundle ActualImmersionNormalFrame ActualWholePatchQuotient
open ActualPrescribedFramingConsumerSpec ActualFramingCoordinateNaturality Bundle
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}




open ActualIntegerNativeQuotientTransition ActualTwistWholeBoundaryIndex ActualIntegerFramingObstruction
open ActualIntegerWholeBoundaryIndex ActualNativePatchBoundaryIndex

open ActualIntegerFrequencyQuotient ActualIntegerFrequencyTwistPatch

/-- All integer modifications use the SAME physical unchanged anchor. The only
comparison input is the genuine all-vector OLD-coordinate matching. -/
def integerCommonOrientationTarget : Prop :=
  ∀ (room : NativeRoom A E W F N B) (τ ε : ℝ) (d : ℤ → ℂ → X)
    (P : ∀ m, ActualIntegerNativeQuotientTransition.PatchDisk room τ ε m (d m))
    (eold : Trivialization ℂ (π ℂ (NormalFiber B.beta ActualWholeWhitneyBoundarySection.complexLens)))
    (en : ∀ m, Trivialization ℂ (π ℂ (NormalFiber (d m) ActualWholeWhitneyBoundarySection.complexLens)))
    (hen : ∀ m, (en m).baseSet=univ) (hlin : ∀ m, (en m).IsLinear ℝ),
    (∀ m (z : ActualWholeWhitneyBoundarySection.complexLens),
      z.val∉relativePatchInterior τ ε → ∀ v : TangentSpace JFour (B.beta z),
      (eold ⟨z,Submodule.Quotient.mk v⟩).2=
      (en m ⟨z,Submodule.Quotient.mk
        (tangentSpaceCast JFour (B.beta z) (d m z) v)⟩).2) →
    ∀ (m n : ℤ) (q q' : rectangle),
      orientationSign (actualTransition (P m) (en m) (hen m) (hlin m) q)=
      orientationSign (actualTransition (P n) (en n) (hen n) (hlin n) q')
#print axioms integerCommonOrientationTarget
end Poincare4D.ActualIntegerCommonOrientation
