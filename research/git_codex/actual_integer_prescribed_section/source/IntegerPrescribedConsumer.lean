import IntegerPrescribedMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualIntegerPrescribedSection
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

theorem integer_prescribed_section_expanded_raw_consumer :
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B), LiteralTheta theta →
  ∀ (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane),
    multiFittingLaws room U τ ε m V →
    multiInsertionLaws room U τ ε η m V D Vg →
    B'.beta = multiReplacement room τ ε η D m →
    Nonempty (IntegerPrescribedData B B' theta) := by
  exact integerPrescribedSectionTarget_holds

theorem integer_replacement_section_expanded_raw_consumer :
  ∀ (B : ProtectedGenericDisk W.collar F N)
    (theta : WholeBoundarySection B), LiteralTheta theta →
  ∀ (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane),
    multiFittingLaws room U τ ε m V →
    multiInsertionLaws room U τ ε η m V D Vg →
    ∃ B' : InsertedDisk (X:=X),
      B'.beta = multiReplacement room τ ε η D m ∧
      Nonempty (IntegerPrescribedData B B' theta) := by
  exact integerReplacementSectionTarget_holds

theorem integerInsertedSigma_value {B : ProtectedGenericDisk W.collar F N}
    {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
    (P : IntegerPrescribedData B B' theta) (e : Lens ≃ₜ ClosedDisk)
    (he : BoundaryComparison e) (u : Circle) :
    (integerInsertedSigma P e he).value u=
      Submodule.Quotient.mk (transportedPrescribedLift B B' theta (circleFrontier e he u)) := rfl

#print axioms integer_prescribed_section_expanded_raw_consumer
#print axioms integer_replacement_section_expanded_raw_consumer
#print axioms integerInsertedSigma_value
end Poincare4D.ActualIntegerPrescribedSection
