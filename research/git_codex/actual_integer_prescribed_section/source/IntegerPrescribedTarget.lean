import IntegerGlobalFinal
import IntegerNativeMain
import GeometryBottom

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

/-- Output only: exact transported OLD prescribed class on the SAME actual disk. -/
structure IntegerPrescribedData (B : ProtectedGenericDisk W.collar F N)
    (B' : InsertedDisk (X:=X)) (theta : WholeBoundarySection B) where
  whole_nonzero : ∀ p : Frontier,
    (Submodule.Quotient.mk (transportedPrescribedLift B B' theta p) :
      DiskNormalQuotient B'.beta (frontierBase p)) ≠ 0
  whole_continuous : Continuous (fun p : Frontier =>
    (⟨frontierBase p,Submodule.Quotient.mk (transportedPrescribedLift B B' theta p)⟩ :
      NormalTotal B'.beta complexLens))

/-- The literal resulting circle section; no favorable replacement sigma is chosen. -/
def integerInsertedSigma {B : ProtectedGenericDisk W.collar F N}
    {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
    (P : IntegerPrescribedData B B' theta)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e) :
    ActualBoundarySection B'.beta complexLens (sameSourceDiskHomeo e) where
  value u := Submodule.Quotient.mk
    (transportedPrescribedLift B B' theta (circleFrontier e he u))
  continuous_value := by
    convert P.whole_continuous.comp (circleFrontier_continuous e he) using 1
    rfl
  nonzero u := P.whole_nonzero (circleFrontier e he u)

/-- Strong geometric producer for ANY SAME actual replacement disk presentation.
No quotient nonzero/continuity, winding, matching or ledger success is an input. -/
def integerPrescribedSectionTarget : Prop :=
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B), LiteralTheta theta →
  ∀ (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane),
    multiFittingLaws room U τ ε m V →
    multiInsertionLaws room U τ ε η m V D Vg →
    B'.beta = multiReplacement room τ ε η D m →
    Nonempty (IntegerPrescribedData B B' theta)

/-- Actual raw insertion outputs alone produce the changed disk AND its section. -/
def integerReplacementSectionTarget : Prop :=
  ∀ (B : ProtectedGenericDisk W.collar F N)
    (theta : WholeBoundarySection B), LiteralTheta theta →
  ∀ (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane),
    multiFittingLaws room U τ ε m V →
    multiInsertionLaws room U τ ε η m V D Vg →
    ∃ B' : InsertedDisk (X:=X),
      B'.beta = multiReplacement room τ ε η D m ∧
      Nonempty (IntegerPrescribedData B B' theta)

end Poincare4D.ActualIntegerPrescribedSection
