import CornerAnchorCoefficients
import ActualContinuousExtension

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualMiddleGermNextSpec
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


open ActualPrescribedFramingConsumerSpec

open ActualZeroFramingNextSpec ActualSmoothPrescribedBoundaryGerm
open ActualSmoothNormalTrivialization

/-- SAME physical polynomial source curve; no smoothness of disk comparison e. -/
def edgeSource (side : Bool) (t : ℝ) : ℂ :=
  planeCoordinates.symm (if side then (t,t*(1-t)) else (t,0))

/-- Literal reading of the genuine middle native vector in the GIVEN moving
normal coordinates. No off-edge smooth native transport is asserted. -/
def middleCurveCoefficient (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (C : SmoothNormalCoordinateData d hd complexLens)
    (sign : ℝ) (side : Bool) (t : ℝ) : ℂ :=
  originalCoefficient C
    (fun z => tangentSpaceCast JFour (edgeBase E side t) (d z)
      (middleNative E sign side t)) (edgeSource side t)

/-- ONLY the scalar curve coefficient is extended in the source transverse direction. -/
def middleStripCoefficient (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (C : SmoothNormalCoordinateData d hd complexLens)
    (sign : ℝ) (side : Bool) (z : ℂ) : ℂ :=
  middleCurveCoefficient E d hd C sign side (planeCoordinates z).1

/-- First missing producer: actual curve smoothness in SAME given D' and exact
physical-middle prescribed values, with no successful curve/germ input. -/
def middleCurveCoefficientTarget : Prop :=
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he)),
    ∀ side : Bool,
      ContMDiffOn 𝓘(ℝ,ℝ) IPlane ∞
        (middleCurveCoefficient E B'.beta B'.smooth D'.coordinates theta.sign side)
        (Ioo (0:ℝ) 1) ∧
      ∀ t : unitInterval, endpointRoom E ≤ (t:ℝ) → (t:ℝ) ≤ 1-endpointRoom E →
        middleCurveCoefficient E B'.beta B'.smooth D'.coordinates theta.sign side t =
          prescribedCoefficient G D' (physicalEdge side t)

/-- Real ambient scalar strips, no fabricated off-edge native vector field. -/
def middleScalarStripTarget : Prop :=
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he)),
    ∀ side : Bool, ∃ O : Set ℂ, IsOpen O ∧
      (∀ t : unitInterval, endpointRoom E ≤ (t:ℝ) → (t:ℝ) ≤ 1-endpointRoom E →
        edgeSource side t ∈ O) ∧
      ContMDiffOn IPlane IPlane ∞
        (middleStripCoefficient E B'.beta B'.smooth D'.coordinates theta.sign side) O ∧
      ∀ t : unitInterval, endpointRoom E ≤ (t:ℝ) → (t:ℝ) ≤ 1-endpointRoom E →
        middleStripCoefficient E B'.beta B'.smooth D'.coordinates theta.sign side
          (frontierBase (physicalEdge side t)) =
            prescribedCoefficient G D' (physicalEdge side t)

/-- Exact missing input to existing relative approximation, PRODUCED from
original geometry and the SAME D', not accepted as a success premise. -/
def allAnchorCoefficientGermTarget : Prop :=
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he)),
    ∃ O : Set ℂ, IsOpen O ∧
      (∀ p : Frontier, prescribedAnchor E p → (frontierBase p : ℂ) ∈ O) ∧
      ∃ g : ℂ→ℂ, ContMDiffOn IPlane IPlane ∞ g O ∧
        ∀ p : Frontier, prescribedAnchor E p →
          g (frontierBase p) = prescribedCoefficient G D' p

end Poincare4D.ActualMiddleGermNextSpec
