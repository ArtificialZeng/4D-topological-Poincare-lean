import IntegerPrescribedConsumer
import WholeCanonical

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

/-- The fixed ORIGINAL sheet/arc/corner curve, based at the actual new disk.
This does not choose a vector from the new disk's free normal frame. -/
def originalCurveAtDisk (B' : InsertedDisk (X:=X)) (sg : ℝ) (p : Frontier) :
    TangentSpace JFour (B'.beta (frontierBase p)) :=
  tangentSpaceCast JFour (frontierNativeCurve E sg p).proj
    (B'.beta (frontierBase p)) (frontierNativeCurve E sg p).2

/-- Literal source-faithful boundary marking of the changed disk. The same curve
includes every original corner blend; the displayed middle and vertex formulas
make the sheet and corner provenance explicit. No old normal-only collar is imposed. -/
structure OriginalGeometricBoundaryClass (B : ProtectedGenericDisk W.collar F N)
    (B' : InsertedDisk (X:=X)) (theta : WholeBoundarySection B) : Prop where
  native : ∀ p : Frontier,
    transportedPrescribedLift B B' theta p = originalCurveAtDisk (E:=E) B' theta.sign p
  total : ∀ p : Frontier,
    (⟨B'.beta (frontierBase p), transportedPrescribedLift B B' theta p⟩ : TangentBundle JFour X) =
      frontierNativeCurve E theta.sign p
  lower_middle : ∀ t : unitInterval, endpointRoom E ≤ (t:ℝ) → (t:ℝ) ≤ 1-endpointRoom E →
    transportedPrescribedLift B B' theta (lowerFrontier t) =
      tangentSpaceCast JFour (normalSlice O T a (γL t))
        (B'.beta (frontierBase (lowerFrontier t)))
        (theta.sign • lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t)
  upper_middle : ∀ t : unitInterval, endpointRoom E ≤ (t:ℝ) → (t:ℝ) ≤ 1-endpointRoom E →
    transportedPrescribedLift B B' theta (upperFrontier t) =
      tangentSpaceCast JFour (normalSlice Q S b (γR t))
        (B'.beta (frontierBase (upperFrontier t)))
        (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t)))
  zero_corner : ∀ side : Bool,
    transportedPrescribedLift B B' theta (if side then upperFrontier 0 else lowerFrontier 0) =
      tangentSpaceCast JFour (E.edges.F.C₀.map (cornerAxis side (cornerOrigin E)))
        (B'.beta (frontierBase (if side then upperFrontier 0 else lowerFrontier 0)))
        (zeroCornerNative E side (cornerOrigin E))
  one_corner : ∀ side : Bool,
    transportedPrescribedLift B B' theta (if side then upperFrontier 1 else lowerFrontier 1) =
      tangentSpaceCast JFour (E.edges.F.C₁.map (cornerAxis side (cornerOrigin E)))
        (B'.beta (frontierBase (if side then upperFrontier 1 else lowerFrontier 1)))
        (oneCornerNative E side (cornerOrigin E))
  zero_germ : B'.beta =ᶠ[𝓝 (planeCoordinates.symm (0,0))] B.beta
  one_germ : B'.beta =ᶠ[𝓝 (planeCoordinates.symm (1,0))] B.beta

/-- Actual integer source data imply the exact original geometric prescription.
No fresh canonical section, successful class agreement, normal frame or homotopy
is supplied. A separate existing producer establishes quotient nonzero/continuity. -/
def integerOriginalBoundaryClassTarget : Prop :=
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

#print axioms integerOriginalBoundaryClassTarget
end Poincare4D.ActualIntegerBoundaryClass
