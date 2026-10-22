import IntegerPrescribedMain
import SmoothPrescribedGermTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualIntegerSmoothGermNextSpec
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

open ActualIntegerPrescribedSection ActualZeroFramingNextSpec

/-- The prescribed section is actually produced, not an assumed smooth germ. -/
theorem producedSection (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (hlit : LiteralTheta theta)
    (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane)
    (hf : multiFittingLaws room U τ ε m V)
    (hil : multiInsertionLaws room U τ ε η m V D Vg)
    (hbeta : B'.beta=multiReplacement room τ ε η D m) : IntegerPrescribedData B B' theta :=
  Classical.choice (integerPrescribedSectionTarget_holds
    B B' theta hlit room U τ ε η m V D Vg hf hil hbeta)

/-- Frozen ORIGINAL all-integer native smooth-germ producer. No Bool geometry,
assumed smooth germ, winding zero, extension, matching or successful homotopy input. -/
def integerSmoothPrescribedBoundaryGermTarget : Prop :=
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (hlit : LiteralTheta theta)
    (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane)
    (hf : multiFittingLaws room U τ ε m V)
    (hil : multiInsertionLaws room U τ ε η m V D Vg)
    (hbeta : B'.beta=multiReplacement room τ ε η D m)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e),
    let P := producedSection B B' theta hlit room U τ ε η m V D Vg hf hil hbeta
    ∀ _D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (integerInsertedSigma P e he),
    ∃ Ω : Set ℂ, IsOpen Ω ∧ (∀ p : Frontier, (frontierBase p : ℂ) ∈ Ω) ∧
      ∃ u : ∀ z : ℂ, TangentSpace JFour (B'.beta z),
        ContMDiffOn IPlane JFour.tangent ∞
          (fun z => (⟨B'.beta z, u z⟩ : TangentBundle JFour X)) Ω ∧
        (∀ z ∈ Ω,
          (Submodule.Quotient.mk (u z) : DiskNormalQuotient B'.beta z) ≠ 0) ∧
        ∃ H : ∀ _t : unitInterval, ∀ p : Frontier,
            DiskNormalQuotient B'.beta (frontierBase p),
          Continuous (fun q : unitInterval × Frontier =>
            (⟨frontierBase q.2, H q.1 q.2⟩ : NormalTotal B'.beta complexLens)) ∧
          (∀ t p, H t p ≠ 0) ∧
          (∀ p, H 0 p = Submodule.Quotient.mk
            (transportedPrescribedLift B B' theta p)) ∧
          (∀ p, H 1 p = Submodule.Quotient.mk (u (frontierBase p))) ∧
          (∀ p, prescribedAnchor E p → ∀ t,
            H t p = Submodule.Quotient.mk
              (transportedPrescribedLift B B' theta p))


#print axioms producedSection
#print axioms integerSmoothPrescribedBoundaryGermTarget
end Poincare4D.ActualIntegerSmoothGermNextSpec
