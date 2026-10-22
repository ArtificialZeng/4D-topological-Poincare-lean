import IntegerSmoothGermRawConsumer
import ZeroPrescribedMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualIntegerSmoothPrescribedBoundaryGerm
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

open ActualIntegerSmoothGermNextSpec ActualSmoothPrescribedBoundaryGerm
open ActualMiddleGermNextSpec ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle
set_option linter.style.haveILetI false

open ActualOriginalZeroPrescribedFraming

/-- Actual root output is consumed with its SAME corrected disk, literal
prescribed section and arbitrary supplied real-linear coordinates. No zero
extension or winding theorem is reproved here. -/
theorem zero_prescribed_correction_smooth_germ
    (B : ProtectedGenericDisk W.collar F N) (theta : WholeBoundarySection B)
    (hlit : LiteralTheta theta) (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (Dold : WholeBoundaryIntegerData B e he theta)
    (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ) (m : ℤ)
    (Z : ZeroPrescribedCorrection B theta e he Dold room Ui τ ε m) :
∃ Ω : Set ℂ, IsOpen Ω ∧ (∀ p : Frontier, (frontierBase p : ℂ) ∈ Ω) ∧
      ∃ u : ∀ z : ℂ, TangentSpace JFour (Z.disk.beta z),
        ContMDiffOn IPlane JFour.tangent ∞
          (fun z => (⟨Z.disk.beta z, u z⟩ : TangentBundle JFour X)) Ω ∧
        (∀ z ∈ Ω,
          (Submodule.Quotient.mk (u z) : DiskNormalQuotient Z.disk.beta z) ≠ 0) ∧
        ∃ H : ∀ _t : unitInterval, ∀ p : Frontier,
            DiskNormalQuotient Z.disk.beta (frontierBase p),
          Continuous (fun q : unitInterval × Frontier =>
            (⟨frontierBase q.2, H q.1 q.2⟩ : NormalTotal Z.disk.beta complexLens)) ∧
          (∀ t p, H t p ≠ 0) ∧
          (∀ p, H 0 p = Submodule.Quotient.mk
            (transportedPrescribedLift B Z.disk theta p)) ∧
          (∀ p, H 1 p = Submodule.Quotient.mk (u (frontierBase p))) ∧
          (∀ p, prescribedAnchor E p → ∀ t,
            H t p = Submodule.Quotient.mk
              (transportedPrescribedLift B Z.disk theta p)) := by
  exact integerSmoothPrescribedBoundaryGermTarget_holds B Z.disk theta hlit room Ui τ ε Z.eta m
    Z.V Z.domain Z.Vg Z.fitting Z.insertion Z.same_map e he Z.integer

/-- End-to-end original-input consumer: the accepted root producer internally
chooses the correction; this proof supplies its actual smooth anchored germ. -/
theorem original_zero_prescribed_smooth_germ_consumer
    (B : ProtectedGenericDisk W.collar F N) (theta : WholeBoundarySection B)
    (hlit : LiteralTheta theta) (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (Dold : WholeBoundaryIntegerData B e he theta) (U : Set X)
    (hU : IsOpen U) (hc : A.arcs.leftExtension (1/2)∈U) :
    ∃ (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ) (m : ℤ),
      ∃ Z : ZeroPrescribedCorrection B theta e he Dold room Ui τ ε m,
∃ Ω : Set ℂ, IsOpen Ω ∧ (∀ p : Frontier, (frontierBase p : ℂ) ∈ Ω) ∧
      ∃ u : ∀ z : ℂ, TangentSpace JFour (Z.disk.beta z),
        ContMDiffOn IPlane JFour.tangent ∞
          (fun z => (⟨Z.disk.beta z, u z⟩ : TangentBundle JFour X)) Ω ∧
        (∀ z ∈ Ω,
          (Submodule.Quotient.mk (u z) : DiskNormalQuotient Z.disk.beta z) ≠ 0) ∧
        ∃ H : ∀ _t : unitInterval, ∀ p : Frontier,
            DiskNormalQuotient Z.disk.beta (frontierBase p),
          Continuous (fun q : unitInterval × Frontier =>
            (⟨frontierBase q.2, H q.1 q.2⟩ : NormalTotal Z.disk.beta complexLens)) ∧
          (∀ t p, H t p ≠ 0) ∧
          (∀ p, H 0 p = Submodule.Quotient.mk
            (transportedPrescribedLift B Z.disk theta p)) ∧
          (∀ p, H 1 p = Submodule.Quotient.mk (u (frontierBase p))) ∧
          (∀ p, prescribedAnchor E p → ∀ t,
            H t p = Submodule.Quotient.mk
              (transportedPrescribedLift B Z.disk theta p)) := by
  obtain ⟨room,Ui,τ,ε,_hcenter,_hread,_hUi,_hp,_hsub,_hdis,_h0,_h1,_ht,_hder,_heps,_hall,m,⟨Z⟩⟩ :=
    originalZeroPrescribedFramingTarget_holds X r s O T Q S a b A γL γR E W F N B theta hlit e he Dold U hU hc
  exact ⟨room,Ui,τ,ε,m,Z,zero_prescribed_correction_smooth_germ B theta hlit e he Dold room Ui τ ε m Z⟩

end Poincare4D.ActualIntegerSmoothPrescribedBoundaryGerm
