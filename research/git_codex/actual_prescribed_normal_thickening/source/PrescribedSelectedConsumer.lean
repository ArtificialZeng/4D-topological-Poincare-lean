import PrescribedThickeningFinal
import PrescribedThickeningConsumer

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualPrescribedNormalThickening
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

open ActualIntegerPrescribedSection ActualGeneralRelativeMatching
open ActualIntegerUniformFitting ActualIntegerNativeRatioTraces
open ActualIntegerNativeQuotientTransition ActualIntegerCommonOrientation
open ActualOriginalDiskIsolation EndpointFlatTwistStrip


open ActualOriginalZeroPrescribedFraming ActualImmersedNormalThickening
open ActualSmoothPrescribedBoundaryGerm

open ActualPrescribedThickeningNextSpec


/-- Fully expanded original SAME selected-zero correction telescope. -/
theorem exact_raw_original_selected_prescribed_thickening :
  ∀ (B : ProtectedGenericDisk W.collar F N)
    (theta : WholeBoundarySection B) (_hlit : LiteralTheta theta)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (Dold : WholeBoundaryIntegerData B e he theta)
    (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ) (m : ℤ)
    (Z : ZeroPrescribedCorrection B theta e he Dold room Ui τ ε m),
    ∃ O : Set ℂ, IsOpen O ∧ ActualWholeWhitneyBoundarySection.complexLens ⊆ O ∧
      ∃ u : ∀ z : ℂ, TangentSpace JFour (Z.disk.beta z),
        ContMDiffOn IPlane JFour.tangent ∞
          (fun z => (⟨Z.disk.beta z, u z⟩ : TangentBundle JFour X)) O ∧
        (∀ z ∈ O, (Submodule.Quotient.mk (u z) : DiskNormalQuotient Z.disk.beta z) ≠ 0) ∧
        ∃ Tn : PrescribedThickening Z.disk.beta ActualWholeWhitneyBoundarySection.complexLens O u,
          ∃ U : Set ℂ, IsOpen U ∧ (∀ p : Frontier, (frontierBase p : ℂ) ∈ U) ∧
            ∃ g : ∀ z : ℂ, TangentSpace JFour (Z.disk.beta z),
              ContMDiffOn IPlane JFour.tangent ∞
                (fun z => (⟨Z.disk.beta z, g z⟩ : TangentBundle JFour X)) U ∧
              (∀ z ∈ U, (Submodule.Quotient.mk (g z) : DiskNormalQuotient Z.disk.beta z) ≠ 0) ∧
              ∃ V : Set ℂ, IsOpen V ∧ (∀ p : Frontier, (frontierBase p : ℂ) ∈ V) ∧
                V ⊆ U ∩ Tn.omega ∧
                (∀ z ∈ V, (Submodule.Quotient.mk (u z) : DiskNormalQuotient Z.disk.beta z) =
                  Submodule.Quotient.mk (g z)) ∧
                ∃ H : ∀ _t : unitInterval, ∀ p : Frontier,
                    DiskNormalQuotient Z.disk.beta (frontierBase p),
                  Continuous (fun q : unitInterval × Frontier =>
                    (⟨frontierBase q.2, H q.1 q.2⟩ : NormalTotal Z.disk.beta ActualWholeWhitneyBoundarySection.complexLens)) ∧
                  (∀ t p, H t p ≠ 0) ∧
                  (∀ p, H 0 p = Submodule.Quotient.mk
                    (transportedPrescribedLift B Z.disk theta p)) ∧
                  (∀ p, H 1 p = Submodule.Quotient.mk (u (frontierBase p))) ∧
                  (∀ p, ActualZeroFramingNextSpec.prescribedAnchor E p → ∀ t,
                    H t p = Submodule.Quotient.mk
                      (transportedPrescribedLift B Z.disk theta p)) :=
  originalSelectedPrescribedThickeningTarget_holds

end Poincare4D.ActualPrescribedNormalThickening
