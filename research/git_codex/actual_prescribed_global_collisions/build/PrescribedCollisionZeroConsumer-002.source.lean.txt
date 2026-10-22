import PrescribedGlobalCollisionRawConsumer
import ZeroDiskPacketCore

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualPrescribedGlobalCollisions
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


open ActualOriginalZeroPrescribedFraming ActualIntegerPostInsertionLedger ActualIntegerLedgerNextSpec
open ActualIntegerWholeCollar ActualGlobalBoundaryTwistInsertion
open CleanSphereArcs SmoothDisjointSphereArcs SmoothSignedWhitneyBoundaries SignedWhitneyFillings


open ActualZeroCorrectionLedger ActualPrescribedThickeningNextSpec ActualPrescribedNormalThickening ActualIntegerBoundaryClass

open OriginalRawGenericWhitneyFilling ActualFiniteTripleExclusion ActualOriginalPrescribedThickeningAssembly

open ActualZeroDiskDoublePointPacket ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing
open ActualPrescribedGlobalCollisionNextSpec ActualDoublePointNormalForm ActualFinitePlumbingRooms

/-- Literal SAME-Z consumer. The actual packet is produced from the genuine
integer ledger; the supplied prescribed vector and Tn.H stay exactly fixed.
No successful packet/normalization/global classification is a new premise. -/
theorem same_zero_disk_global_collisions_consumer
    (B : ProtectedGenericDisk W.collar F N) (theta : WholeBoundarySection B)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (Dold : WholeBoundaryIntegerData B e he theta)
    (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ) (m : ℤ)
    (Z : ZeroPrescribedCorrection B theta e he Dold room Ui τ ε m)
    (hledger : integerPostInsertionLedger room τ ε m Z.disk.beta)
    (U0 : Set ℂ) (v : ∀ z:ℂ,TangentSpace JFour (Z.disk.beta z))
    (hv : ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨Z.disk.beta z,v z⟩ : TangentBundle JFour X)) U0)
    (Tn : PrescribedThickening Z.disk.beta ActualWholeWhitneyBoundarySection.complexLens U0 v) :
    ∃ Pkt : ZeroDiskPacketData B theta e he Dold room Ui τ ε m Z,
∃ δ ρ : ℝ,0<δ ∧ 0<ρ ∧ ρ<Tn.radius ∧
      (∀ i:Pkt.points.representatives,sourceClosedBall i.val.val.1 δ⊆interior ActualWholeWhitneyBoundarySection.complexLens ∧
        sourceClosedBall i.val.val.2 δ⊆interior ActualWholeWhitneyBoundarySection.complexLens) ∧
      ∃ J : ∀ i:Pkt.points.representatives,SameHPairNormalization Tn Pkt.points i δ ρ,
      ∃ Ω:Set ℂ,IsOpen Ω ∧ ActualWholeWhitneyBoundarySection.complexLens⊆Ω ∧ Ω⊆Tn.omega ∧
      ∃ r:ℝ,0<r ∧ r<ρ ∧
        ∀ p∈Ω ×ˢ ball (0:ℂ) r,∀ q∈Ω ×ˢ ball (0:ℂ) r,
          (Tn.H p=Tn.H q ↔ p=q ∨
            prescribedPlumbingStep Tn Pkt.points J p q ∨ prescribedPlumbingStep Tn Pkt.points J q p) := by
  obtain ⟨Pkt⟩ := zeroDiskDoublePointPacketTarget_holds B theta e he Dold room Ui τ ε m Z hledger
  exact ⟨Pkt,sameHPrescribedGlobalCollisionTarget_holds X Z.disk.beta Z.disk.smooth
    ActualWholeWhitneyBoundarySection.complexLens (compact_coordinate_preimage isCompact_lens)
    Z.disk.interior_target U0 v hv Tn Pkt.points Pkt.centers_interior⟩

end Poincare4D.ActualPrescribedGlobalCollisions
