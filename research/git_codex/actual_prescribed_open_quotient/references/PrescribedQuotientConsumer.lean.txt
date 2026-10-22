import PrescribedQuotientTarget
import PrescribedCollisionZeroConsumer

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualPrescribedQuotientNextSpec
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

/-- Conditional consumer of ONLY the new quotient target: it constructs the
actual original packet from the genuine SAME-Z ledger and retains its exact Tn.
This proves the original-data adapter, NOT the unfinished quotient producer. -/
theorem same_zero_disk_open_quotient_of_target
    (hquotient : sameHPrescribedOpenQuotientTarget)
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
        IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ Tn.H (OpenParameters Ω r) ∧
        (∀ p q : OpenParameters Ω r,
          (nonlinearPlumbingSetoid Tn Pkt.points J Ω r).r p q ↔ Tn.H p.val=Tn.H q.val) ∧
        IsOpen (Tn.H '' OpenParameters Ω r) ∧
        Z.disk.beta '' ActualWholeWhitneyBoundarySection.complexLens ⊆ Tn.H '' OpenParameters Ω r ∧
        ∃ E : NonlinearPlumbingQuotient Tn Pkt.points J Ω r ≃ₜ (Tn.H '' OpenParameters Ω r),
          (∀ p : OpenParameters Ω r,(E (Quotient.mk _ p)).val=Tn.H p.val) ∧
          (∀ y : Tn.H '' OpenParameters Ω r,∀ p : OpenParameters Ω r,
            Tn.H p.val=y.val → E.symm y=Quotient.mk _ p) ∧
          (∀ p : OpenParameters Ω r,p.val.2=0 → (E (Quotient.mk _ p)).val=Z.disk.beta p.val.1) ∧
          (∀ p q : OpenParameters Ω r,p.val.1∈frontier ActualWholeWhitneyBoundarySection.complexLens →
            (Quotient.mk (nonlinearPlumbingSetoid Tn Pkt.points J Ω r) p=Quotient.mk _ q ↔ p=q)) := by
  obtain ⟨Pkt⟩ := zeroDiskDoublePointPacketTarget_holds B theta e he Dold room Ui τ ε m Z hledger
  exact ⟨Pkt,hquotient X Z.disk.beta Z.disk.smooth
    ActualWholeWhitneyBoundarySection.complexLens (compact_coordinate_preimage isCompact_lens)
    Z.disk.interior_target U0 v hv Tn Pkt.points Pkt.centers_interior⟩

end Poincare4D.ActualPrescribedQuotientNextSpec
#print axioms Poincare4D.ActualPrescribedQuotientNextSpec.same_zero_disk_open_quotient_of_target
