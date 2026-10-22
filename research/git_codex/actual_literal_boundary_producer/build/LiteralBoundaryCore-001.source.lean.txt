import LiteralBoundaryTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualLiteralBoundaryProducer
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


open ActualOriginalPrescribedThickeningAssembly

/-- Construct the literal original lift, retaining its exact formula in the witness. -/
theorem literalBoundaryProducerTarget_holds : literalBoundaryProducerTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B e he hcompat
  obtain ⟨ε,hε,hne⟩ := actual_edge_curves_nonzero B hcompat
  let theta : WholeBoundarySection B := {
    sign := ε
    sign_unit := hε
    lift := actualFrontierLift B ε
    native_continuous := actualFrontierLift_continuous B ε
    quotient_continuous := native_frontier_quotient_continuous B.beta _
      (actualFrontierLift_continuous B ε)
    nonzero := actualFrontierLift_nonzero B ε hne
    lower_middle := by
      intro t ht0 ht1
      unfold actualFrontierLift
      rw [frontierNativeCurve_lower,edgeCurve_middle E ε false t ht0 ht1]
      rfl
    upper_middle := by
      intro t ht0 ht1
      unfold actualFrontierLift
      rw [frontierNativeCurve_upper,edgeCurve_middle E ε true t ht0 ht1]
      rfl
  }
  refine ⟨theta, ?_, ?_⟩
  · intro p
    rfl
  · exact wholeBoundaryIntegerTarget_holds X r s O T Q S a b A γL γR E W F N B e he theta

/-- The original zero/thickening assembly now has neither theta nor Dold as inputs. -/
theorem originalCompatiblePrescribedAssemblyTarget_holds :
    originalCompatiblePrescribedAssemblyTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B hcompat e he
    f g mate sign P Dfamily hfamily p hleft hright hg U hU hmid
  obtain ⟨theta,hlit,⟨Dold⟩⟩ :=
    literalBoundaryProducerTarget_holds X r s O T Q S a b A γL γR E W F N B e he hcompat
  exact ⟨theta,hlit,Dold,
    originalPrescribedThickeningAssemblyTarget_holds X r s O T Q S a b A γL γR E W F N
      B theta hlit e he Dold f g mate sign P Dfamily hfamily p hleft hright hg U hU hmid⟩

end Poincare4D.ActualLiteralBoundaryProducer
#print axioms Poincare4D.ActualLiteralBoundaryProducer.literalBoundaryProducerTarget_holds
#print axioms Poincare4D.ActualLiteralBoundaryProducer.originalCompatiblePrescribedAssemblyTarget_holds
