import ZeroDiskPacketTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualZeroDiskDoublePointPacket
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

theorem zeroDiskDoublePointPacketTarget_holds :
    zeroDiskDoublePointPacketTarget (A:=A) (E:=E) (W:=W) (F:=F) (N:=N) := by
  intro B theta e he Dold room Ui τ ε m Z hledger
  rcases hledger with ⟨hOldOutside,hOutside,hCollision,hPairSet,hGerms,hTrans,hTriples,
    hPairs,hBoundary,hSheet,hAdded,hOther⟩
  have hImages : (doublePointImages Z.disk.beta ActualWholeWhitneyBoundarySection.complexLens).Finite :=
    (hPairs.image Prod.fst).image Z.disk.beta
  obtain ⟨P⟩ := finite_isolated_double_point_packet Z.disk.beta Z.disk.smooth
    ActualWholeWhitneyBoundarySection.complexLens (compact_coordinate_preimage isCompact_lens)
    Z.disk.interior_target hTrans hTriples hPairs
    (actual_pair_swap_involution _ _) hImages
  refine ⟨{
    points := P
    centers_interior := ?_
    centers_outside_inserted_rectangle := ?_
    centers_not_frontier := ?_
    old_pair_set := hPairSet
    pair_coverage := ?_ }⟩
  · intro i
    have hp := OriginalBoundaryCleanWhitneyFilling.boundary_clean_selfPairs_interior
      Z.disk.beta hBoundary i.val.property
    simpa only [OriginalBoundaryCleanWhitneyFilling.coordinate_preimage_interior,
      mem_prod,ActualWholeWhitneyBoundarySection.complexLens] using hp
  · intro i
    exact hOldOutside i.val.val (by rw [←hPairSet];exact i.val.property)
  · intro i
    constructor
    · intro h
      exact i.val.property.2.2.1
        (hBoundary _ h _ i.val.property.2.1 i.val.property.2.2.2)
    · intro h
      exact i.val.property.2.2.1
        (hBoundary _ h _ i.val.property.1 i.val.property.2.2.2.symm).symm
  · intro p hp
    rcases (P.representative_orbits ⟨p,hp⟩).1 with h|h
    · exact ⟨⟨⟨p,hp⟩,h⟩,Or.inl rfl⟩
    · refine ⟨⟨P.mate ⟨p,hp⟩,h⟩,Or.inr ?_⟩
      change p=Prod.swap (P.mate ⟨p,hp⟩).val
      rw [P.mate_swap]
      exact (Prod.swap_swap p).symm

#print axioms zeroDiskDoublePointPacketTarget_holds
end Poincare4D.ActualZeroDiskDoublePointPacket
