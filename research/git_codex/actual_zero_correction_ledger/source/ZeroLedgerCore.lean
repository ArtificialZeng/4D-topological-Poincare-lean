import ZeroLedgerTarget
import IntegerLedgerAssembly
import IntegerWholeCollarMain
import IntegerPrescribedMain
import GeneralRelativeMatchingMain
import IntegerCommonOrientationCore
import IntegerTraceTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualZeroCorrectionLedger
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


open ActualTwistIncidenceLedger ActualGlobalPostInsertionLedger ActualPostInsertionSelfpairSpec
open ActualTwistInsertionDispatch ActualNativeSheetCrossing ActualSheetCrossingTransversalitySpec

/-- All geometry and zero data belong to the SAME chosen replacement, not two independently chosen insertions. -/
theorem originalZeroLedgerTarget_holds : originalZeroLedgerTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B theta hlit e he Dold
    f g mate sign P Dfamily hG p hleft hright hgSphere U hU hc
  have hnot : A.arcs.leftExtension (1/2)∉range (normalSlice Q S b) :=
    retainedSignedMidpointTarget_holds X r s O T Q S a b A f g mate sign P Dfamily
      hG p hleft hright hgSphere
  let Ukeep : Set X := U ∩ (range (normalSlice Q S b))ᶜ
  have hkeep : IsOpen Ukeep := hU.inter (other_sheet_closed g hgSphere).isOpen_compl
  have hmid : A.arcs.leftExtension (1/2)∈Ukeep := ⟨hc,hnot⟩
  obtain ⟨room,Ui,τ,ε,hcenter,hread,hUi,hp,hsub,hdis,h0,h1,ht,hder,heps,hall,m,⟨Z⟩⟩ :=
    originalZeroPrescribedFramingTarget_holds X r s O T Q S a b A γL γR E W F N
      B theta hlit e he Dold Ukeep hkeep hmid
  have hOther : Disjoint Ui (range (normalSlice Q S b)) :=
    Set.disjoint_left.mpr (fun _ hx hy=>(hsub hx).2 hy)
  have hledger : integerPostInsertionLedger room τ ε m Z.disk.beta := by
    rw [Z.same_map]
    exact integerPostInsertionLedger_holds room m Z.fitting Z.insertion hdis hOther
  have hcross : NativeIntegerOriginalSheetCrossings room τ ε m Z.disk.beta := by
    rw [Z.same_map]
    exact nativeIntegerSheetCrossingTarget_holds room Ui τ ε Z.eta m
      Z.V Z.domain Z.Vg Z.fitting Z.insertion
  have hclean : ∀ z∈planeCoordinates ⁻¹' frontier lens,
      ∀ y∈ActualWholeWhitneyBoundarySection.complexLens,Z.disk.beta z=Z.disk.beta y → z=y := by
    rcases hledger with ⟨_,_,_,_,_,_,_,_,hclean,_⟩
    exact hclean
  have hinj : InjOn Z.disk.beta (planeCoordinates ⁻¹' frontier lens) := by
    intro z hz y hy heq
    exact hclean z hz y (ActualCollarImmersionBridge.isCompact_lens.isClosed.frontier_subset hy) heq
  obtain ⟨C,hC,hi,hcorner0,hcorner1⟩ :=
    integerWholeCollarTarget_holds room Ui τ ε Z.eta m Z.V Z.domain Z.Vg Z.fitting Z.insertion
  have hC' : C.map=(fun z=>Z.disk.beta (planeCoordinates.symm z)) := by
    rw [Z.same_map]
    exact hC
  exact ⟨room,Ui,τ,ε,hcenter,hread,hUi,hp,(fun _ hx=>(hsub hx).1),hdis,
    h0,h1,ht,hder,heps,hall,hOther,m,Z,hledger,hinj,hcross,C,hC',hi,hcorner0,hcorner1⟩

#print axioms originalZeroLedgerTarget_holds
end Poincare4D.ActualZeroCorrectionLedger
