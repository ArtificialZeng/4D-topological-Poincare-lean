import IntegerNativeCrossings
import NativeCrossing
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerPostInsertionLedger
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualOriginalDiskIsolation ActualImmersionSelfPairs ActualFiniteTripleExclusion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}


open ActualIntegerGlobalInsertionSpec
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings

open ActualIntegerLedgerNextSpec ActualIntegerGlobalInsertion
open ActualTwistIncidenceLedger ActualGlobalPostInsertionLedger ActualPostInsertionSelfpairSpec
open ActualTwistInsertionDispatch ActualNativeSheetCrossing ActualSheetCrossingTransversalitySpec
theorem retainedIntegerLedgerCrossingTarget_holds :
    retainedIntegerLedgerCrossingTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) := by
  intro A γL γR E W F N B f g mate sign P Dold hG p hleft hright hgSphere U hU hc m
  have hnot : A.arcs.leftExtension (1/2)∉range (normalSlice Q S b) :=
    retainedSignedMidpointTarget_holds X r s O T Q S a b A f g mate sign P Dold hG p hleft hright hgSphere
  let Ukeep : Set X := U ∩ (range (normalSlice Q S b))ᶜ
  have hkeep : IsOpen Ukeep := hU.inter (other_sheet_closed g hgSphere).isOpen_compl
  have hmid : A.arcs.leftExtension (1/2)∈Ukeep := ⟨hc,hnot⟩
  obtain ⟨room,Ui,τ,ε,η,V,D,Vg,hcenter,hread,hUi,hp,hsub,hdis,h0,h1,ht,hder,hf,hil⟩ :=
    integerGlobalInsertionTarget_holds A γL γR E W F N B Ukeep hkeep hmid m
  have hOther : Disjoint Ui (range (normalSlice Q S b)) :=
    Set.disjoint_left.mpr (fun _ hx hy=>(hsub hx).2 hy)
  have hledger := integerPostInsertionLedger_holds room m hf hil hdis hOther
  have hclean : ∀ z∈planeCoordinates ⁻¹' frontier lens, ∀ y∈complexLens,
      multiReplacement room τ ε η D m z=multiReplacement room τ ε η D m y → z=y := by
    rcases hledger with ⟨_,_,_,_,_,_,_,_,hclean,_⟩;exact hclean
  have hinj : InjOn (multiReplacement room τ ε η D m) (planeCoordinates ⁻¹' frontier lens) := by
    intro z hz y hy he
    exact hclean z hz y (ActualCollarImmersionBridge.isCompact_lens.isClosed.frontier_subset hy) he
  exact ⟨room,Ui,τ,ε,η,V,D,Vg,hcenter,hread,hUi,hp,
    (fun _ hx=>(hsub hx).1),hdis,hOther,h0,h1,ht,hder,hf,hil,hledger,hinj,
    nativeIntegerSheetCrossingTarget_holds room Ui τ ε η m V D Vg hf hil⟩
#print axioms retainedIntegerLedgerCrossingTarget_holds
end Poincare4D.ActualIntegerPostInsertionLedger
