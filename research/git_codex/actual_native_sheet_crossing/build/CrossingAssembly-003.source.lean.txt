import NativeCrossing
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeSheetCrossing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting ActualOriginalDiskIsolation ActualTwistInsertionDispatch
open ActualGlobalBoundaryTwistInsertion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings
open ActualSheetCrossingTransversalitySpec ActualNativeTwistRoomFull
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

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




theorem originalNativeSheetCrossingTarget_holds :
    originalNativeSheetCrossingTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) := by
  intro A γL γR E W F N B U hU hc
  obtain ⟨room,τ,ε,V,h0,h1,ht,hp,hf,hn,hg⟩ := selected_original_room_fitting (B:=B) U hU hc
  obtain ⟨η,D,hil,hcross⟩ := same_fitting_native_crossing_consumer nativeSheetCrossingTarget_holds
    room U τ ε V h0 h1 ht hp hf hn hg
  exact ⟨room,τ,ε,η,V,D,h0,h1,ht,hp,hf,hn,hg,hil,hcross⟩

/-- Use the VERY SAME eta/D/replacement returned by the sealed global ledger. -/
theorem combinedLedgerNativeCrossingTarget_holds :
    combinedLedgerNativeCrossingTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) := by
  intro A γL γR E W F N B f g mate sign P Dold hG p hleft hright hgSphere
  obtain ⟨room,U,τ,ε,η,V,D,hU,hp,hdis,hOther,h0,h1,ht,hder,hf,hn,hg,hil,hledger⟩ :=
    ActualGlobalPostInsertionLedger.retainedSignedPostInsertionTarget_holds A γL γR E W F N B f g mate sign P Dold hG p hleft hright hgSphere
  have hη : 0<η := hil.1
  have hdomain : IsOpen D ∧ rectangle⊆D := by
    rcases hil with ⟨_,_,_,_,_,_,_,_,_,_,hD,hrect,_⟩
    exact ⟨hD,hrect⟩
  have hcross := nativeSheetCrossingTarget_holds room U τ ε η V D h0 h1 ht hder hf hn hη hdomain.1 hdomain.2
  exact ⟨room,U,τ,ε,η,V,D,hU,hp,hdis,hOther,h0,h1,ht,hder,hf,hn,hg,hil,hledger,hcross⟩
end Poincare4D.ActualNativeSheetCrossing
