import CombinedInsertedTarget
import InsertedCollarFinal
import OpenRegularRoom
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualInsertedWholeCollar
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
open ActualSheetCrossingTransversalitySpec ActualNativeTwistRoomFull ActualPostInsertionSelfpairSpec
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




theorem combinedInsertedWholeCollarTarget_holds :
    combinedInsertedWholeCollarTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) := by
  intro A γL γR E W F N B f g mate sign P Dold hG p hleft hright hgSphere
  obtain ⟨room,U,τ,ε,η,V,D,hU,hp,hdis,hOther,h0,h1,ht,hder,hf,hn,hg,hil,hledger,hcross⟩ :=
    ActualNativeSheetCrossing.combinedLedgerNativeCrossingTarget_holds
      A γL γR E W F N B f g mate sign P Dold hG p hleft hright hgSphere
  have hcollars := insertedWholeCollarTarget_holds room U τ ε η V D hf hg hil
  exact ⟨room,U,τ,ε,η,V,D,hU,hp,hdis,hOther,h0,h1,ht,hder,hf,hn,hg,hil,hledger,hcross,hcollars⟩
#print axioms combinedInsertedWholeCollarTarget_holds
end Poincare4D.ActualInsertedWholeCollar
