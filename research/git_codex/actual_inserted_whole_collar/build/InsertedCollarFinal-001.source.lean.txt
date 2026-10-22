import WholeCollarCore
import CornerConsumer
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




open ActualInsertedCollarSpec

theorem insertedWholeCollarTarget_holds :
    insertedWholeCollarTarget (A:=A) (E:=E) (W:=W) (F:=F) (N:=N) (B:=B) := by
  intro room U τ ε η V D hf hg hil sg
  have hc := exact_corner_consumer room hf hg hil sg
  rcases hil with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hsg⟩
  rcases hsg sg with ⟨hsmooth,_,_,hboundary,_,_,hrank,hinterior,_⟩
  obtain ⟨M,hM,hfront,hs,hr,hi⟩ :=
    replacement_regular_neighborhood (replacement room τ ε η D sg) hsmooth hrank hinterior
  have hcorners := retain_original_prescribed_corners hM hfront hc.1 hc.2
  let C : WholeCollar O T Q S a b A := {
    neighborhood := M
    open_neighborhood := hM
    frontier_in := hfront
    map := fun z => replacement room τ ε η D sg (planeCoordinates.symm z)
    smooth := hs
    rank := hr
    left := by
      intro t ht
      have hfrontier : diam t∈frontier lens :=
        (CollarFillingInsertion.lens_frontier_iff (lensDiam ⟨t,ht⟩)).mpr (Or.inl rfl)
      have hmem : planeCoordinates.symm (diam t)∈planeCoordinates ⁻¹' frontier lens := by
        simpa only [mem_preimage,planeCoordinates.apply_symm_apply] using hfrontier
      exact (hboundary _ hmem).trans (B.left ⟨t,ht⟩)
    right := by
      intro t ht
      have hfrontier : upper t∈frontier lens :=
        (CollarFillingInsertion.lens_frontier_iff (lensUpper ⟨t,ht⟩)).mpr (Or.inr rfl)
      have hmem : planeCoordinates.symm (upper t)∈planeCoordinates ⁻¹' frontier lens := by
        simpa only [mem_preimage,planeCoordinates.apply_symm_apply] using hfrontier
      exact (hboundary _ hmem).trans (B.right ⟨t,ht⟩)
    corners := hcorners }
  exact ⟨C,rfl,hi,hc.1,hc.2⟩
#print axioms insertedWholeCollarTarget_holds
end Poincare4D.ActualInsertedWholeCollar
