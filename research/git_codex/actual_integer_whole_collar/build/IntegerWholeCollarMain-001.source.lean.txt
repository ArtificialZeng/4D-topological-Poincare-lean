import IntegerWholeCollarTarget
import WholeCollarCore

/-! Frozen native all-integer insertion target; no proof is asserted by this file.
All fitting witnesses may depend on m. The literal multiPatch, not old Bool patch, is used.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerWholeCollar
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

open ActualInsertedWholeCollar

/-- Transport the actual integer insertion's ambient corner germ through the
original source coordinates and the SAME original disk/collar equality room. -/
theorem integer_corner_to_original {p : WholeWhitneyCollar.Plane}
    (hp : p∈frontier lens) {d : ℂ→X}
    (hg : d =ᶠ[𝓝 (planeCoordinates.symm p)] B.beta) :
    (fun z=>d (planeCoordinates.symm z)) =ᶠ[𝓝 p] W.collar.map := by
  have hc := hg.comp_tendsto (planeCoordinates.symm.continuous.continuousAt.tendsto (x:=p))
  filter_upwards [hc,isOpen_interior.mem_nhds (B.frontier_K hp)] with z hz hk
  exact hz.trans (B.eq_open hk)

/-- Genuine integer WholeCollar producer. Its new full-boundary neighborhood
and prescribed corner patches are produced from the literal native rank and
corner germs; no old normal-only ribbon certificate is transferred. -/
theorem integerWholeCollarTarget_holds :
    integerWholeCollarTarget (A:=A) (E:=E) (W:=W) (F:=F) (N:=N) (B:=B) := by
  intro room U τ ε η m V D Vg _hf hil
  rcases hil with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hsmooth,hrank,hinterior,hboundary,_,_,hcorner0,hcorner1,_⟩
  have hf0 : ((0:ℝ),(0:ℝ))∈frontier lens :=
    (CollarFillingInsertion.lens_frontier_iff (lensDiam 0)).mpr (Or.inl rfl)
  have hf1 : ((1:ℝ),(0:ℝ))∈frontier lens :=
    (CollarFillingInsertion.lens_frontier_iff (lensDiam 1)).mpr (Or.inl rfl)
  have hc0 := integer_corner_to_original (B:=B) hf0 hcorner0
  have hc1 := integer_corner_to_original (B:=B) hf1 hcorner1
  obtain ⟨M,hM,hfront,hs,hr,hi⟩ :=
    replacement_regular_neighborhood (multiReplacement room τ ε η D m) hsmooth hrank hinterior
  have hcorners := retain_original_prescribed_corners hM hfront hc0 hc1
  let C : WholeCollar O T Q S a b A := {
    neighborhood := M
    open_neighborhood := hM
    frontier_in := hfront
    map := fun z=>multiReplacement room τ ε η D m (planeCoordinates.symm z)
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
  exact ⟨C,rfl,hi,hc0,hc1⟩

end Poincare4D.ActualIntegerWholeCollar
#print axioms Poincare4D.ActualIntegerWholeCollar.integerWholeCollarTarget_holds
