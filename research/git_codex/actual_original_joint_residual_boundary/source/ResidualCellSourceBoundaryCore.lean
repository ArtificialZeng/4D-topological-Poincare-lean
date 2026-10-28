import FootExcisionCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualBoundary
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion
open ActualOriginalFiniteMixedPlumbing ActualOriginalFiniteSelfPlumbing
open ActualOriginalJointPlumbing ActualOriginalJointWholeSource ActualOriginalJointResidual
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

/-- Each actual cap CLOSED source footprint loses only its own open disks. -/
theorem cap_foot_excision {cap g : ℂ → X} {S C : Set ℂ}
    (J : JointFinitePlumbing cap g S C) (i : MixedPairs cap g S C⊕SelfCenters cap S) :
    capFootprints J.mixed J.capSelf i\capOpenFeet J=capBoundaryFoot J i := by
  have hO : ∀ j,capOpenFoot J j⊆capFootprints J.mixed J.capSelf j := by
    rintro (p|q)
    · exact ball_subset_closedBall
    · exact union_subset_union ball_subset_closedBall ball_subset_closedBall
  rw [capOpenFeet,disjoint_family_excision _ _ hO J.cap_source_disjoint i]
  rcases i with p|q
  · exact closedBall_sdiff_ball
  · change (_∪_)\(_∪_)=_∪_
    rw [disjoint_pair_excision (J.capSelf.localData q).source_footprints_disjoint
      ball_subset_closedBall ball_subset_closedBall,closedBall_sdiff_ball,closedBall_sdiff_ball]

/-- Same precise whole-foot deletion law for the original opposing source. -/
theorem opposing_foot_excision {cap g : ℂ → X} {S C : Set ℂ}
    (J : JointFinitePlumbing cap g S C) (i : MixedPairs cap g S C⊕SelfCenters g C) :
    opposingFootprints J.mixed J.opposingSelf i\opposingOpenFeet J=opposingBoundaryFoot J i := by
  have hO : ∀ j,opposingOpenFoot J j⊆opposingFootprints J.mixed J.opposingSelf j := by
    rintro (p|q)
    · exact ball_subset_closedBall
    · exact union_subset_union ball_subset_closedBall ball_subset_closedBall
  rw [opposingOpenFeet,disjoint_family_excision _ _ hO J.opposing_source_disjoint i]
  rcases i with p|q
  · exact closedBall_sdiff_ball
  · change (_∪_)\(_∪_)=_∪_
    rw [disjoint_pair_excision (J.opposingSelf.localData q).source_footprints_disjoint
      ball_subset_closedBall ball_subset_closedBall,closedBall_sdiff_ball,closedBall_sdiff_ball]

/-- Literal original source preimages in EACH same cell are precisely the
marked boundary circles; BOTH self branches and empty opposite source included. -/
theorem residualSourceBoundaryTarget_holds : residualSourceBoundaryTarget := by
  intro X _ _ _ _ cap g S C J hWhole i
  have hCap : capResidual J∩cap ⁻¹' jointCells J.mixed J.capSelf J.opposingSelf i=
      allCapFeet J i\capOpenFeet J := by
    rw [capResidual,excised_preimage,(hWhole i).2.1]
  have hG : opposingResidual J∩g ⁻¹' jointCells J.mixed J.capSelf J.opposingSelf i=
      allOpposingFeet J i\opposingOpenFeet J := by
    rw [opposingResidual,excised_preimage,(hWhole i).2.2]
  rw [hCap,hG]
  rcases i with p|qc|qg
  · exact ⟨cap_foot_excision J (Sum.inl p),opposing_foot_excision J (Sum.inl p)⟩
  · exact ⟨cap_foot_excision J (Sum.inr qc),empty_sdiff _⟩
  · exact ⟨empty_sdiff _,opposing_foot_excision J (Sum.inr qg)⟩

end Poincare4D.ActualOriginalResidualBoundary
#print axioms Poincare4D.ActualOriginalResidualBoundary.residualSourceBoundaryTarget_holds
