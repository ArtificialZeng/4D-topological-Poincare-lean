import ResidualTubeWindowTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalTubeWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalFiniteMixedPlumbing ActualOriginalClosedMixedPairs
open ActualOriginalFiniteSelfPlumbing ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap ActualOriginalFootCell
open ActualOriginalFiniteCollars ActualOriginalOpenWindows
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

lemma bundle_core_range (B : CollarBundle X) : range (bundleCore B)=
    B.d '' sphere B.center B.P.plumbing.radius := by
  apply Subset.antisymm
  · rintro z ⟨u,rfl⟩
    exact ⟨B.center+B.P.plumbing.radius*(u:ℂ),footCircle_sphere _ B.P.plumbing.radius_pos u,rfl⟩
  · rintro z ⟨x,hx,rfl⟩
    obtain ⟨u,hu⟩ := footCircle_surjective B.center B.P.plumbing.radius_pos x hx
    exact ⟨u,congrArg B.d hu⟩

lemma window_in_plumbing_neighborhood (B : CollarBundle X) (c : BundleCollar B)
    (R : AttachingWindowRecognition B c) : openAttachingWindow B c⊆B.P.neighborhood := by
  intro y hy
  have hc := open_window_subset_closed B c hy
  rw [←R.closed_range] at hc
  obtain ⟨p,rfl⟩ := hc
  exact B.selected.foot.room.image_neighborhood
    (B.selected.product.K_maps (c.room.source_domain p))

lemma window_in_old_tube (B : CollarBundle X) (c : BundleCollar B)
    (R : AttachingWindowRecognition B c) : openAttachingWindow B c⊆actualTubeImage B.T := by
  intro y hy
  have hc := open_window_subset_closed B c hy
  rw [←R.closed_range] at hc
  obtain ⟨p,rfl⟩ := hc
  exact ⟨B.selected.product.K (ActualOriginalAttachingCollar.collarSource B.center B.P.plumbing.radius
    c.room.eps c.room.eta p),c.room.old_domain p,rfl⟩

variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
  (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (W : FiniteAttachingWindows D B H)

lemma branch_neighborhood_eq (i : BranchIndex cap g S C) :
    (branchBundle D i (B i)).P.neighborhood=jointNeighborhoods J.mixed J.capSelf J.opposingSelf i.1 := by
  rcases i with ⟨(p|q|q),b⟩ <;> cases b <;> rfl

include W in
lemma old_window_in_neighborhood (i : BranchIndex cap g S C) :
    oldWindow H i⊆jointNeighborhoods J.mixed J.capSelf J.opposingSelf i.1 := by
  have h := window_in_plumbing_neighborhood _ _ (W.recognition i)
  rw [branch_neighborhood_eq D B i] at h
  exact h

include W in
lemma old_window_in_owner_tube (i : BranchIndex cap g S C) : oldWindow H i⊆
    (if branchIsCap i=true then actualTubeImage D.capTube else actualTubeImage D.opposingTube) := by
  have h := window_in_old_tube _ _ (W.recognition i)
  rcases i with ⟨(p|q|q),b⟩ <;> cases b <;> exact h

include W in
lemma branch_sphere_in_window (i : BranchIndex cap g S C) :
    (branchBundle D i (B i)).d '' sphere (branchBundle D i (B i)).center
      (branchBundle D i (B i)).P.plumbing.radius⊆oldWindow H i := by
  rw [←bundle_core_range]
  exact (W.recognition i).core_inside

lemma window_mem_matching {j : JointIndex cap g S C} {b own : Bool} {z : X}
    (hown : branchIsCap (j,b)=own) (hz : z∈oldWindow H (j,b)) : z∈matchingWindows H j own := by
  apply mem_iUnion.mpr
  refine ⟨b,?_⟩
  simpa only [ite_eq_left hown] using hz

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma joint_cell_in_neighborhood (J : JointFinitePlumbing cap g S C) (j : JointIndex cap g S C) :
    jointCells J.mixed J.capSelf J.opposingSelf j⊆jointNeighborhoods J.mixed J.capSelf J.opposingSelf j := by
  rcases j with p|q|q
  · exact mixedCell_subset_neighborhood (J.mixed.localData p)
  · exact mixedCell_subset_neighborhood (J.capSelf.localData q).localData
  · exact mixedCell_subset_neighborhood (J.opposingSelf.localData q).localData

end Poincare4D.ActualOriginalTubeWindows
