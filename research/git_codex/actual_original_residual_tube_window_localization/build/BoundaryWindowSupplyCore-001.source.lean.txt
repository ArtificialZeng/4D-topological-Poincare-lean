import WindowOwnershipCore
import ExistingTubeRefinementCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalTubeWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalFiniteMixedPlumbing ActualOriginalFiniteSelfPlumbing
open ActualOriginalJointPlumbing ActualOriginalJointWholeSource ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars ActualOriginalOpenWindows
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
  (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (W : FiniteAttachingWindows D B H)

include W in
lemma cap_boundary_in_windows (j : JointIndex cap g S C) :
    cap '' allCapBoundary J j⊆matchingWindows H j true := by
  rcases j with p|q|q
  · rintro z ⟨x,hx,rfl⟩
    exact window_mem_matching D B H rfl
      (branch_sphere_in_window D B H W (Sum.inl p,false) ⟨x,hx,rfl⟩)
  · rintro z ⟨x,(hx|hx),rfl⟩
    · exact window_mem_matching D B H rfl
        (branch_sphere_in_window D B H W (Sum.inr (Sum.inl q),false) ⟨x,hx,rfl⟩)
    · exact window_mem_matching D B H rfl
        (branch_sphere_in_window D B H W (Sum.inr (Sum.inl q),true) ⟨x,hx,rfl⟩)
  · rintro z ⟨x,hx,_⟩
    exact False.elim hx

include W in
lemma opposing_boundary_in_windows (j : JointIndex cap g S C) :
    g '' allOpposingBoundary J j⊆matchingWindows H j false := by
  rcases j with p|q|q
  · rintro z ⟨x,hx,rfl⟩
    exact window_mem_matching D B H rfl
      (branch_sphere_in_window D B H W (Sum.inl p,true) ⟨x,hx,rfl⟩)
  · rintro z ⟨x,hx,_⟩
    exact False.elim hx
  · rintro z ⟨x,(hx|hx),rfl⟩
    · exact window_mem_matching D B H rfl
        (branch_sphere_in_window D B H W (Sum.inr (Sum.inr q),false) ⟨x,hx,rfl⟩)
    · exact window_mem_matching D B H rfl
        (branch_sphere_in_window D B H W (Sum.inr (Sum.inr q),true) ⟨x,hx,rfl⟩)

lemma matching_subset_window_union (j : JointIndex cap g S C) (own : Bool) :
    matchingWindows H j own⊆oldWindowUnion H := by
  intro z hz
  obtain ⟨b,hb⟩ := mem_iUnion.mp hz
  by_cases hown : branchIsCap (j,b)=own
  · exact mem_iUnion.mpr ⟨(j,b),by simpa only [ite_eq_left hown] using hb⟩
  · simp only [ite_eq_right hown,mem_empty_iff_false] at hb

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma cap_source_boundary_subset (hSource : ResidualSourceBoundary J) (j : JointIndex cap g S C) :
    allCapBoundary J j⊆capResidual J := by
  rw [←(hSource j).1]
  exact inter_subset_left

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma opposing_source_boundary_subset (hSource : ResidualSourceBoundary J) (j : JointIndex cap g S C) :
    allOpposingBoundary J j⊆opposingResidual J := by
  rw [←(hSource j).2]
  exact inter_subset_left

include W in
lemma caller_sets_open : IsOpen (capCaller D H) ∧ IsOpen (opposingCaller D H) := by
  have hZ : IsClosed (jointClosedSupport J) := J.compact_support.isClosed
  have hOmega : IsOpen (oldWindowUnion H) := isOpen_iUnion (fun i => (W.recognition i).ambient_open)
  exact ⟨D.capAmbient_open.inter (hZ.isOpen_compl.union hOmega),
    D.opposingAmbient_open.inter (hZ.isOpen_compl.union hOmega)⟩

include W in
lemma cap_zero_in_caller (hSource : ResidualSourceBoundary J) :
    cap '' capResidual J⊆capCaller D H := by
  rintro y ⟨z,hz,rfl⟩
  refine ⟨actual_tube_image_in D.capTube (zero_inside_actual_tube D.capTube ⟨z,hz,rfl⟩),?_⟩
  by_cases hZ : cap z∈jointClosedSupport J
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hZ
    have hb : z∈allCapBoundary J j := by
      rw [←(hSource j).1]
      exact ⟨hz,hj⟩
    exact Or.inr (matching_subset_window_union D B H j true
      (cap_boundary_in_windows D B H W j ⟨z,hb,rfl⟩))
  · exact Or.inl hZ

include W in
lemma opposing_zero_in_caller (hSource : ResidualSourceBoundary J) :
    g '' opposingResidual J⊆opposingCaller D H := by
  rintro y ⟨z,hz,rfl⟩
  refine ⟨actual_tube_image_in D.opposingTube (zero_inside_actual_tube D.opposingTube ⟨z,hz,rfl⟩),?_⟩
  by_cases hZ : g z∈jointClosedSupport J
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hZ
    have hb : z∈allOpposingBoundary J j := by
      rw [←(hSource j).2]
      exact ⟨hz,hj⟩
    exact Or.inr (matching_subset_window_union D B H j false
      (opposing_boundary_in_windows D B H W j ⟨z,hb,rfl⟩))
  · exact Or.inl hZ

/-- All six actual source-family cases, using source boundary equality to
retain EVERY original core in new SAME-family residual tubes. -/
lemma original_cores_in_refined_images (hSource : ResidualSourceBoundary J)
    {Uc Ug : Set X} (Tc : SubcoreTube D.capFamily (capResidual J) Uc)
    (Tg : SubcoreTube D.opposingFamily (opposingResidual J) Ug) :
    ∀ i,range (bundleCore (branchBundle D i (B i)))⊆
      (if branchIsCap i=true then actualTubeImage Tc else actualTubeImage Tg) := by
  rintro ⟨(p|q|q),b⟩ <;> cases b <;> intro z hz <;> rw [bundle_core_range] at hz
  · obtain ⟨x,hx,rfl⟩ := hz
    exact zero_inside_actual_tube Tc ⟨x,cap_source_boundary_subset hSource (Sum.inl p) hx,rfl⟩
  · obtain ⟨x,hx,rfl⟩ := hz
    exact zero_inside_actual_tube Tg ⟨x,opposing_source_boundary_subset hSource (Sum.inl p) hx,rfl⟩
  · obtain ⟨x,hx,rfl⟩ := hz
    exact zero_inside_actual_tube Tc ⟨x,cap_source_boundary_subset hSource (Sum.inr (Sum.inl q)) (Or.inl hx),rfl⟩
  · obtain ⟨x,hx,rfl⟩ := hz
    exact zero_inside_actual_tube Tc ⟨x,cap_source_boundary_subset hSource (Sum.inr (Sum.inl q)) (Or.inr hx),rfl⟩
  · obtain ⟨x,hx,rfl⟩ := hz
    exact zero_inside_actual_tube Tg ⟨x,opposing_source_boundary_subset hSource (Sum.inr (Sum.inr q)) (Or.inl hx),rfl⟩
  · obtain ⟨x,hx,rfl⟩ := hz
    exact zero_inside_actual_tube Tg ⟨x,opposing_source_boundary_subset hSource (Sum.inr (Sum.inr q)) (Or.inr hx),rfl⟩

end Poincare4D.ActualOriginalTubeWindows
