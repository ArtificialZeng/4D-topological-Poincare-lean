import SupportedOverlapTarget
import SupportedOverlapRecoveryCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSupportedOverlap
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalTubeWindows ActualOriginalOpenWindows ActualOriginalAttachingCollar
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
open ActualOriginalSupportedEndpointCollars ActualSupportedEndpointMatchingWindows
open ActualSupportedTubeCallerRefinement
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
variable (D : ResidualTubePair cap g S C J) (B : ∀ i, BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
  (RC : ResidualFamilyPhysicalRoom D.capTube
    (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube
    (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
  (E : ∀ i, OriginalSupportedEndpointCollar D B H Q P RC RO i)
  (epsBound etaBound : BranchIndex cap g S C → ℝ)
  (M : SupportedEndpointMatchingWindows D B H Q P RC RO E epsBound etaBound)

/-- The actual OLD hSource equations supply the zero-caller condition; hResidual
supplies compactness. No successful caller/embedding premise is added. -/
theorem produce_overlap_refinements (hResidual : ResidualEmbedded J)
    (hSource : ResidualSourceBoundary J) :
    Nonempty (SupportedOverlapRefinements D B H Q P RC RO E epsBound etaBound M) := by
  have ho := caller_sets_open D B M.separated M.windows
  obtain ⟨Cc⟩ := produce_supported_tube_caller_refinement D.capTube RC hResidual.1
    (capCaller D M.separated) ho.1 (cap_zero_in_caller D B M.separated M.windows hSource)
  obtain ⟨Co⟩ := produce_supported_tube_caller_refinement D.opposingTube RO hResidual.2.1
    (opposingCaller D M.separated) ho.2 (opposing_zero_in_caller D B M.separated M.windows hSource)
  exact ⟨⟨Cc,Co⟩⟩

variable (L : SupportedOverlapRefinements D B H Q P RC RO E epsBound etaBound M)

lemma overlap_common_pos : 0 < overlapCommonRadius D B H Q P RC RO E epsBound etaBound M L :=
  lt_min L.cap.room.coordinate.radius_pos L.opposing.room.coordinate.radius_pos

lemma overlap_common_old : overlapCommonRadius D B H Q P RC RO E epsBound etaBound M L <
    endpointCommonRadius D B H Q P RC RO :=
  lt_min ((min_le_left _ _).trans_lt L.cap.radius_lt)
    ((min_le_right _ _).trans_lt L.opposing.radius_lt)

lemma overlap_cap_domain {p : ℂ × ℂ}
    (hp : p ∈ overlapFamilyDomain D B H Q P RC RO E epsBound etaBound M L true) :
    p ∈ L.cap.room.coordinate.base ×ˢ ball (0:ℂ) L.cap.room.coordinate.radius :=
  ⟨hp.1,ball_subset_ball (min_le_left _ _) hp.2⟩

lemma overlap_opposing_domain {p : ℂ × ℂ}
    (hp : p ∈ overlapFamilyDomain D B H Q P RC RO E epsBound etaBound M L false) :
    p ∈ L.opposing.room.coordinate.base ×ˢ ball (0:ℂ) L.opposing.room.coordinate.radius :=
  ⟨hp.1,ball_subset_ball (min_le_right _ _) hp.2⟩

lemma overlap_branch_larger_domain (i : BranchIndex cap g S C) {p : ℂ × ℂ}
    (hp : p ∈ overlapFamilyDomain D B H Q P RC RO E epsBound etaBound M L (branchIsCap i)) :
    p ∈ branchEndpointDomain D B H Q P RC RO i := by
  have hn := (overlap_common_old D B H Q P RC RO E epsBound etaBound M L).le
  by_cases hi : branchIsCap i = true
  · simp only [overlapFamilyDomain,branchEndpointDomain,branchEndpointBase,ite_eq_left hi] at hp ⊢
    exact ⟨L.cap.base_old hp.1,ball_subset_ball hn hp.2⟩
  · simp only [overlapFamilyDomain,branchEndpointDomain,branchEndpointBase,ite_eq_right hi] at hp ⊢
    exact ⟨L.opposing.base_old hp.1,ball_subset_ball hn hp.2⟩

lemma branch_endpoint_family (i : BranchIndex cap g S C) (p : ℂ × ℂ) :
    endpointPhysical D B H Q P i p = supportedFamilyEndpoint D B H Q P (branchIsCap i) p := by
  simp only [endpointPhysical,branch_family_H]
  cases branchIsCap i <;> simp [supportedFamilyEndpoint]

lemma overlap_family_old_image (tag : Bool) {p : ℂ × ℂ}
    (hp : p ∈ overlapFamilyDomain D B H Q P RC RO E epsBound etaBound M L tag) :
    supportedFamilyEndpoint D B H Q P tag p ∈
      (if tag = true then actualTubeImage D.capTube else actualTubeImage D.opposingTube) := by
  cases tag
  · have hp' := overlap_opposing_domain D B H Q P RC RO E epsBound etaBound M L hp
    exact ⟨_,L.opposing.room.coordinate.image_in 1
      (L.opposing.room.coordinate.time_contains ⟨zero_le_one,le_rfl⟩) hp',rfl⟩
  · have hp' := overlap_cap_domain D B H Q P RC RO E epsBound etaBound M L hp
    exact ⟨_,L.cap.room.coordinate.image_in 1
      (L.cap.room.coordinate.time_contains ⟨zero_le_one,le_rfl⟩) hp',rfl⟩

lemma overlap_family_caller (tag : Bool) {p : ℂ × ℂ}
    (hp : p ∈ overlapFamilyDomain D B H Q P RC RO E epsBound etaBound M L tag) :
    supportedFamilyEndpoint D B H Q P tag p ∈
      (if tag = true then capCaller D M.separated else opposingCaller D M.separated) := by
  cases tag
  · exact L.opposing.caller_image 1 ⟨zero_le_one,le_rfl⟩
      (overlap_opposing_domain D B H Q P RC RO E epsBound etaBound M L hp)
  · exact L.cap.caller_image 1 ⟨zero_le_one,le_rfl⟩
      (overlap_cap_domain D B H Q P RC RO E epsBound etaBound M L hp)

end Poincare4D.ActualOriginalSupportedOverlap
#print axioms Poincare4D.ActualOriginalSupportedOverlap.produce_overlap_refinements
#print axioms Poincare4D.ActualOriginalSupportedOverlap.overlap_branch_larger_domain
