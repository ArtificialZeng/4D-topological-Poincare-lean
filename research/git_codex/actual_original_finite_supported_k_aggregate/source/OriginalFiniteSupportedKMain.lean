import TaggedAggregateJetCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalFiniteSupportedKAggregate
open Set Function Filter Metric Topology
open scoped ContDiff Manifold BigOperators
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars ActualOriginalTubeWindows ActualOriginalResidualPlumbingOverlap
open ActualFootProductIsotopy ActualOriginalSameFamilySourceRooms ActualSourceSupportedKFamily
open ActualFiniteDisjointSupportedZeroFamily

/-- All source rooms, actual compact cutoffs/single K families, positive common
radius, and the literal tag-subtype sums are supplied from SAME D/B/H/Q. -/
theorem originalFiniteSupportedKAggregateTarget_holds : originalFiniteSupportedKAggregateTarget := by
  intro X _ _ _ _ cap g S C J D B H Q
  classical
  obtain ⟨R⟩ := originalSameFamilySourceRoomsTarget_holds X cap g S C J D B H Q
  let Xi : ∀ i, SourceSupportedKFamily (branchBundle D i (B i)) (Q i) (R.W i) :=
    fun i => Classical.choice (produce_source_supported_k_family (branchBundle D i (B i))
      (Q i) (R.W i) (R.W_open i) (R.circle_in i))
  let : Finite (BranchIndex cap g S C) := H.index_finite
  let : Fintype (BranchIndex cap g S C) := Fintype.ofFinite _
  obtain ⟨rho,hr,hbound⟩ := common_positive_normal_radius
    (fun i => (Q i).isotopy.radius) (fun i => (Q i).isotopy.radius_pos)
  let G := fun tag => Classical.choice (produce_actual_tagged_aggregate D B H Q R Xi rho hr hbound tag)
  exact ⟨{
    rooms := R
    single := Xi
    radius := rho
    radius_pos := hr
    radius_le := hbound
    support_closed := fun _ => isClosed_tsupport _
    support_in_caller := single_support_in_actual_caller D B H Q R Xi
    same_family_support_disjoint := actual_single_supports_same_family_disjoint D B H Q R Xi
    support_compact := actual_tagged_support_compact D B H Q R Xi
    support_in_callers := actual_tagged_support_in_callers D B H Q R Xi
    joint_smooth := fun tag => by
      let : Fintype (FamilyBranchIndex cap g S C tag) := familyBranchFintype J tag
      exact (G tag).joint_smooth
    zero := fun tag => by
      let : Fintype (FamilyBranchIndex cap g S C tag) := familyBranchFintype J tag
      exact (G tag).zero
    zero_invertible := fun tag => by
      let : Fintype (FamilyBranchIndex cap g S C tag) := familyBranchFintype J tag
      exact (G tag).derivative_invertible
    horizontal := actual_tagged_aggregate_horizontal D B H Q R Xi rho G
    start := fun tag => by
      let : Fintype (FamilyBranchIndex cap g S C tag) := familyBranchFintype J tag
      exact (G tag).start
    on_support := fun tag => by
      let : Fintype (FamilyBranchIndex cap g S C tag) := familyBranchFintype J tag
      exact (G tag).on_support
    outside_support := fun tag => by
      let : Fintype (FamilyBranchIndex cap g S C tag) := familyBranchFintype J tag
      exact (G tag).outside
    finish_closed_collar := actual_tagged_aggregate_finish_closed_collar D B H Q R Xi rho G
    finish_radial := actual_tagged_aggregate_finish_radial D B H Q R Xi rho G
    empty := fun tag => by
      let : Fintype (FamilyBranchIndex cap g S C tag) := familyBranchFintype J tag
      exact (G tag).empty
  }⟩

end Poincare4D.ActualOriginalFiniteSupportedKAggregate
#print axioms Poincare4D.ActualOriginalFiniteSupportedKAggregate.originalFiniteSupportedKAggregateTarget_holds
