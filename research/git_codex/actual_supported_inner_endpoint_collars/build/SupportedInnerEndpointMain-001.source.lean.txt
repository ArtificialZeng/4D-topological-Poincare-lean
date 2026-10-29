import InnerEndpointAdaptationCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSupportedInnerEndpointCollars
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ActualOriginalFiniteMixedPlumbing
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalTubeWindows ActualOriginalOpenWindows ActualOriginalAttachingCollar
open ActualOriginalFootProduct ActualOriginalAnnularNormalTransition ActualOriginalFootCell
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
open ActualOriginalSameFamilySourceRooms ActualOriginalSupportedEndpointCollars
open ActualSupportedEndpointMatchingWindows ActualOriginalSupportedOverlap

/-- Actual inner adaptation after Loc restriction, supplied by old hSource,
with full CLOSED inner images inside NEW tubes AND OUTER OPEN windows. -/
theorem supportedInnerEndpointCollarsTarget_holds : supportedInnerEndpointCollarsTarget := by
  intro X _ _ _ _ cap g S C J D B H Q P RC RO E epsBound etaBound M Loc hSource
  obtain ⟨En,⟨N⟩⟩ := produce_inner_endpoint_choices D B H Q P RC RO E epsBound etaBound M Loc hSource
  let : Finite (BranchIndex cap g S C) := H.index_finite
  have hPos : 0 < endpointCommonRadius D B H Q P Loc.refinements.cap.room Loc.refinements.opposing.room :=
    Loc.common_pos
  have hClosedV : ∀ i,range (fun p : CollarParameters (N.separated.shrink i).collar.room.eps
      (N.separated.shrink i).collar.room.eta =>
      endpointPhysical D B H Q P i (matchingSource D B N.separated i p)) ⊆ H.V i := by
    rintro i y ⟨p,rfl⟩
    change endpointPhysical D B H Q P i (matchingSource D B N.separated i p) ∈ H.V i
    rw [N.endpoint_agreement i p]
    exact N.closed_in_old_V i ⟨p,rfl⟩
  have hCompact : ∀ i,IsCompact (range (fun p : CollarParameters (N.separated.shrink i).collar.room.eps
      (N.separated.shrink i).collar.room.eta =>
      endpointPhysical D B H Q P i (matchingSource D B N.separated i p))) := by
    intro i
    have hc := (N.windows.recognition i).compact_closed
    rw [←(N.windows.recognition i).closure_eq] at hc
    change IsCompact (closure (oldWindow N.separated i)) at hc
    rw [N.closure_endpoint_range i] at hc
    exact hc
  have hCore : ∀ i,range (bundleCore (branchBundle D i (B i))) ⊆
      range (fun p : CollarParameters (N.separated.shrink i).collar.room.eps
        (N.separated.shrink i).collar.room.eta =>
        endpointPhysical D B H Q P i (matchingSource D B N.separated i p)) := by
    intro i y hy
    have hw := (N.windows.recognition i).core_inside hy
    have hc := subset_closure hw
    change y ∈ closure (oldWindow N.separated i) at hc
    rw [N.closure_endpoint_range i] at hc
    exact hc
  exact ⟨{
    endpoint := En
    inner := N
    common_radius_eq := new_common_radius_eq D B H Q P RC RO E epsBound etaBound M Loc
    common_pos := hPos
    circle_new_source := fun i z hz => ⟨(En i).circle_new_base hz,mem_ball_self hPos⟩
    source_new_domain := N.closed_source_domain
    source_overlap_domain := N.closed_source_domain
    parameter_inclusion := inner_source_parameter_inclusion D B H Q P RC RO E epsBound etaBound M Loc En N
    strict_parameter_eq := fun i p => closed_strict_parameter_eq (N.eps_bound_lt i) (N.eta_bound_lt i) p
    endpoint_outer_pointwise := inner_endpoint_as_outer_strict D B H Q P RC RO E epsBound etaBound M Loc En N
    closed_in_outer_open := inner_closed_in_outer_open D B H Q P RC RO E epsBound etaBound M Loc En N
    closed_in_new_tube := inner_closed_in_restricted_tube D B H Q P RC RO E epsBound etaBound M Loc En N
    closed_cell := fun i p => by
      rw [N.endpoint_agreement i p]
      exact (N.separated.shrink i).collar.cell_iff p
    closed_frontier := fun i p => by
      rw [N.endpoint_agreement i p]
      exact (N.separated.shrink i).collar.frontier_iff p
    core_in_closed_inner := hCore
    closed_in_old_V := hClosedV
    closed_images_disjoint := fun i j hij => (H.V_disjoint hij).mono (hClosedV i) (hClosedV j)
    compact_closed_support := isCompact_iUnion hCompact
  }⟩

end Poincare4D.ActualSupportedInnerEndpointCollars
#print axioms Poincare4D.ActualSupportedInnerEndpointCollars.supportedInnerEndpointCollarsTarget_holds
