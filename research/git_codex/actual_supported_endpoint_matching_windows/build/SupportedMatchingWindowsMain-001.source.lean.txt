import NewSeparatedWindowCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSupportedEndpointMatchingWindows
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ActualOriginalFiniteMixedPlumbing
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalTubeWindows ActualOriginalOpenWindows ActualOriginalAttachingCollar
open ActualOriginalFootProduct ActualOriginalAnnularNormalTransition ActualOriginalFootCell
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
open ActualOriginalSameFamilySourceRooms ActualOriginalSupportedEndpointCollars

/-- Append a new actual separated/window packet at arbitrarily bounded smaller
cuts; reuse the genuine ambient window recognition and its actual inverse. -/
theorem supportedEndpointMatchingWindowsTarget_holds : supportedEndpointMatchingWindowsTarget := by
  intro X _ _ _ _ cap g S C J D B H Q P RC RO E epsBound etaBound heps heta
  let M := fun i => Classical.choice
    (produce_matching_branch_data D B H Q P RC RO E epsBound etaBound heps heta i)
  let N := appendSeparatedCollars D B H (fun i => (M i).shrink)
  obtain ⟨W⟩ := finiteAttachingWindowsTarget_holds X cap g S C J D B N
  have hDomain : ∀ i (p : CollarParameters (N.shrink i).collar.room.eps (N.shrink i).collar.room.eta),
      matchingSource D B N i p ∈ branchEndpointDomain D B H Q P RC RO i :=
    fun i p => (M i).source_domain p
  have hEndpoint : ∀ i (p : CollarParameters (N.shrink i).collar.room.eps (N.shrink i).collar.room.eta),
      endpointPhysical D B H Q P i (matchingSource D B N i p) =
        bundleMap (branchBundle D i (B i)) (N.shrink i).collar.room.eps (N.shrink i).collar.room.eta p :=
    fun i p => (M i).endpoint_agreement p
  have hClosed : ∀ i,range (bundleMap (branchBundle D i (B i))
      (N.shrink i).collar.room.eps (N.shrink i).collar.room.eta) ⊆ H.V i := by
    intro i y hy
    obtain ⟨p,rfl⟩ := hy
    exact (M i).shrink.image_in (mem_univ p)
  have hClosure : ∀ i,closure (oldWindow N i) =
      range (fun p : CollarParameters (N.shrink i).collar.room.eps (N.shrink i).collar.room.eta =>
        endpointPhysical D B H Q P i (matchingSource D B N i p)) := by
    intro i
    have hOld := ((W.recognition i).closure_eq).trans (W.recognition i).closed_range.symm
    exact hOld.trans (congrArg Set.range (funext (fun p => (hEndpoint i p).symm)))
  exact ⟨{
    separated := N
    separated_V := append_separated_V D B H (fun i => (M i).shrink)
    windows := W
    eps_endpoint_lt := fun i => (M i).eps_endpoint_lt
    eta_endpoint_lt := fun i => (M i).eta_endpoint_lt
    eps_old_separated_lt := fun i => (M i).eps_old_separated_lt
    eta_old_separated_lt := fun i => (M i).eta_old_separated_lt
    eps_bound_lt := fun i => (M i).eps_bound_lt
    eta_bound_lt := fun i => (M i).eta_bound_lt
    closed_source_domain := hDomain
    endpoint_agreement := hEndpoint
    closed_in_old_V := hClosed
    closure_endpoint_range := hClosure
    circle_image_in_window := matching_circle_image_in_window D B N W
    closed_native_chart := fun i p =>
      (congrArg (branchBundle D i (B i)).P.plumbing.normalForm.chart (hEndpoint i p)).trans
        ((N.shrink i).collar.chart_identity p)
    inverse_source := fun i y => hDomain i (strictToClosed (matchingParameter D B N W i y))
    inverse_endpoint := fun i y =>
      (hEndpoint i (strictToClosed (matchingParameter D B N W i y))).trans
        (matching_parameter_value D B N W i y)
    inverse_native_chart := matching_inverse_native_chart D B N W
    inverse_cell := matching_inverse_cell D B N W
    inverse_frontier := matching_inverse_frontier D B N W
  }⟩

theorem supportedEndpointMatchingWindowsDefaultTarget_holds : supportedEndpointMatchingWindowsDefaultTarget := by
  intro X _ _ _ _ cap g S C J D B H Q P RC RO E
  exact supportedEndpointMatchingWindowsTarget_holds X cap g S C J D B H Q P RC RO E
    (fun i => (E i).eps) (fun i => (E i).eta) (fun i => (E i).eps_pos) (fun i => (E i).eta_pos)

end Poincare4D.ActualSupportedEndpointMatchingWindows
#print axioms Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsTarget_holds
#print axioms Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsDefaultTarget_holds
