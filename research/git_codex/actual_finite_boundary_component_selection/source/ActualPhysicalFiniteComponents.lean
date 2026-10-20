import PhysicalRetainedFrontier
import FiniteClosedComponents

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualFiniteBoundaryComponentSelection
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualClosedCompactComponentDeletion ActualOpenHalfhandleFootPairChart

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) (m : ℕ)
include R

/-- The physical ambient space is connected by the SAME actual retraction of
original contractible W, not by assuming it Euclidean. -/
theorem original_bottom_connectedSpace : ConnectedSpace P := by
  let _ : ContractibleSpace (CappedCylinder (U:Set P)) := R.contractible
  have hs : Surjective R.bottom_retraction := by
    intro x
    refine ⟨bottom (U:Set P) x, ?_⟩
    exact DFunLike.congr_fun R.bottom_retracts x
  apply connectedSpace_iff_univ.mpr
  rw [← hs.range_eq]
  exact isConnected_range R.bottom_retraction.continuous

/-- The ACTUAL physical retained trace has finitely many intrinsic connected
components. DS122 is instantiated only after all its real topology and
literal-frontier hypotheses are supplied; the possible whole-space case is
handled separately and honestly. -/
theorem original_bottom_retained_finite_components :
    Finite (ConnectedComponents ((bottom (U:Set P)) ⁻¹' retainedSet R m)) := by
  classical
  let S : Set P := (bottom (U:Set P)) ⁻¹' retainedSet R m
  let _ : ConnectedSpace P := original_bottom_connectedSpace R
  change Finite (ConnectedComponents S)
  by_cases hS : S = univ
  · have _ : PreconnectedSpace S := by
      rw [hS]
      exact isPreconnected_iff_preconnectedSpace.mp isPreconnected_univ
    infer_instance
  · let _ : LocallyPathConnectedSpace S := original_bottom_retained_locallyPathConnected R m
    let _ : Finite (ConnectedComponents (frontier S)) :=
      original_bottom_retained_frontier_finite_components R m
    exact FiniteClosedComponents.finite_connectedComponents
      ((original_retention_topology R m).1.preimage (bottom (U:Set P)).continuous)
      hS (fun _ => isOpen_connectedComponent)

/-- Intrinsic component equality in the actual physical trace implies a real
path in that SAME physical trace, using its now-proved local path topology. -/
theorem original_bottom_component_eq_joined
    (x y : (bottom (U:Set P)) ⁻¹' retainedSet R m)
    (hxy : connectedComponent x = connectedComponent y) :
    JoinedIn ((bottom (U:Set P)) ⁻¹' retainedSet R m) x.val y.val := by
  let _ : LocallyPathConnectedSpace ((bottom (U:Set P)) ⁻¹' retainedSet R m) :=
    original_bottom_retained_locallyPathConnected R m
  exact (joinedIn_iff_joined x.property y.property).mpr
    ((connectedComponent_eq_iff_joined x y).mp hxy)

/-- The physical ambient space is connected by the SAME actual retraction of
original contractible W, not by assuming it Euclidean. -/
theorem original_top_connectedSpace : ConnectedSpace U := by
  let _ : ContractibleSpace (CappedCylinder (U:Set P)) := R.contractible
  have hs : Surjective R.top_retraction := by
    intro x
    refine ⟨top (U:Set P) x, ?_⟩
    exact DFunLike.congr_fun R.top_retracts x
  apply connectedSpace_iff_univ.mpr
  rw [← hs.range_eq]
  exact isConnected_range R.top_retraction.continuous

/-- The ACTUAL physical retained trace has finitely many intrinsic connected
components. DS122 is instantiated only after all its real topology and
literal-frontier hypotheses are supplied; the possible whole-space case is
handled separately and honestly. -/
theorem original_top_retained_finite_components :
    Finite (ConnectedComponents ((top (U:Set P)) ⁻¹' retainedSet R m)) := by
  classical
  let S : Set U := (top (U:Set P)) ⁻¹' retainedSet R m
  let _ : ConnectedSpace U := original_top_connectedSpace R
  change Finite (ConnectedComponents S)
  by_cases hS : S = univ
  · have _ : PreconnectedSpace S := by
      rw [hS]
      exact isPreconnected_iff_preconnectedSpace.mp isPreconnected_univ
    infer_instance
  · let _ : LocallyPathConnectedSpace S := original_top_retained_locallyPathConnected R m
    let _ : Finite (ConnectedComponents (frontier S)) :=
      original_top_retained_frontier_finite_components R m
    exact FiniteClosedComponents.finite_connectedComponents
      ((original_retention_topology R m).1.preimage (top (U:Set P)).continuous)
      hS (fun _ => isOpen_connectedComponent)

/-- Intrinsic component equality in the actual physical trace implies a real
path in that SAME physical trace, using its now-proved local path topology. -/
theorem original_top_component_eq_joined
    (x y : (top (U:Set P)) ⁻¹' retainedSet R m)
    (hxy : connectedComponent x = connectedComponent y) :
    JoinedIn ((top (U:Set P)) ⁻¹' retainedSet R m) x.val y.val := by
  let _ : LocallyPathConnectedSpace ((top (U:Set P)) ⁻¹' retainedSet R m) :=
    original_top_retained_locallyPathConnected R m
  exact (joinedIn_iff_joined x.property y.property).mpr
    ((connectedComponent_eq_iff_joined x y).mp hxy)

end Poincare4D.ActualFiniteBoundaryComponentSelection
