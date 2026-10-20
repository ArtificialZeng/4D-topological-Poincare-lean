import PhysicalForestConnectivity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualPhysicalForestConnectivity
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualFiniteBoundaryComponentSelection

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) {m n : ℕ} (hmn : m ≤ n)

/-- Internally finite actual bottom star-edge index, with middle-connected
edges removed. The same original stage order supplies all inclusions. -/
def bottomForestEdges : Finset
    (ConnectedComponents (physicalTrace R (bottom (U:Set P)) n) ×
      ConnectedComponents (physicalTrace R (bottom (U:Set P)) n)) := by
  let _ := original_bottom_component_index_finite R n
  exact retainedStarEdges R (bottom (U:Set P)) hmn

/-- The actual U-valued top counterpart. -/
def topForestEdges : Finset
    (ConnectedComponents (physicalTrace R (top (U:Set P)) n) ×
      ConnectedComponents (physicalTrace R (top (U:Set P)) n)) := by
  let _ := original_top_component_index_finite R n
  exact retainedStarEdges R (top (U:Set P)) hmn

/-- Every selected actual bottom edge is non-loop, lies in one deep-W
component, and crosses distinct middle physical components. -/
theorem original_bottom_forest_edges_spec (edge : ↑(bottomForestEdges R hmn)) :
    edge.val.1 ≠ edge.val.2 ∧
    physicalComponentToW R (bottom (U:Set P)) n edge.val.1 =
      physicalComponentToW R (bottom (U:Set P)) n edge.val.2 ∧
    physicalComponentToMiddle R (bottom (U:Set P)) hmn edge.val.1 ≠
      physicalComponentToMiddle R (bottom (U:Set P)) hmn edge.val.2 := by
  let _ := original_bottom_component_index_finite R n
  exact ⟨(retainedStarEdges_spec R (bottom (U:Set P)) hmn edge).1,
    (retainedStarEdges_spec R (bottom (U:Set P)) hmn edge).2,
    ((mem_retainedStarEdges R (bottom (U:Set P)) hmn _ _).mp edge.property).2⟩

/-- Top edge geometry has the same exact component constraints and stays U-valued. -/
theorem original_top_forest_edges_spec (edge : ↑(topForestEdges R hmn)) :
    edge.val.1 ≠ edge.val.2 ∧
    physicalComponentToW R (top (U:Set P)) n edge.val.1 =
      physicalComponentToW R (top (U:Set P)) n edge.val.2 ∧
    physicalComponentToMiddle R (top (U:Set P)) hmn edge.val.1 ≠
      physicalComponentToMiddle R (top (U:Set P)) hmn edge.val.2 := by
  let _ := original_top_component_index_finite R n
  exact ⟨(retainedStarEdges_spec R (top (U:Set P)) hmn edge).1,
    (retainedStarEdges_spec R (top (U:Set P)) hmn edge).2,
    ((mem_retainedStarEdges R (top (U:Set P)) hmn _ _).mp edge.property).2⟩

/-- ACTUAL original bottom consumer: the finite forest's realized edges suffice
for all deep points in the same deep-W component. Finite components and both
physical local path topologies are proved inputs discharged internally. The
edge paths remain explicit later halfhandle geometry, not assumed global π₀. -/
theorem original_bottom_forest_connectivity
    {T : Set P} (hT : physicalTrace R (bottom (U:Set P)) m ⊆ T)
    (p q : ↑(bottomForestEdges R hmn) → physicalTrace R (bottom (U:Set P)) n)
    (hp : ∀ edge, ConnectedComponents.mk (p edge) = edge.val.1)
    (hq : ∀ edge, ConnectedComponents.mk (q edge) = edge.val.2)
    (hedge : ∀ edge, JoinedIn T (p edge).val (q edge).val)
    (x y : physicalTrace R (bottom (U:Set P)) n)
    (hxy : physicalComponentToW R (bottom (U:Set P)) n (ConnectedComponents.mk x) =
      physicalComponentToW R (bottom (U:Set P)) n (ConnectedComponents.mk y)) :
    JoinedIn T x.val y.val := by
  let _ := original_bottom_component_index_finite R n
  let _ : LocallyPathConnectedSpace (physicalTrace R (bottom (U:Set P)) n) :=
    original_bottom_retained_locallyPathConnected R n
  let _ : LocallyPathConnectedSpace (physicalTrace R (bottom (U:Set P)) m) :=
    original_bottom_retained_locallyPathConnected R m
  exact physical_forest_connectivity R (bottom (U:Set P)) hmn hT p q hp hq hedge x y hxy

/-- ACTUAL original top consumer with both endpoint and path ambient spaces U.
It neither replaces the top by P nor infers deep-W equality from middle equality. -/
theorem original_top_forest_connectivity
    {T : Set U} (hT : physicalTrace R (top (U:Set P)) m ⊆ T)
    (p q : ↑(topForestEdges R hmn) → physicalTrace R (top (U:Set P)) n)
    (hp : ∀ edge, ConnectedComponents.mk (p edge) = edge.val.1)
    (hq : ∀ edge, ConnectedComponents.mk (q edge) = edge.val.2)
    (hedge : ∀ edge, JoinedIn T (p edge).val (q edge).val)
    (x y : physicalTrace R (top (U:Set P)) n)
    (hxy : physicalComponentToW R (top (U:Set P)) n (ConnectedComponents.mk x) =
      physicalComponentToW R (top (U:Set P)) n (ConnectedComponents.mk y)) :
    JoinedIn T x.val y.val := by
  let _ := original_top_component_index_finite R n
  let _ : LocallyPathConnectedSpace (physicalTrace R (top (U:Set P)) n) :=
    original_top_retained_locallyPathConnected R n
  let _ : LocallyPathConnectedSpace (physicalTrace R (top (U:Set P)) m) :=
    original_top_retained_locallyPathConnected R m
  exact physical_forest_connectivity R (top (U:Set P)) hmn hT p q hp hq hedge x y hxy

end Poincare4D.ActualPhysicalForestConnectivity
