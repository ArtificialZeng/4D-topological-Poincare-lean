import H1I2NetPairMaps
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- An identity-off-finitely-many-compact-edges comparison preserves Inv1,
provided every target component meets the image of the comparison. -/
theorem inv1_attachment_map {ι : Type} [Finite ι] (X : Set (W U))
    (hX : IsClosed X) (E F : ι → Set (W U)) (hE : ∀ i, IsCompact (E i))
    (f : C((X ∪ ⋃ i, E i : Set (W U)),(X ∪ ⋃ i, F i : Set (W U))))
    (hfix : ∀ z, z.val ∈ X → (f z).val = z.val)
    (hreach : ∀ y, ∃ z, Joined (f z) y)
    (hInv : Inv1 (X ∪ ⋃ i, E i)) : Inv1 (X ∪ ⋃ i, F i) := by
  intro y hy
  obtain ⟨z, hz⟩ := hreach y
  have hG : IsClosed (X ∪ ⋃ i, E i) := hX.union (isCompact_iUnion hE).isClosed
  have hL : IsCompact ((Subtype.val '' connectedComponent y) ∪ ⋃ i, E i) :=
    (hy.image continuous_subtype_val).union (isCompact_iUnion hE)
  have hclosed : IsClosed ((Subtype.val : (X ∪ ⋃ i, E i : Set (W U)) → W U) ''
      connectedComponent z) := hG.isClosedMap_subtype_val _ isClosed_connectedComponent
  apply hInv z
  apply Subtype.isCompact_iff.mpr
  apply hL.of_isClosed_subset hclosed
  rintro w ⟨u, hu, rfl⟩
  rcases u.property with hx | hEdge
  · apply Or.inl
    have hfu : f u ∈ connectedComponent (f z) :=
      f.continuous.image_connectedComponent_subset z ⟨u,hu,rfl⟩
    have heq : connectedComponent (f z) = connectedComponent y :=
      connectedComponent_eq (pathComponent_subset_component (f z) hz)
    exact ⟨f u, heq ▸ hfu, hfix u hx⟩
  · exact Or.inr hEdge
end Poincare4D.H1.Handle.H1I2
