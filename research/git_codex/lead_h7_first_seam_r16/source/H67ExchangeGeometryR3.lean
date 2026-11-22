import H7SFrameR3

/-! Set exchange and transport of the unchanged marked side. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
namespace Poincare4D.H67.R3

open Section10Skeleton Section10H6

variable {P : Type} [TopologicalSpace P] {U : Opens P}

/-- Exactly the side points that survive the literal closed subtraction and addition. -/
def SideRetentionLeaf (pre : RelTriad U) (removed added : Set (W U)) : Prop :=
  pre.side ⊆ exchangedCarrier pre.carrier removed added

theorem sideRetention_of_removed_off_side (pre : RelTriad U) (removed added : Set (W U))
    (h : Disjoint pre.side removed) : SideRetentionLeaf pre removed added := by
  intro x hx
  exact Or.inl (subset_closure ⟨pre.side_in hx, disjoint_left.mp h hx⟩)

/-- Mark only the two new ends. Their restrictions to the retained side
are the original endpoint reads. Interior face geometry is independent of the side chart. -/
structure ExchangeFaceData (pre : RelTriad U) (S : Set (W U)) where
  lower : Set (W U)
  upper : Set (W U)
  lower_compact : IsCompact lower
  upper_compact : IsCompact upper
  lower_in : lower ⊆ S
  upper_in : upper ⊆ S
  lower_on_side : ∀ x ∈ pre.side, x ∈ lower ↔ x ∈ pre.lower
  upper_on_side : ∀ x ∈ pre.side, x ∈ upper ↔ x ∈ pre.upper

variable [T2Space P]

theorem compact_exchangedCarrier (pre : RelTriad U) (removed added : Set (W U))
    (hAdded : IsCompact added) : IsCompact (exchangedCarrier pre.carrier removed added) :=
  (pre.compact.of_isClosed_subset isClosed_closure
    (closure_minimal sdiff_subset pre.compact.isClosed)).union hAdded

/-- The side chart, edge and their ambient coordinates are copied literally. -/
def exchangeTriad (pre : RelTriad U) (removed added : Set (W U)) (hAdded : IsCompact added)
    (side : SideRetentionLeaf pre removed added)
    (faces : ExchangeFaceData pre (exchangedCarrier pre.carrier removed added)) : RelTriad U where
  carrier := exchangedCarrier pre.carrier removed added
  lower := faces.lower
  upper := faces.upper
  side := pre.side
  edge := pre.edge
  boundary := faces.lower ∪ pre.side ∪ faces.upper
  compact := compact_exchangedCarrier pre removed added hAdded
  lower_compact := faces.lower_compact
  upper_compact := faces.upper_compact
  side_compact := pre.side_compact
  lower_in := faces.lower_in
  upper_in := faces.upper_in
  side_in := side
  boundary_eq := rfl
  edge_eq := by
    rw [pre.edge_eq]
    ext x
    exact ⟨fun h => ⟨h.1, (faces.lower_on_side x h.1).mpr h.2⟩,
      fun h => ⟨h.1, (faces.lower_on_side x h.1).mp h.2⟩⟩
  side_chart := pre.side_chart
  side_lower x := (faces.lower_on_side x x.property).trans (pre.side_lower x)
  side_upper x := (faces.upper_on_side x x.property).trans (pre.side_upper x)

theorem exchangeTriad_side_chart (pre : RelTriad U) (removed added : Set (W U))
    (hAdded : IsCompact added) (side : SideRetentionLeaf pre removed added)
    (faces : ExchangeFaceData pre (exchangedCarrier pre.carrier removed added))
    (x : (exchangeTriad pre removed added hAdded side faces).side) (hx : x.val ∈ pre.side) :
    H2R5PortH6.sideCoordinate (exchangeTriad pre removed added hAdded side faces) x =
      H2R5PortH6.sideCoordinate pre ⟨x.val,hx⟩ := rfl

theorem sideRetention_necessary (pre Z : RelTriad U) (removed added : Set (W U))
    (hCarrier : Z.carrier = exchangedCarrier pre.carrier removed added)
    (hSide : Z.side = pre.side) : SideRetentionLeaf pre removed added := by
  rw [SideRetentionLeaf, ← hCarrier, ← hSide]
  exact Z.side_in

/-- The point read from the actual crossing chart lies on both marked spheres. -/
theorem keptPoint_on_spheres {Z : RelTriad U} (D : CancellingPresentation Z)
    (k : Fin D.three) :
    D.keptPoint k ∈ D.attachingSphere k ∩ D.beltSphere (D.matching k) := by
  refine ⟨⟨D.across k (CompactTriadInterface.zeroDisk 2), rfl⟩,
    ⟨D.along k (CompactTriadInterface.zeroDisk 2), ?_⟩⟩
  exact (D.crossing k (CompactTriadInterface.zeroDisk 2) (CompactTriadInterface.zeroDisk 2)).symm

end Poincare4D.H67.R3
