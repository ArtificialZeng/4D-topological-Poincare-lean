import AmbientCellSelection
import RelativeFaceOrder
import DerivedCellRelativeComparison
import OrderedManifoldCellOverlap

/-! Target proposition only. No target proof or axiom is introduced. The
consumer imports test compatibility with root's canonical-name wrappers. -/
set_option autoImplicit false
open Set Poincare4D
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection

namespace DS055Specification
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  (c : OpenPartialHomeomorph Euclidean4 M)
  (D VM : Set M) (B C U : Set Euclidean4)

#check (∀ (_hD : IsClosed D) (_hVM : IsOpen VM) (_hDV : D ⊆ VM)
    (_hB : IsCompact B) (_hBS : B ⊆ c.source)
    (_hC : IsCompact C) (_hU : IsOpen U) (_hCU : C ⊆ U) (_hUB : U ⊆ B),
    ∃ R S L : Geometry.SimplicialComplex ℝ Euclidean4,
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 4 R ∧
      S.faces ⊆ R.faces ∧ L.faces ⊆ S.faces ∧
      C ⊆ ⋃ s ∈ S.faces, cell R s ∧
      (∀ s ∈ S.faces, cell R s ⊆ c.source ∩ B ∧
        s ∉ (boundaryComplex 4 R).faces ∧ 1 ≤ s.card ∧ s.card ≤ 5) ∧
      c '' (⋃ s ∈ L.faces, cell R s) ⊆ VM ∧
      (∀ s ∈ S.faces, s ∉ L.faces → Disjoint (c '' cell R s) D) ∧
      c '' C ⊆ c '' (⋃ s ∈ S.faces, cell R s) ∧
      ∃ (n : ℕ) (order : Fin n ≃ ↥(S.faces \ L.faces)),
        Monotone (fun i => (order i).val.card) : Prop)

#check (IsClosed (B ∩ c ⁻¹' D) : Prop)
#check (IsOpen (c.source ∩ c ⁻¹' VM) : Prop)
#check ContinuousOn.preimage_isClosed_of_isClosed
#check ContinuousOn.isOpen_inter_preimage
#check IsCompact.isClosed
#check exists_ambient_protected_cell_selection
#check exists_relative_face_order
#check cell_subset_stars
#check Set.Finite.to_subtype
#check LashofOrderedManifoldCells.isClosed_manifoldCarrier
#check LashofOrderedManifoldCells.manifoldCarrier_inter_cell

end DS055Specification
