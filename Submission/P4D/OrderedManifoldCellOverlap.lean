import Submission.P4D.Port436
import Submission.P4D.OrderedManifoldCells
import Submission.P4D.OrderedCellTrace

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The original Euclidean attaching equality, transported through the actual
injective chart source and adjoined to the actual old manifold domain. -/
noncomputable section
set_option autoImplicit false
open Set Topology Poincare4D
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection EdwardsKirbyDerivedHandlePair

namespace LashofOrderedManifoldCells
variable {M : Type*} [TopologicalSpace M]
  (R S L : Geometry.SimplicialComplex ℝ Euclidean4) {n : ℕ}
  (order : Fin n ≃ ↥(S.faces \ L.faces))
  (c : OpenPartialHomeomorph Euclidean4 M) (D : Set M)
  (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
  (he : Monotone fun j => (order j).val.card)
  (hCell : ∀ t ∈ S.faces, cell R t ⊆ c.source)

include hSR hLS he hCell

/-- The exact original lower trace is the whole old/new intersection.
Only the actual chart source is used for injectivity. -/
theorem manifoldCarrier_inter_cell (i : Fin n)
    (hDisj : Disjoint (c '' cell R (order i).val) D) :
    manifoldCarrier R S L order c D i.val ∩ c '' cell R (order i).val =
      c '' lowerTrace R (order i).val := by
  have hOriginal : (⋃ t ∈ previousFaces S L order i.val, cell R t) ∩
      cell R (order i).val = lowerTrace R (order i).val := by
    simpa only [protectedCarrier, empty_union, inter_comm] using
      DS053OrderedCellTrace.cell_inter_protectedCarrier_eq_lowerTrace R S L hSR hLS
        order he i ∅ (disjoint_empty _)
  have hImages :
      c '' (⋃ t ∈ previousFaces S L order i.val, cell R t) ∩
          c '' cell R (order i).val =
      c '' ((⋃ t ∈ previousFaces S L order i.val, cell R t) ∩
          cell R (order i).val) := by
    symm
    apply image_inter_on
    intro x hx y hy hxy
    exact c.injOn (hCell _ (order i).property.1 hx)
      (previous_cells_subset_source R S L order c hLS hCell i.val hy) hxy
  have hDI : D ∩ c '' cell R (order i).val = ∅ :=
    disjoint_iff_inter_eq_empty.mp hDisj.symm
  rw [manifoldCarrier, union_inter_distrib_right, hDI, empty_union, hImages, hOriginal]

/-- The actual entire attaching trace is already in the old manifold stage. -/
theorem image_lowerTrace_subset_manifoldCarrier (i : Fin n)
    (hDisj : Disjoint (c '' cell R (order i).val) D) :
    c '' lowerTrace R (order i).val ⊆ manifoldCarrier R S L order c D i.val := by
  rw [← manifoldCarrier_inter_cell R S L order c D hSR hLS he hCell i hDisj]
  exact inter_subset_left

end LashofOrderedManifoldCells
#print axioms LashofOrderedManifoldCells.manifoldCarrier_inter_cell
#print axioms LashofOrderedManifoldCells.image_lowerTrace_subset_manifoldCarrier
