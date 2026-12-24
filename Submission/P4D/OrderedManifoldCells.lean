import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OrderedCellProtection
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.DerivedHandlePair
import Submission.P4D.Poincare4D.BasicTopology

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Poincare4D
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection

namespace LashofOrderedManifoldCells
variable {M : Type*} [TopologicalSpace M]
  (R S L : Geometry.SimplicialComplex ℝ Euclidean4) {n : ℕ}
  (order : Fin n ≃ ↥(S.faces \ L.faces))
  (c : OpenPartialHomeomorph Euclidean4 M) (D : Set M)

/-- The original closed old domain and precisely the previous original cells,
mapped by the actual original manifold chart. -/
def manifoldCarrier (m : ℕ) : Set M :=
  D ∪ c '' (⋃ t ∈ previousFaces S L order m, cell R t)

theorem manifoldCarrier_eq_image_protected (m : ℕ) :
    manifoldCarrier R S L order c D m =
      D ∪ c '' protectedCarrier S L order R ∅ m := by
  simp [manifoldCarrier, protectedCarrier]

theorem previous_cells_subset_source (hLS : L.faces ⊆ S.faces)
    (hCell : ∀ t ∈ S.faces, cell R t ⊆ c.source) (m : ℕ) :
    (⋃ t ∈ previousFaces S L order m, cell R t) ⊆ c.source := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
  exact hCell t (previousFaces_subset S L order hLS m ht) hxt

theorem isCompact_image_previous [Finite R.faces]
    (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
    (hCell : ∀ t ∈ S.faces, cell R t ⊆ c.source) (m : ℕ) :
    IsCompact (c '' (⋃ t ∈ previousFaces S L order m, cell R t)) := by
  have hfin : (previousFaces S L order m).Finite :=
    (Set.toFinite R.faces).subset ((previousFaces_subset S L order hLS m).trans hSR)
  exact (hfin.isCompact_biUnion (fun t _ => isCompact_cell R t)).image_of_continuousOn
    (c.continuousOn.mono (previous_cells_subset_source R S L order c hLS hCell m))

theorem isClosed_manifoldCarrier [T2Space M] [Finite R.faces]
    (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
    (hCell : ∀ t ∈ S.faces, cell R t ⊆ c.source) (hD : IsClosed D) (m : ℕ) :
    IsClosed (manifoldCarrier R S L order c D m) :=
  hD.union (isCompact_image_previous R S L order c hSR hLS hCell m).isClosed

theorem manifoldCarrier_succ (i : Fin n) :
    manifoldCarrier R S L order c D (i.val + 1) =
      manifoldCarrier R S L order c D i.val ∪ c '' cell R (order i).val := by
  rw [manifoldCarrier_eq_image_protected, protectedCarrier_succ, image_union,
    ← union_assoc, ← manifoldCarrier_eq_image_protected]

theorem manifoldCarrier_zero :
    manifoldCarrier R S L order c D 0 = D ∪ c '' (⋃ t ∈ L.faces, cell R t) := by
  rw [manifoldCarrier, previousFaces_zero]

theorem manifoldCarrier_zero_of_initial
    (hInitial : c '' (⋃ t ∈ L.faces, cell R t) ⊆ D) :
    manifoldCarrier R S L order c D 0 = D := by
  rw [manifoldCarrier_zero, union_eq_self_of_subset_right hInitial]

theorem manifoldCarrier_last (hLS : L.faces ⊆ S.faces) :
    manifoldCarrier R S L order c D n = D ∪ c '' (⋃ t ∈ S.faces, cell R t) := by
  rw [manifoldCarrier, previousFaces_last S L order hLS]

theorem original_subset_manifoldCarrier (m : ℕ) :
    D ⊆ manifoldCarrier R S L order c D m := subset_union_left

theorem manifoldCarrier_mono : Monotone (manifoldCarrier R S L order c D) := by
  intro a b hab
  rw [manifoldCarrier_eq_image_protected, manifoldCarrier_eq_image_protected]
  exact union_subset_union_right _ (image_mono
    (protectedCarrier_mono S L order R ∅ hab))

theorem final_manifoldCarrier_covers (hLS : L.faces ⊆ S.faces) {C : Set Euclidean4}
    (hC : C ⊆ ⋃ t ∈ S.faces, cell R t) :
    c '' C ⊆ manifoldCarrier R S L order c D n := by
  rw [manifoldCarrier_last R S L order c D hLS]
  exact (image_mono hC).trans subset_union_right

end LashofOrderedManifoldCells
#print axioms LashofOrderedManifoldCells.manifoldCarrier_eq_image_protected
#print axioms LashofOrderedManifoldCells.previous_cells_subset_source
#print axioms LashofOrderedManifoldCells.isCompact_image_previous
#print axioms LashofOrderedManifoldCells.isClosed_manifoldCarrier
#print axioms LashofOrderedManifoldCells.manifoldCarrier_succ
#print axioms LashofOrderedManifoldCells.manifoldCarrier_zero
#print axioms LashofOrderedManifoldCells.manifoldCarrier_zero_of_initial
#print axioms LashofOrderedManifoldCells.manifoldCarrier_last
#print axioms LashofOrderedManifoldCells.original_subset_manifoldCarrier
#print axioms LashofOrderedManifoldCells.manifoldCarrier_mono
#print axioms LashofOrderedManifoldCells.final_manifoldCarrier_covers
