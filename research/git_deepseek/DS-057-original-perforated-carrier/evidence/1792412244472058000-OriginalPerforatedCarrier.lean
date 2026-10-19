import OrderedManifoldCells
import OrderedManifoldCellOverlap
import OrderedCellTrace
import LowIndexCut
import OriginalTopcellHoleFamily

noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection EdwardsKirbyDerivedHandlePair LashofOrderedManifoldCells

namespace DS057OriginalPerforatedCarrier

/-- The selected original top faces: relative faces of cardinality five. -/
def TopFaces (S L : Geometry.SimplicialComplex ℝ Euclidean4) : Set (Finset Euclidean4) :=
  {s | s ∈ S.faces ∧ s ∉ L.faces ∧ s.card = 5}

/-- The index of a selected top face in the actual order. -/
noncomputable def topIndex {S L : Geometry.SimplicialComplex ℝ Euclidean4} {n : ℕ}
    (order : Fin n ≃ ↥(S.faces \ L.faces)) (s : TopFaces S L) : Fin n :=
  order.symm ⟨s.val, s.property.1, s.property.2.1⟩

theorem topIndex_val {S L : Geometry.SimplicialComplex ℝ Euclidean4} {n : ℕ}
    (order : Fin n ≃ ↥(S.faces \ L.faces)) (s : TopFaces S L) :
    (order (topIndex order s)).val = s.val :=
  congrArg Subtype.val (order.apply_symm_apply _)

/-- The original lower trace of a selected top face is exactly its intersection with
the low-prefix carrier.  This is independent of the top-cell charts `c` and the radii
`ρ`: it only uses the actual order, the DS054 cut and the actual whole cells. -/
theorem carrier_inter_top_cell
    {M : Type*} [TopologicalSpace M]
    (R S L : Geometry.SimplicialComplex ℝ Euclidean4)
    (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
    {n : ℕ} (order : Fin n ≃ ↥(S.faces \ L.faces))
    (he : Monotone fun j => (order j).val.card)
    (m : ℕ)
    (hcut : ∀ i : Fin n, i.val < m ↔ (order i).val.card ≤ 4)
    (χ : OpenPartialHomeomorph Euclidean4 M) (D : Set M)
    (hCell : ∀ t ∈ S.faces, cell R t ⊆ χ.source)
    (hDisj : ∀ i : Fin n, Disjoint (χ '' cell R (order i).val) D)
    (s : TopFaces S L) :
    manifoldCarrier R S L order χ D m ∩ (χ '' cell R s.val) =
      χ '' lowerTrace R s.val := by
  classical
  set i := topIndex order s with hi
  have hival : (order i).val = s.val := topIndex_val order s
  have hcard5 : (order i).val.card = 5 := by rw [hival]; exact s.property.2.2
  have hige : m ≤ i.val := by
    by_contra hlt
    rw [not_le] at hlt
    have h4 : (order i).val.card ≤ 4 := (hcut i).mp hlt
    omega
  have hDisji : Disjoint (χ '' cell R (order i).val) D := hDisj i
  have hmono : manifoldCarrier R S L order χ D m ⊆ manifoldCarrier R S L order χ D i.val :=
    manifoldCarrier_mono R S L order χ D hige
  apply Subset.antisymm
  · intro y hy
    rw [Set.mem_inter_iff] at hy
    have hmem : y ∈ manifoldCarrier R S L order χ D i.val ∩ (χ '' cell R s.val) :=
      ⟨hmono hy.1, hy.2⟩
    have hmem' : y ∈ manifoldCarrier R S L order χ D i.val ∩
        (χ '' cell R (order i).val) := by
      simpa only [hival] using hmem
    rw [manifoldCarrier_inter_cell R S L order χ D hSR hLS he hCell i hDisji] at hmem'
    simpa only [hival] using hmem'
  · intro y hy
    rw [Set.mem_inter_iff]
    constructor
    · obtain ⟨x, hx, rfl⟩ := hy
      unfold lowerTrace at hx
      obtain ⟨hxcell, hxU⟩ := hx
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hxU
      obtain ⟨⟨htne, htsub⟩, hxt⟩ := Set.mem_iUnion.mp ht
      have htS : t ∈ S.faces := S.down_closed s.property.1 htsub.le htne
      have htprev : t ∈ previousFaces S L order m := by
        by_cases htL : t ∈ L.faces
        · exact Or.inl htL
        · have htcard : t.card ≤ 4 := by
            have h1 : t.card < s.val.card := Finset.card_lt_card htsub
            rw [s.property.2.2] at h1
            omega
          let a : ↥(S.faces \ L.faces) := ⟨t, htS, htL⟩
          have hja : (order (order.symm a)).val = t :=
            congrArg Subtype.val (order.apply_symm_apply a)
          have hjlow : (order.symm a).val < m := by
            rw [hcut (order.symm a)]
            rw [hja]
            exact htcard
          exact Or.inr ⟨order.symm a, hjlow, hja⟩
      rw [manifoldCarrier]
      refine Or.inr ⟨x, ?_, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨t, htprev, hxt⟩
    · obtain ⟨x, hx, rfl⟩ := hy
      unfold lowerTrace at hx
      exact Set.mem_image_of_mem _ (inter_subset_left hx)

#print axioms DS057OriginalPerforatedCarrier.carrier_inter_top_cell
