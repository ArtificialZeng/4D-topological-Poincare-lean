import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OrderedCellProtection
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.DerivedHandlePair

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection EdwardsKirbyDerivedHandlePair

namespace DS053OrderedCellTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership form of the original lower-face trace. -/
theorem mem_lowerTrace {K : Geometry.SimplicialComplex ℝ E} {s : Finset E} {x : E} :
    x ∈ lowerTrace K s ↔
      x ∈ cell K s ∧ ∃ t : Finset E, t.Nonempty ∧ t ⊂ s ∧ x ∈ cell K t := by
  unfold lowerTrace
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp h2
    obtain ⟨⟨hne, hlt⟩, hxt⟩ := Set.mem_iUnion.mp ht
    exact ⟨h1, t, hne, hlt, hxt⟩
  · rintro ⟨h1, t, hne, hlt, hxt⟩
    exact ⟨h1, Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨⟨hne, hlt⟩, hxt⟩⟩⟩

/-- Membership form of the original protected carrier. -/
theorem mem_protectedCarrier {S L : Geometry.SimplicialComplex ℝ E} {n : ℕ}
    {e : Fin n ≃ ↥(S.faces \ L.faces)} {R : Geometry.SimplicialComplex ℝ E} {D : Set E}
    {m : ℕ} {x : E} :
    x ∈ protectedCarrier S L e R D m ↔
      x ∈ D ∨ ∃ t : Finset E, t ∈ previousFaces S L e m ∧ x ∈ cell R t := by
  unfold protectedCarrier
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp h
      exact Or.inr ⟨t, ht, hxt⟩
  · rintro (h | ⟨t, ht, hxt⟩)
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨t, ht, hxt⟩)

/-- The exact attaching trace of the next original ordered cell: intersecting the
new cell with the previously processed protected carrier gives precisely the
proper-face trace of the new cell. -/
theorem cell_inter_protectedCarrier_eq_lowerTrace
    (R S L : Geometry.SimplicialComplex ℝ E)
    (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
    {n : ℕ} (e : Fin n ≃ ↥(S.faces \ L.faces))
    (he : Monotone fun j => (e j).val.card)
    (i : Fin n) (D : Set E)
    (hAD : Disjoint (cell R (e i).val) D) :
    cell R (e i).val ∩ protectedCarrier S L e R D i.val =
      lowerTrace R (e i).val := by
  classical
  have hsR : (e i).val ∈ R.faces := hSR (e i).property.1
  apply Subset.antisymm
  · intro x hx
    rw [mem_lowerTrace]
    rw [Set.mem_inter_iff] at hx
    obtain ⟨hxs, hxP⟩ := hx
    rw [mem_protectedCarrier] at hxP
    rcases hxP with hxD | ⟨t, htprev, hxt⟩
    · exact ((Set.disjoint_left.mp hAD) hxs hxD).elim
    · have htS : t ∈ S.faces := previousFaces_subset S L e hLS i.val htprev
      have htR : t ∈ R.faces := hSR htS
      have hnoco : ¬((e i).val ⊆ t) := previousFaces_no_coface S L e he i t htprev
      have hsub : t ⊆ (e i).val := by
        rcases subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter R hsR htR
          ⟨x, hxs, hxt⟩ with h | h
        · exact absurd h hnoco
        · exact h
      have hne : t ≠ (e i).val := fun h => hnoco (h ▸ le_rfl)
      exact ⟨hxs, t, R.nonempty_of_mem_faces htR,
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩, hxt⟩
  · intro x hx
    rw [mem_lowerTrace] at hx
    rw [Set.mem_inter_iff]
    obtain ⟨hxs, t, hne, hlt, hxt⟩ := hx
    refine ⟨hxs, ?_⟩
    rw [mem_protectedCarrier]
    exact Or.inr ⟨t, proper_faces_previous S L e he i hne hlt, hxt⟩

/-- First adjoining input: the trace is contained in the protected carrier. -/
theorem lowerTrace_subset_protectedCarrier
    (R S L : Geometry.SimplicialComplex ℝ E)
    (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
    {n : ℕ} (e : Fin n ≃ ↥(S.faces \ L.faces))
    (he : Monotone fun j => (e j).val.card)
    (i : Fin n) (D : Set E)
    (hAD : Disjoint (cell R (e i).val) D) :
    lowerTrace R (e i).val ⊆ protectedCarrier S L e R D i.val := by
  intro x hx
  rw [← cell_inter_protectedCarrier_eq_lowerTrace R S L hSR hLS e he i D hAD] at hx
  rw [Set.mem_inter_iff] at hx
  exact hx.2

/-- Second adjoining input: the cell intersected with the protected carrier is
contained in the trace (the reverse inclusion of the equality). -/
theorem derivedNeighborhoodCell_inter_protectedCarrier_subset_lowerTrace
    (R S L : Geometry.SimplicialComplex ℝ E)
    (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
    {n : ℕ} (e : Fin n ≃ ↥(S.faces \ L.faces))
    (he : Monotone fun j => (e j).val.card)
    (i : Fin n) (D : Set E)
    (hAD : Disjoint (cell R (e i).val) D) :
    (derivedNeighborhoodCell R (e i).val).space ∩
        protectedCarrier S L e R D i.val ⊆ lowerTrace R (e i).val := by
  intro x hx
  change x ∈ cell R (e i).val ∩ protectedCarrier S L e R D i.val at hx
  rw [cell_inter_protectedCarrier_eq_lowerTrace R S L hSR hLS e he i D hAD] at hx
  exact hx

end DS053OrderedCellTrace
#print axioms DS053OrderedCellTrace.cell_inter_protectedCarrier_eq_lowerTrace
#print axioms DS053OrderedCellTrace.lowerTrace_subset_protectedCarrier
#print axioms DS053OrderedCellTrace.derivedNeighborhoodCell_inter_protectedCarrier_subset_lowerTrace
