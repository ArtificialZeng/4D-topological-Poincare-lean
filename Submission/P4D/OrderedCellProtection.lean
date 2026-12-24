import Submission.P4D.Port436
import Submission.P4D.FiniteCellSelection
import Submission.P4D.RelativeFaceOrder

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyCellSelection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (S L : Geometry.SimplicialComplex ℝ E) {n : ℕ}
  (e : Fin n ≃ ↥(S.faces \ L.faces))

/-- The initial fixed subcomplex and precisely the already processed faces. -/
def previousFaces (m : ℕ) : Set (Finset E) :=
  L.faces ∪ {t | ∃ j : Fin n, j.val < m ∧ (e j).val = t}

theorem previousFaces_subset (hLS : L.faces ⊆ S.faces) (m : ℕ) :
    previousFaces S L e m ⊆ S.faces := by
  rintro t (ht | ⟨j, _, rfl⟩)
  · exact hLS ht
  · exact (e j).property.1

theorem previousFaces_zero : previousFaces S L e 0 = L.faces := by
  ext t
  simp [previousFaces]

theorem previousFaces_last (hLS : L.faces ⊆ S.faces) :
    previousFaces S L e n = S.faces := by
  apply Subset.antisymm (previousFaces_subset S L e hLS n)
  intro t ht
  by_cases htL : t ∈ L.faces
  · exact Or.inl htL
  · let a : ↥(S.faces \ L.faces) := ⟨t, ht, htL⟩
    exact Or.inr ⟨e.symm a, (e.symm a).isLt,
      congrArg Subtype.val (e.apply_symm_apply a)⟩

theorem previousFaces_succ (i : Fin n) :
    previousFaces S L e (i.val + 1) = insert (e i).val (previousFaces S L e i.val) := by
  ext t
  constructor
  · rintro (ht | ⟨j, hj, hji⟩)
    · exact Or.inr (Or.inl ht)
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
      · exact Or.inr (Or.inr ⟨j, hlt, hji⟩)
      · exact Or.inl (hji.symm.trans (congrArg (fun k => (e k).val) (Fin.ext heq)))
  · rintro (rfl | ht | ⟨j, hj, hji⟩)
    · exact Or.inr ⟨i, Nat.lt_succ_self _, rfl⟩
    · exact Or.inl ht
    · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hji⟩

theorem previousFaces_no_coface (he : Monotone fun i => (e i).val.card) (i : Fin n) :
    ∀ t ∈ previousFaces S L e i.val, ¬(e i).val ⊆ t := by
  intro t ht hst
  rcases ht with ht | ⟨j, hj, rfl⟩
  · exact no_coface_in_fixed_subcomplex S L (e i).property.1 (e i).property.2 ht hst
  · have hcard : (e j).val.card ≤ (e i).val.card := he (Nat.le_of_lt hj)
    have heq : (e i).val = (e j).val := Finset.eq_of_subset_of_card_le hst hcard
    have hij : i = j := e.injective (Subtype.ext heq)
    exact (Nat.ne_of_lt hj) (congrArg Fin.val hij.symm)

theorem proper_faces_previous (he : Monotone fun i => (e i).val.card) (i : Fin n)
    {t : Finset E} (ht : t.Nonempty) (hti : t ⊂ (e i).val) :
    t ∈ previousFaces S L e i.val := by
  classical
  by_cases htL : t ∈ L.faces
  · exact Or.inl htL
  · have htS := S.down_closed (e i).property.1 hti.le ht
    let a : ↥(S.faces \ L.faces) := ⟨t, htS, htL⟩
    refine Or.inr ⟨e.symm a, ?_, congrArg Subtype.val (e.apply_symm_apply a)⟩
    by_contra hnot
    have hc := he (Nat.le_of_not_gt hnot)
    dsimp only at hc
    rw [e.apply_symm_apply] at hc
    exact (Finset.card_lt_card hti).not_ge hc

def protectedCarrier (R : Geometry.SimplicialComplex ℝ E) (D : Set E) (m : ℕ) : Set E :=
  D ∪ ⋃ t ∈ previousFaces S L e m, cell R t

theorem protectedCarrier_zero (R : Geometry.SimplicialComplex ℝ E) (D : Set E) :
    protectedCarrier S L e R D 0 = D ∪ ⋃ t ∈ L.faces, cell R t := by
  rw [protectedCarrier, previousFaces_zero]

theorem protectedCarrier_succ (R : Geometry.SimplicialComplex ℝ E) (D : Set E)
    (i : Fin n) :
    protectedCarrier S L e R D (i.val + 1) =
      protectedCarrier S L e R D i.val ∪ cell R (e i).val := by
  simp only [protectedCarrier, previousFaces_succ]
  ext x
  simp only [mem_union, mem_iUnion, mem_insert_iff]
  constructor
  · rintro (hx | ⟨t, ht | ht, hxt⟩)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (ht ▸ hxt)
    · exact Or.inl (Or.inr ⟨t, ht, hxt⟩)
  · rintro ((hx | ⟨t, ht, hxt⟩) | hx)
    · exact Or.inl hx
    · exact Or.inr ⟨t, Or.inr ht, hxt⟩
    · exact Or.inr ⟨(e i).val, Or.inl rfl, hx⟩

theorem protectedCarrier_last (R : Geometry.SimplicialComplex ℝ E) (D : Set E)
    (hLS : L.faces ⊆ S.faces) :
    protectedCarrier S L e R D n = D ∪ ⋃ t ∈ S.faces, cell R t := by
  rw [protectedCarrier, previousFaces_last S L e hLS]

theorem protectedCarrier_zero_subset (R : Geometry.SimplicialComplex ℝ E)
    {D V : Set E} (hDV : D ⊆ V) (hLR : L.faces ⊆ R.faces)
    (hLV : ∀ t ∈ L.faces, stars R t ⊆ V) :
    protectedCarrier S L e R D 0 ⊆ V := by
  rw [protectedCarrier_zero]
  refine union_subset hDV ?_
  intro x hx
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
  exact hLV t ht (cell_subset_stars R (hLR ht) hxt)

theorem isCompact_cell (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (t : Finset E) : IsCompact (cell R t) :=
  (derivedNeighborhoodCell_faces_finite R t).isCompact_biUnion
    (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)

theorem isClosed_protectedCarrier (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    {D : Set E} (hD : IsClosed D) (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
    (m : ℕ) : IsClosed (protectedCarrier S L e R D m) := by
  have hfin : (previousFaces S L e m).Finite :=
    (Set.toFinite R.faces).subset ((previousFaces_subset S L e hLS m).trans hSR)
  exact hD.union (hfin.isCompact_biUnion (fun t _ => isCompact_cell R t)).isClosed

theorem original_subset_protectedCarrier (R : Geometry.SimplicialComplex ℝ E)
    (D : Set E) (m : ℕ) : D ⊆ protectedCarrier S L e R D m := subset_union_left

theorem protectedCarrier_mono (R : Geometry.SimplicialComplex ℝ E) (D : Set E) :
    Monotone (protectedCarrier S L e R D) := by
  intro a b hab x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    refine Or.inr (mem_iUnion₂.mpr ⟨t, ?_, hxt⟩)
    rcases ht with ht | ⟨j, hj, rfl⟩
    · exact Or.inl ht
    · exact Or.inr ⟨j, hj.trans_le hab, rfl⟩

theorem final_protectedCarrier_covers (R : Geometry.SimplicialComplex ℝ E)
    (D : Set E) (hLS : L.faces ⊆ S.faces) {C : Set E}
    (hC : C ⊆ ⋃ t ∈ S.faces, cell R t) : C ⊆ protectedCarrier S L e R D n := by
  rw [protectedCarrier_last S L e R D hLS]
  exact hC.trans subset_union_right

end EdwardsKirbyCellSelection
