import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OrderedCellProtection

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set EdwardsKirbyCellSelection

namespace DS054LowIndexCut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (S L : Geometry.SimplicialComplex ℝ E) {n : ℕ}
  (e : Fin n ≃ ↥(S.faces \ L.faces))

/-- Once the prefix is exactly the indices of cardinality at most four, the original
protected-face set is the low-index union. -/
theorem previousFaces_eq_of_iff (m : ℕ)
    (hm : ∀ i : Fin n, i.val < m ↔ (e i).val.card ≤ 4) :
    previousFaces S L e m = L.faces ∪
      {t | t ∈ S.faces ∧ t ∉ L.faces ∧ t.card ≤ 4} := by
  ext t
  constructor
  · rintro (htL | ⟨j, hj, rfl⟩)
    · exact Or.inl htL
    · have hcard : (e j).val.card ≤ 4 := (hm j).mp hj
      exact Or.inr ⟨(e j).property.1, (e j).property.2, hcard⟩
  · rintro (htL | ⟨htS, htL, hcard⟩)
    · exact Or.inl htL
    · let a : ↥(S.faces \ L.faces) := ⟨t, htS, htL⟩
      have hval : (e (e.symm a)).val = t := congrArg Subtype.val (e.apply_symm_apply a)
      have hlt : (e.symm a).val < m := by
        apply (hm (e.symm a)).mpr
        rw [hval]
        exact hcard
      exact Or.inr ⟨e.symm a, hlt, hval⟩

/-- The actual finite low-index prefix of the relative order: all original relative
faces of cardinality at most four. -/
theorem exists_original_low_index_cut
    (he : Monotone fun j => (e j).val.card) :
    ∃ m : ℕ, m ≤ n ∧
      (∀ i : Fin n, i.val < m ↔ (e i).val.card ≤ 4) ∧
      previousFaces S L e m = L.faces ∪
        {t | t ∈ S.faces ∧ t ∉ L.faces ∧ t.card ≤ 4} := by
  classical
  by_cases h : ∃ i : Fin n, 4 < (e i).val.card
  · -- cut at the first index (in the finite set) whose face has cardinality above four
    let T : Finset (Fin n) := Finset.univ.filter fun i => 4 < (e i).val.card
    have hT : T.Nonempty := by
      obtain ⟨i, hi⟩ := h
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ : Fin n := T.min' hT
    have hi₀T : i₀ ∈ T := Finset.min'_mem T hT
    have hi₀ : 4 < (e i₀).val.card := (Finset.mem_filter.mp hi₀T).2
    have hmin_le : ∀ j : Fin n, 4 < (e j).val.card → i₀ ≤ j := by
      intro j hj
      exact Finset.min'_le T j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    have hiff : ∀ j : Fin n, j.val < i₀.val ↔ (e j).val.card ≤ 4 := by
      intro j
      constructor
      · intro hj
        by_contra hc
        rw [not_le] at hc
        have hle := hmin_le j hc
        rw [Fin.le_def] at hle
        omega
      · intro hcard
        by_contra hge
        rw [not_lt] at hge
        have hle : i₀ ≤ j := by rw [Fin.le_def]; exact hge
        have hmono : (e i₀).val.card ≤ (e j).val.card := he hle
        have hbig : 4 < (e j).val.card := lt_of_lt_of_le hi₀ hmono
        omega
    exact ⟨i₀.val, le_of_lt i₀.isLt, hiff, previousFaces_eq_of_iff S L e i₀.val hiff⟩
  · -- no original face has cardinality above four: the cut is everything
    refine ⟨n, le_rfl, ?_, ?_⟩
    · intro j
      constructor
      · intro _; by_contra hc; rw [not_le] at hc; exact h ⟨j, hc⟩
      · intro _; exact j.isLt
    · exact previousFaces_eq_of_iff S L e n (fun j => ⟨fun _ => by
        by_contra hc; rw [not_le] at hc; exact h ⟨j, hc⟩, fun _ => j.isLt⟩)

end DS054LowIndexCut
#print axioms DS054LowIndexCut.exists_original_low_index_cut
