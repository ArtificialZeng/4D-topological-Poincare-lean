import Submission.P4D.Port436
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.List.NodupEquivFin

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set

namespace EdwardsKirbyCellSelection

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Enumerate precisely the faces still requiring a deformation, including the
empty enumeration when the entire selected complex is already fixed. -/
theorem exists_relative_face_order (S L : Geometry.SimplicialComplex 𝕜 E)
    [Finite S.faces] :
    ∃ n : ℕ, ∃ e : Fin n ≃ ↥(S.faces \ L.faces),
      Monotone (fun i => (e i).val.card) ∧
      ∀ (i : Fin n) (t : Finset E), t.Nonempty → t ⊂ (e i).val →
        t ∈ L.faces ∨ ∃ j : Fin n, j < i ∧ (e j).val = t := by
  classical
  let A := S.faces \ L.faces
  have hAfin : A.Finite := (Set.toFinite S.faces).subset sdiff_subset
  let _ : Fintype A := hAfin.fintype
  let r : A → A → Prop := fun a b => a.val.card ≤ b.val.card
  let _ : Std.Total r := ⟨fun a b => le_total _ _⟩
  let _ : IsTrans A r := ⟨fun _ _ _ h h' => h.trans h'⟩
  let _ : Std.Refl r := ⟨fun _ => le_rfl⟩
  let l := (Finset.univ : Finset A).toList.mergeSort (r · ·)
  have hnd : l.Nodup := (Finset.nodup_toList _).mergeSort
  have hall (s : A) : s ∈ l :=
    (List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ s))
  let e := List.Nodup.getEquivOfForallMemList l hnd hall
  have hpair : l.Pairwise r := List.pairwise_mergeSort' r _
  have hmono : Monotone fun i => (e i).val.card := fun _ _ h => hpair.rel_get_of_le h
  refine ⟨l.length, e, hmono, ?_⟩
  intro i t ht hti
  by_cases htL : t ∈ L.faces
  · exact Or.inl htL
  · have htS : t ∈ S.faces := S.down_closed (e i).property.1 hti.le ht
    let a : A := ⟨t, htS, htL⟩
    refine Or.inr ⟨e.symm a, ?_, congrArg Subtype.val (e.apply_symm_apply a)⟩
    by_contra hnot
    have hc := hmono (le_of_not_gt hnot)
    dsimp only at hc
    rw [e.apply_symm_apply] at hc
    exact (Finset.card_lt_card hti).not_ge hc

/-- A new face cannot be contained in any face of the already fixed subcomplex. -/
theorem no_coface_in_fixed_subcomplex (S L : Geometry.SimplicialComplex 𝕜 E)
    {s t : Finset E} (hs : s ∈ S.faces) (hsL : s ∉ L.faces) (ht : t ∈ L.faces) :
    ¬s ⊆ t := fun hst => hsL (L.down_closed ht hst (S.nonempty_of_mem_faces hs))

end EdwardsKirbyCellSelection
