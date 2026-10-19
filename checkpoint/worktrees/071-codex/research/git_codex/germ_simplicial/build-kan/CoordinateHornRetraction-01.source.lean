import SimplexHornPair

/-! A genuine continuous retraction onto the whole coordinate horn, obtained
by transporting the projection onto the cube's front through the existing
whole-front/whole-horn pair homeomorphism. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofHandleContract

namespace LashofSimplexHornPair

/-- Every actual coordinate horn is a retract of its original simplex. -/
theorem exists_horn_retraction (m : ℕ) (i : Fin (m + 2)) :
    ∃ r : C(Simplex m, horn m i), ∀ x : horn m i, r x.val = x := by
  obtain ⟨e, he⟩ := exists_front_to_simplex_horn m i
  let g : C(Simplex m, Simplex m) :=
    e.toContinuousMap.comp
      ((front m).comp (ContinuousMap.fst.comp e.symm.toContinuousMap))
  have hg (x : Simplex m) : g x ∈ horn m i := by
    rw [← he]
    exact ⟨front m (e.symm x).1, ⟨(e.symm x).1, rfl⟩, rfl⟩
  refine ⟨⟨fun x => ⟨g x, hg x⟩, g.continuous.subtype_mk hg⟩, ?_⟩
  intro x
  apply Subtype.ext
  obtain ⟨z, ⟨q, rfl⟩, hz⟩ := he.symm ▸ x.property
  change e (front m (e.symm x.val).1) = x.val
  rw [← hz, e.symm_apply_apply]
  rfl

end LashofSimplexHornPair

#print axioms LashofSimplexHornPair.exists_horn_retraction
