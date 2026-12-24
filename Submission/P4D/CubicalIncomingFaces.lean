import Submission.P4D.Port436
import Submission.P4D.SquareIncomingFaces

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Successive bends in one cube coordinate and the time coordinate give the
actual incoming-face pair homeomorphism for every finite set of lower facets. -/

noncomputable section
set_option autoImplicit false
open Set Topology Function LashofHandleContract

namespace LashofCubicalIncoming

/-- Bend only coordinate `j` and time; every other cubical coordinate is unchanged. -/
def coordinateBend (k : ℕ) (j : Fin k) : (Cube k × unitInterval) ≃ₜ (Cube k × unitInterval) where
  toFun z := (Function.update z.1 j (squareBend (z.1 j,z.2)).1,
    (squareBend (z.1 j,z.2)).2)
  invFun z := (Function.update z.1 j (squareBend.symm (z.1 j,z.2)).1,
    (squareBend.symm (z.1 j,z.2)).2)
  left_inv z := by
    have h := squareBend.symm_apply_apply (z.1 j,z.2)
    apply Prod.ext
    · funext i
      by_cases hi : i = j
      · subst i
        simpa only [Function.update_self] using congrArg Prod.fst h
      · simp only [Function.update_of_ne hi]
    · simpa only [Function.update_self] using congrArg Prod.snd h
  right_inv z := by
    have h := squareBend.apply_symm_apply (z.1 j,z.2)
    apply Prod.ext
    · funext i
      by_cases hi : i = j
      · subst i
        simpa only [Function.update_self] using congrArg Prod.fst h
      · simp only [Function.update_of_ne hi]
    · simpa only [Function.update_self] using congrArg Prod.snd h
  continuous_toFun := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      by_cases hi : i = j
      · subst i
        simpa only [Function.update_self,Function.comp_def] using
          (squareBend.continuous.fst.comp
            (((continuous_apply j).comp continuous_fst).prodMk continuous_snd))
      · simpa only [Function.update_of_ne hi,Function.comp_def] using
          ((continuous_apply i).comp continuous_fst : Continuous (fun z : Cube k × unitInterval => z.1 i))
    · exact squareBend.continuous.snd.comp
        (((continuous_apply j).comp continuous_fst).prodMk continuous_snd)
  continuous_invFun := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      by_cases hi : i = j
      · subst i
        simpa only [Function.update_self,Function.comp_def] using
          (squareBend.symm.continuous.fst.comp
            (((continuous_apply j).comp continuous_fst).prodMk continuous_snd))
      · simpa only [Function.update_of_ne hi,Function.comp_def] using
          ((continuous_apply i).comp continuous_fst : Continuous (fun z : Cube k × unitInterval => z.1 i))
    · exact squareBend.symm.continuous.snd.comp
        (((continuous_apply j).comp continuous_fst).prodMk continuous_snd)

/-- The other entire lower facets, not just their intersections with the front, are retained. -/
theorem coordinateBend_other {k : ℕ} (j i : Fin k) (hi : i ≠ j)
    (z : Cube k × unitInterval) : (coordinateBend k j z).1 i = z.1 i := by
  change Function.update z.1 j (squareBend (z.1 j,z.2)).1 i = z.1 i
  simp only [Function.update_of_ne hi]

theorem coordinateBend_symm_other {k : ℕ} (j i : Fin k) (hi : i ≠ j)
    (z : Cube k × unitInterval) : ((coordinateBend k j).symm z).1 i = z.1 i := by
  change Function.update z.1 j (squareBend.symm (z.1 j,z.2)).1 i = z.1 i
  simp only [Function.update_of_ne hi]

theorem coordinateBend_symm_bottom_iff {k : ℕ} (j : Fin k) (z : Cube k × unitInterval) :
    ((coordinateBend k j).symm z).2 = 0 ↔ z.1 j = 0 ∨ z.2 = 0 :=
  squareBend_symm_bottom_iff (z.1 j,z.2)

/-- The original front together with the selected whole coordinate-lower facets. -/
def lowerFaces {k : ℕ} (J : Finset (Fin k)) : Set (Cube k × unitInterval) :=
  {z | z.2 = 0 ∨ ∃ j ∈ J, z.1 j = 0}

private theorem coordinateBend_image_lowerFaces {k : ℕ} (j : Fin k) (J : Finset (Fin k))
    (hj : j ∉ J) :
    coordinateBend k j '' lowerFaces J = lowerFaces (insert j J) := by
  have he (z : Cube k × unitInterval) :
      (coordinateBend k j).symm z ∈ lowerFaces J ↔ z ∈ lowerFaces (insert j J) := by
    change (((coordinateBend k j).symm z).2 = 0 ∨
      ∃ i ∈ J, ((coordinateBend k j).symm z).1 i = 0) ↔
      z.2 = 0 ∨ ∃ i ∈ insert j J, z.1 i = 0
    rw [coordinateBend_symm_bottom_iff]
    constructor
    · rintro ((h|h)|⟨i,hi,hz⟩)
      · exact Or.inr ⟨j,Finset.mem_insert_self _ _,h⟩
      · exact Or.inl h
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        rw [coordinateBend_symm_other j i hij] at hz
        exact Or.inr ⟨i,Finset.mem_insert_of_mem hi,hz⟩
    · rintro (h|⟨i,hi,hz⟩)
      · exact Or.inl (Or.inr h)
      · rcases Finset.mem_insert.mp hi with rfl|hi
        · exact Or.inl (Or.inl hz)
        · have hij : i ≠ j := fun h => hj (h ▸ hi)
          exact Or.inr ⟨i,hi,by rwa [coordinateBend_symm_other j i hij]⟩
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (he _).mp (by simpa only [Homeomorph.symm_apply_apply] using hx)
  · intro hz
    exact ⟨(coordinateBend k j).symm z,(he z).mpr hz,
      (coordinateBend k j).apply_symm_apply z⟩

/-- An actual pair homeomorphism, for every dimension and every selected finite
set of incoming lower facets. No pair-equivalence certificate is an input. -/
theorem exists_front_to_lower_face_union (k : ℕ) (J : Finset (Fin k)) :
    ∃ e : (Cube k × unitInterval) ≃ₜ (Cube k × unitInterval),
      e '' Set.range (front k) = {z | z.2 = 0 ∨ ∃ j ∈ J, z.1 j = 0} := by
  classical
  induction J using Finset.induction_on with
  | empty =>
      refine ⟨Homeomorph.refl _,?_⟩
      ext ⟨p,t⟩
      simp [front,eq_comm]
  | @insert j J hj ih =>
      obtain ⟨e,he⟩ := ih
      refine ⟨e.trans (coordinateBend k j),?_⟩
      change ((coordinateBend k j) ∘ e) '' Set.range (front k) = _
      have himg : ((coordinateBend k j) ∘ e) '' Set.range (front k) =
          coordinateBend k j '' (e '' Set.range (front k)) := by
        ext z
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact ⟨e x,⟨x,hx,rfl⟩,rfl⟩
        · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
          exact ⟨x,hx,rfl⟩
      rw [himg,he]
      exact coordinateBend_image_lowerFaces j J hj

end LashofCubicalIncoming
