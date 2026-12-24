import Submission.P4D.Port436
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
# Fibrations from compatible face lifting

The converse to `horn.IsCompatible.exists_lift`: a literal filler for every
compatible family of horn faces over a prescribed bottom simplex gives the
right lifting property against every generating horn inclusion.
-/

universe u

namespace SSet

open CategoryTheory HomotopicalAlgebra modelCategoryQuillen
open scoped Simplicial

/-- Compatible face lifting, with both the faces and the bottom simplex fixed
by equality, suffices to make a map of simplicial sets a Kan fibration. -/
theorem fibration_of_compatible_face_lifting {X Y : SSet.{u}} (p : X ⟶ Y)
    (h : ∀ ⦃n : ℕ⦄ ⦃i : Fin (n + 2)⦄
      (f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ X),
      horn.IsCompatible f → ∀ (b : Δ[n + 1] ⟶ Y),
      (∀ (j : Fin (n + 2)) (hj : j ≠ i), f j hj ≫ p = stdSimplex.δ j ≫ b) →
      ∃ (φ : Δ[n + 1] ⟶ X),
        (∀ (j : Fin (n + 2)) (hj : j ≠ i), stdSimplex.δ j ≫ φ = f j hj) ∧
        φ ≫ p = b) : Fibration p := by
  rw [modelCategoryQuillen.fibration_iff]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t b} sq ↦ ?_⟩
  obtain ⟨φ, hφ, hbase⟩ := h _ (horn.IsCompatible.of_hom t) b (by
    intro j hj
    rw [Category.assoc, sq.w, horn.ι_ι_assoc])
  exact ⟨⟨{
    l := φ
    fac_left := horn.hom_ext' (by simpa using hφ)
    fac_right := hbase }⟩⟩

end SSet

#print axioms SSet.fibration_of_compatible_face_lifting
