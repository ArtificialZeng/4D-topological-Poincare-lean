import Submission.P4D.Port436
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
# Unordered overlap equality for compatible horn faces

This uses the actual horn colimit map of a compatible family. The two
codimension-two inclusions agree after the monic horn inclusion because their
underlying finite ordinal maps omit the same pair of vertices.
-/

universe u

namespace SSet

open CategoryTheory
open scoped Simplicial

/-- The two orders of omitting an arbitrary pair of distinct vertices agree. -/
theorem stdSimplex_δ_comp_δ_succAbove {n : ℕ}
    (a : Fin (n + 3)) (b : Fin (n + 2)) :
    stdSimplex.{u}.δ b ≫ stdSimplex.δ a =
      stdSimplex.δ (b.predAbove a) ≫ stdSimplex.δ (a.succAbove b) := by
  change SSet.stdSimplex.map (SimplexCategory.δ b) ≫ SSet.stdSimplex.map (SimplexCategory.δ a) =
    SSet.stdSimplex.map (SimplexCategory.δ (b.predAbove a)) ≫
      SSet.stdSimplex.map (SimplexCategory.δ (a.succAbove b))
  rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
  congr 1
  ext k
  exact congrArg Fin.val (Fin.succAbove_succAbove_succAbove_predAbove a b k).symm

/-- A compatible horn family agrees on a double face with arbitrary ordering
of the two omitted vertices. Both supplied faces are retained literally. -/
theorem horn.IsCompatible.δ_comp_face_succAbove {X : SSet.{u}} {n : ℕ}
    {i : Fin (n + 3)}
    {f : ∀ (j : Fin (n + 3)) (_ : j ≠ i), Δ[n + 1] ⟶ X}
    (hf : horn.IsCompatible f) (a : Fin (n + 3)) (b : Fin (n + 2))
    (ha : a ≠ i) (hb : a.succAbove b ≠ i) :
    stdSimplex.δ b ≫ f a ha =
      stdSimplex.δ (b.predAbove a) ≫ f (a.succAbove b) hb := by
  have hfaces : stdSimplex.δ b ≫ horn.ι i a ha =
      stdSimplex.δ (b.predAbove a) ≫ horn.ι i (a.succAbove b) hb := by
    rw [← cancel_mono (Λ[n + 2, i].ι), Category.assoc, Category.assoc,
      horn.ι_ι, horn.ι_ι]
    exact stdSimplex_δ_comp_δ_succAbove a b
  rw [← hf.ι_desc a ha, ← hf.ι_desc (a.succAbove b) hb,
    ← Category.assoc, ← Category.assoc, hfaces]

end SSet

#print axioms SSet.stdSimplex_δ_comp_δ_succAbove
#print axioms SSet.horn.IsCompatible.δ_comp_face_succAbove
