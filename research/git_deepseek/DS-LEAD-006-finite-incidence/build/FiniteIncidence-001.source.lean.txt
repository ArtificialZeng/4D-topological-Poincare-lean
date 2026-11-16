import R34IntersectionDefs

/-!
# A finite incidence set gives a `FiniteIntersections` record

Bridge lemma proposed by the general-position layer (`codex/research/git_codex/lead_row4_general_position/REPORT.md`):
it turns native finite incidence data into the row 3–4 enumeration record. Pure enumeration, no geometry.
-/

set_option autoImplicit false
open scoped ContinuousMap
open Poincare4D.Thm51Rows34.R2

namespace Poincare4D.GPLBridge

theorem finiteIntersections_of_finite_incidence
    {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
    {M : IntersectionAmbient X} {f : C(A, X)} {g : C(B, X)}
    (F : ImmersedSurface M f) (G : ImmersedSurface M g)
    (hfin : {p : A × B | f p.1 = g p.2}.Finite)
    (htr : ∀ a b, f a = g b → TransverseAt F G a b) :
    Nonempty (FiniteIntersections F G) := by
  classical
  let S : Set (A × B) := {p : A × B | f p.1 = g p.2}
  haveI : Fintype S := hfin.fintype
  let e := Fintype.equivFin S
  let n := Fintype.card S
  refine ⟨FiniteIntersections.mk n
    (fun i => (e.symm i).1.1)
    (fun i => (e.symm i).1.2) ?_ ?_⟩
  · intro i
    exact htr _ _ (e.symm i).2
  · intro a b
    constructor
    · intro h
      refine ⟨e ⟨(a, b), h⟩, ?_, ?_⟩
      · simp
      · intro i hi
        apply e.symm.injective
        apply Subtype.ext
        apply Prod.ext
        · simpa using hi.1
        · simpa using hi.2
    · rintro ⟨i, ⟨h1, h2⟩, -⟩
      have h := (e.symm i).2
      rw [← h1, ← h2]
      exact h

#print axioms finiteIntersections_of_finite_incidence

end Poincare4D.GPLBridge
