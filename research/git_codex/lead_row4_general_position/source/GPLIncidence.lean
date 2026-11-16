import R34IntersectionDefs

/-! One-line source restatement of accepted DS-LEAD-006. Probe 046 established
that FiniteIncidence.olean is not in the unchanged search path. No object copy. -/
set_option autoImplicit false
open scoped ContinuousMap
namespace Poincare4D.GPL
open Thm51Rows34.R2

theorem finiteIncidence_native
    {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
    {M : IntersectionAmbient X} {f : C(A, X)} {g : C(B, X)}
    (F : ImmersedSurface M f) (G : ImmersedSurface M g)
    (hfin : {p : A × B | f p.1 = g p.2}.Finite)
    (htr : ∀ a b, f a = g b → TransverseAt F G a b) :
    Nonempty (FiniteIntersections F G) := by classical let S : Set (A × B) := {p | f p.1 = g p.2}; let : Fintype S := hfin.fintype; let e := Fintype.equivFin S; exact ⟨⟨Fintype.card S, (fun i => (e.symm i).1.1), (fun i => (e.symm i).1.2), (fun i => htr _ _ (e.symm i).2), (fun a b => ⟨(fun h => ⟨e ⟨(a, b), h⟩, (by simp), (fun i hi => e.symm.injective (Subtype.ext (Prod.ext (by simpa using hi.1) (by simpa using hi.2))))⟩), (by rintro ⟨i, ⟨h1, h2⟩, _⟩; have h := (e.symm i).2; rw [← h1, ← h2]; exact h)⟩)⟩⟩

end Poincare4D.GPL
