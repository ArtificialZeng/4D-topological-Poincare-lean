import A9XFamilyCharts

noncomputable section
set_option autoImplicit false
namespace Poincare4D.A9X
open Thm51Rows34.R2

variable {I X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
  {M : IntersectionAmbient X} {g : C(A,X)}
  {f : I → C(Plane,X)} {F : ImmersedSurface M g} {S : ∀ i, ImmersedSurface M (f i)}

private theorem sameSheet {i : I} (p : SheetFamily I) (hi : p.1 = i) :
    p = ⟨i,p.2⟩ := by
  rcases p with ⟨j,x⟩
  subst i
  rfl

/-- Restrict the exact finite list for the disjoint source family to one
component. The original core parameter and transverse determinant survive. -/
def restrictFamilyIntersections
    (P : FiniteIntersections F (familyImmersion f S)) (i : I) :
    FiniteIntersections F (S i) := by
  classical
  let J := {j : Fin P.count // (P.second j).1 = i}
  let index := (Fintype.equivFin J).symm
  refine {
    count := Fintype.card J
    first := fun k => P.first (index k).val
    second := fun k => (P.second (index k).val).2
    transverse := ?_
    complete := ?_ }
  · intro k
    let j := index k
    have hp := P.transverse j.val
    have ht := sameSheet (P.second j.val) j.property
    exact (familyTransverseAt_iff F f S _ i _).mp (ht ▸ hp)
  · intro x y
    constructor
    · intro h
      have hin : g x = familyMap f ⟨i,y⟩ := h
      obtain ⟨j,hj,hu⟩ := (P.complete x ⟨i,y⟩).mp hin
      let j₀ : J := ⟨j,congrArg Sigma.fst hj.2⟩
      let k₀ := index.symm j₀
      have hk₀ : index k₀ = j₀ := index.apply_symm_apply _
      refine ⟨k₀,⟨?_,?_⟩,?_⟩
      · rw [hk₀]
        exact hj.1
      · rw [hk₀]
        exact congrArg (fun q : SheetFamily I => q.2) hj.2
      · intro k hk
        apply index.injective
        rw [hk₀]
        apply Subtype.ext
        apply hu
        exact ⟨hk.1,(sameSheet _ (index k).property).trans (congrArg (Sigma.mk i) hk.2)⟩
    · rintro ⟨k,hk,_⟩
      have hp := (P.transverse (index k).val).incidence
      have hq : P.second (index k).val = ⟨i,y⟩ :=
        (sameSheet _ (index k).property).trans (congrArg (Sigma.mk i) hk.2)
      rw [hk.1,hq] at hp
      exact hp

end Poincare4D.A9X
