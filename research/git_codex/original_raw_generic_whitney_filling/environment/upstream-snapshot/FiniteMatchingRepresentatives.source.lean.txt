import SimultaneousSphereArcsTarget

noncomputable section
set_option autoImplicit false
open Set Function
namespace Poincare4D.SimultaneousSphereArcs

def matchingEndpoints {T : Type*} (mate : T → T) (R : Set T) : R ⊕ R → T :=
  Sum.elim Subtype.val (fun x => mate x.val)

/-- Exactly one representative of each unordered pair; the endpoint map is a
bijection with the original point type, so no orbit or endpoint is duplicated. -/
theorem finite_matching_representatives {T : Type*} [Fintype T]
    (mate : T → T) (hm : Involutive mate) (hn : ∀ x, mate x≠x) :
    ∃ R : Set T,
      (∀ x, (x∈R ∨ mate x∈R) ∧ ¬(x∈R ∧ mate x∈R)) ∧
      Bijective (matchingEndpoints mate R) := by
  classical
  let r := Fintype.equivFin T
  let R : Set T := {x | r x < r (mate x)}
  have horbit : ∀ x, (x∈R ∨ mate x∈R) ∧ ¬(x∈R ∧ mate x∈R) := by
    intro x
    have hneq : r x≠r (mate x) := fun he => hn x (r.injective he).symm
    have hswap : mate x∈R ↔ r (mate x)<r x := by simp [R,hm x]
    constructor
    · rcases lt_or_gt_of_ne hneq with h|h
      · exact Or.inl h
      · exact Or.inr (hswap.mpr h)
    · rintro ⟨ha,hb⟩
      exact (not_lt_of_gt ha) (hswap.mp hb)
  refine ⟨R,horbit,?_,?_⟩
  · intro x y he
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (Subtype.ext he)
      | inr b =>
        have hh : a.val=mate b.val := he
        exact False.elim ((horbit b.val).2 ⟨b.property,hh ▸ a.property⟩)
    | inr a =>
      cases y with
      | inl b =>
        have hh : mate a.val=b.val := he
        exact False.elim ((horbit a.val).2 ⟨a.property,hh.symm ▸ b.property⟩)
      | inr b => exact congrArg Sum.inr (Subtype.ext (hm.injective he))
  · intro x
    rcases (horbit x).1 with hx|hx
    · exact ⟨Sum.inl ⟨x,hx⟩,rfl⟩
    · exact ⟨Sum.inr ⟨mate x,hx⟩,hm x⟩

end Poincare4D.SimultaneousSphereArcs
