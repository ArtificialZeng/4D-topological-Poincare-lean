import Mathlib.Data.Set.Finite.Basic

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRepairedSphereCleanArcs

open Set Function

/-- The bad feet are exactly the projections of actual ordered self-pairs and
the other mixed labels. Avoiding them converts source arcs into clean physical arcs. -/
def finiteSheetFootTarget : Prop :=
  ∀ (A B X ι : Type) [Finite ι] (f : A → X) (g : B → X)
    (E : ι ≃ {z : A × B // f z.1 = g z.2}),
    Injective (fun k => f (E k).val.1) →
    {z : A × A | z.1 ≠ z.2 ∧ f z.1 = f z.2}.Finite →
    {z : B × B | z.1 ≠ z.2 ∧ g z.1 = g z.2}.Finite →
    ∀ i j : ι, i ≠ j →
      let badA : Set A := Prod.fst '' {z : A × A | z.1 ≠ z.2 ∧ f z.1 = f z.2} ∪
        (fun k : ι => (E k).val.1) '' {k | k ≠ i ∧ k ≠ j}
      let badB : Set B := Prod.fst '' {z : B × B | z.1 ≠ z.2 ∧ g z.1 = g z.2} ∪
        (fun k : ι => (E k).val.2) '' {k | k ≠ i ∧ k ≠ j}
      badA.Finite ∧ badB.Finite ∧
      (E i).val.1 ∉ badA ∧ (E j).val.1 ∉ badA ∧
      (E i).val.2 ∉ badB ∧ (E j).val.2 ∉ badB ∧
      (E i).val.1 ≠ (E j).val.1 ∧ (E i).val.2 ≠ (E j).val.2 ∧
      ∀ (P Q : Type) (α : P → A) (β : Q → B) (I : Set P) (J : Set Q)
        (s0 s1 : P) (t0 t1 : Q),
        s0 ∈ I → s1 ∈ I → t0 ∈ J → t1 ∈ J →
        α s0 = (E i).val.1 → α s1 = (E j).val.1 →
        β t0 = (E i).val.2 → β t1 = (E j).val.2 →
        InjOn α I → InjOn β J →
        (∀ s ∈ I, α s ∉ badA) → (∀ t ∈ J, β t ∉ badB) →
        InjOn (f ∘ α) I ∧ InjOn (g ∘ β) J ∧
        ∀ s ∈ I, ∀ t ∈ J,
          f (α s) = g (β t) ↔ (s = s0 ∧ t = t0) ∨ (s = s1 ∧ t = t1)

end Poincare4D.ActualRepairedSphereCleanArcs

#print axioms Poincare4D.ActualRepairedSphereCleanArcs.finiteSheetFootTarget
