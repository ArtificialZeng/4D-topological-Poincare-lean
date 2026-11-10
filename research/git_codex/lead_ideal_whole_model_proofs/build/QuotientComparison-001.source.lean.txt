import Mathlib.Topology.ContinuousMap.Basic

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealWholeModel
open Set Topology

theorem quotient_comparison {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (q : X → Y) (f : X → Z) (hq : IsQuotientMap q) (hf : IsQuotientMap f)
    (hker : ∀ x y, q x = q y ↔ f x = f y) : ∃ e : Y ≃ₜ Z, ∀ x, e (q x) = f x := by
  let g : Y → Z := fun y => f (hq.surjective y).choose
  have hg : ∀ x, g (q x) = f x := fun x => (hker _ _).1 (hq.surjective (q x)).choose_spec
  have hi : Function.Injective g := by
    intro a b hab
    obtain ⟨x,rfl⟩ := hq.surjective a
    obtain ⟨y,rfl⟩ := hq.surjective b
    exact (hker x y).2 (by rwa [hg,hg] at hab)
  have hs : Function.Surjective g := by
    intro z
    obtain ⟨x,rfl⟩ := hf.surjective z
    exact ⟨q x,hg x⟩
  let e := Equiv.ofBijective g ⟨hi,hs⟩
  have he : ∀ x, e (q x) = f x := hg
  have hei : ∀ x, e.symm (f x) = q x := by
    intro x
    apply e.injective
    rw [e.apply_symm_apply,he]
  refine ⟨⟨e,?_,?_⟩,he⟩
  · apply hq.continuous_iff.2
    change Continuous ((e : Y → Z) ∘ q)
    have hh : (e : Y → Z) ∘ q = f := funext he
    rw [hh]
    exact hf.continuous
  · apply hf.continuous_iff.2
    change Continuous ((e.symm : Z → Y) ∘ f)
    have hh : (e.symm : Z → Y) ∘ f = q := funext hei
    rw [hh]
    exact hq.continuous
end Poincare4D.IdealWholeModel
