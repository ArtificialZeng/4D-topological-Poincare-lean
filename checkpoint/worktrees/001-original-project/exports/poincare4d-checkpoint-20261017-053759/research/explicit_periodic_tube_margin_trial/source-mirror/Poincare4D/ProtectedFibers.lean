import Poincare4D.LocalReplacementSingular

/-!
# Exact fibers and singular values on protected base sets

Pointwise agreement over the old protected preimage and equality of the
entire protected preimages together preserve every protected fiber. Both
hypotheses are used; pointwise agreement alone would permit new incoming
points from outside the old protected preimage.
-/

open Set Topology

namespace Poincare4D.ProtectedFibers

universe u v

variable {Y : Type u} {Z : Type v} {f g : Y → Z} {P B D : Set Z}

/-- Complete protected-preimage preservation prevents both loss of old fiber
points and arrival of new fiber points. -/
theorem fiber_eq_of_protected
    (hagree : EqOn f g (g ⁻¹' P)) (hpre : f ⁻¹' P = g ⁻¹' P)
    {a : Z} (ha : a ∈ P) : f ⁻¹' {a} = g ⁻¹' {a} := by
  ext y
  change f y = a ↔ g y = a
  constructor
  · intro hfa
    have hyf : y ∈ f ⁻¹' P := by change f y ∈ P; rw [hfa]; exact ha
    have hyg : y ∈ g ⁻¹' P := hpre ▸ hyf
    exact (hagree hyg).symm.trans hfa
  · intro hga
    have hyg : y ∈ g ⁻¹' P := by change g y ∈ P; rw [hga]; exact ha
    exact (hagree hyg).trans hga

/-- The entire singular-value sets agree on the protected base set. -/
theorem singularValues_inter_eq_of_protected
    (hagree : EqOn f g (g ⁻¹' P)) (hpre : f ⁻¹' P = g ⁻¹' P) :
    SingularValues f ∩ P = SingularValues g ∩ P := by
  ext a
  constructor
  · rintro ⟨⟨y, y', hne, hy, hy'⟩, ha⟩
    have hfiber := fiber_eq_of_protected hagree hpre ha
    have hgy : g y = a := by
      have : y ∈ g ⁻¹' {a} := hfiber ▸ hy
      exact this
    have hgy' : g y' = a := by
      have : y' ∈ g ⁻¹' {a} := hfiber ▸ hy'
      exact this
    exact ⟨⟨y, y', hne, hgy, hgy'⟩, ha⟩
  · rintro ⟨⟨y, y', hne, hy, hy'⟩, ha⟩
    have hfiber := fiber_eq_of_protected hagree hpre ha
    have hfy : f y = a := by
      have : y ∈ f ⁻¹' {a} := hfiber.symm ▸ hy
      exact this
    have hfy' : f y' = a := by
      have : y' ∈ f ⁻¹' {a} := hfiber.symm ▸ hy'
      exact this
    exact ⟨⟨y, y', hne, hfy, hfy'⟩, ha⟩

/-- A change protected over the complement of `B` can introduce singular values
only inside `B`. -/
theorem singularValues_subset_union_of_protected_compl
    (hagree : EqOn f g (g ⁻¹' Bᶜ)) (hpre : f ⁻¹' Bᶜ = g ⁻¹' Bᶜ) :
    SingularValues f ⊆ SingularValues g ∪ B := by
  intro a ha
  by_cases haB : a ∈ B
  · exact Or.inr haB
  · have hprotected : a ∈ SingularValues f ∩ Bᶜ := ⟨ha, haB⟩
    rw [singularValues_inter_eq_of_protected hagree hpre] at hprotected
    exact Or.inl hprotected.1

section Topology

variable [TopologicalSpace Z]

/-- Closedness of the modification cell controls the new singular closure,
including all its possible accumulation points. -/
theorem closure_singularValues_subset_union_of_protected_compl
    (hB : IsClosed B) (hagree : EqOn f g (g ⁻¹' Bᶜ))
    (hpre : f ⁻¹' Bᶜ = g ⁻¹' Bᶜ) :
    closure (SingularValues f) ⊆ closure (SingularValues g) ∪ B := by
  simpa only [closure_union, hB.closure_eq] using
    closure_mono (singularValues_subset_union_of_protected_compl hagree hpre)

/-- Any later cell disjoint from the earlier modification cell and the old
singular closure remains disjoint from the new singular closure. -/
theorem disjoint_closure_singularValues_of_protected_compl
    (hB : IsClosed B) (hagree : EqOn f g (g ⁻¹' Bᶜ))
    (hpre : f ⁻¹' Bᶜ = g ⁻¹' Bᶜ)
    (hDB : Disjoint D B) (hDold : Disjoint D (closure (SingularValues g))) :
    Disjoint D (closure (SingularValues f)) :=
  (disjoint_union_right.mpr ⟨hDold, hDB⟩).mono_right
    (closure_singularValues_subset_union_of_protected_compl hB hagree hpre)

end Topology

end Poincare4D.ProtectedFibers
