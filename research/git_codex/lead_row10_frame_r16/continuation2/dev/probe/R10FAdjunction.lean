import ActualCorrectedStageAdjunction

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.R10F.RawStages
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold.Attachment

section Congruence

variable {A A' X X' Y Y' : Type}
  [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
  {i : A → X} {f : A → Y} {i' : A' → X'} {f' : A' → Y'}

private def descend (c : X ≃ₜ X') (p : Y ≃ₜ Y') (t : A ≃ A')
    (hc : ∀ a, c (i a) = i' (t a)) (hp : ∀ a, p (f a) = f' (t a)) :
    AdjunctionSpace i f → AdjunctionSpace i' f' :=
  Quot.lift (adjunctionMk i' f' ∘ Homeomorph.sumCongr c p) (by
    intro u v h
    have eq (a : A) :
        adjunctionMk i' f' (Sum.inl (c (i a))) = adjunctionMk i' f' (Sum.inr (p (f a))) := by
      rw [hc, hp]
      exact adjunction_coherence i' f' (t a)
    rcases h with ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact eq a
    · exact (eq a).symm)

private theorem descend_continuous (c : X ≃ₜ X') (p : Y ≃ₜ Y') (t : A ≃ A')
    (hc : ∀ a, c (i a) = i' (t a)) (hp : ∀ a, p (f a) = f' (t a)) :
    Continuous (descend c p t hc hp) :=
  continuous_quot_lift _ ((continuous_adjunctionMk _ _).comp (Homeomorph.sumCongr c p).continuous)

private theorem readInverse {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    (e : X ≃ₜ X') (t : A ≃ A') {g : A → X} {g' : A' → X'}
    (h : ∀ a, e (g a) = g' (t a)) (a : A') : e.symm (g' a) = g (t.symm a) := by
  apply e.injective
  simpa using (h (t.symm a)).symm

/-- A comparison of both full attaching maps induces a homeomorphism of the adjunctions. -/
def adjunctionCongr (c : X ≃ₜ X') (p : Y ≃ₜ Y') (t : A ≃ A')
    (hc : ∀ a, c (i a) = i' (t a)) (hp : ∀ a, p (f a) = f' (t a)) :
    AdjunctionSpace i f ≃ₜ AdjunctionSpace i' f' where
  toFun := descend c p t hc hp
  invFun := descend c.symm p.symm t.symm (readInverse c t hc) (readInverse p t hp)
  left_inv := by
    intro q
    induction q using Quot.ind with
    | mk u =>
      cases u with
      | inl x =>
        change adjunctionMk i f (Sum.inl (c.symm (c x))) = adjunctionMk i f (Sum.inl x)
        rw [Homeomorph.symm_apply_apply]
      | inr y =>
        change adjunctionMk i f (Sum.inr (p.symm (p y))) = adjunctionMk i f (Sum.inr y)
        rw [Homeomorph.symm_apply_apply]
  right_inv := by
    intro q
    induction q using Quot.ind with
    | mk u =>
      cases u with
      | inl x =>
        change adjunctionMk i' f' (Sum.inl (c (c.symm x))) = adjunctionMk i' f' (Sum.inl x)
        rw [Homeomorph.apply_symm_apply]
      | inr y =>
        change adjunctionMk i' f' (Sum.inr (p (p.symm y))) = adjunctionMk i' f' (Sum.inr y)
        rw [Homeomorph.apply_symm_apply]
  continuous_toFun := descend_continuous c p t hc hp
  continuous_invFun := descend_continuous c.symm p.symm t.symm (readInverse c t hc) (readInverse p t hp)

theorem adjunctionCongr_cell (c : X ≃ₜ X') (p : Y ≃ₜ Y') (t : A ≃ A')
    (hc : ∀ a, c (i a) = i' (t a)) (hp : ∀ a, p (f a) = f' (t a)) (x : X) :
    adjunctionCongr c p t hc hp (adjunctionCell i f x) = adjunctionCell i' f' (c x) := rfl

theorem adjunctionCongr_lower (c : X ≃ₜ X') (p : Y ≃ₜ Y') (t : A ≃ A')
    (hc : ∀ a, c (i a) = i' (t a)) (hp : ∀ a, p (f a) = f' (t a)) (y : Y) :
    adjunctionCongr c p t hc hp (adjunctionLower (i := i) f y) =
      adjunctionLower (i := i') f' (p y) := rfl

end Congruence
end Poincare4D.R10F.RawStages
