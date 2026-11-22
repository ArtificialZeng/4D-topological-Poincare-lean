import H2JStatements

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {B X : ℕ → RelTriad U} {i : ℕ}

private theorem compose_append_move (l r : List (SlabPreservingMotion O B X i)) (t : unitInterval) (x : W U) :
    (SlabPreservingMotion.compose (l ++ r)).move (t,x) =
      (SlabPreservingMotion.compose l).move (t,(SlabPreservingMotion.compose r).move (t,x)) := by
  induction l with
  | nil => rfl
  | cons N l ih =>
    change N.move (t,(SlabPreservingMotion.compose (l ++ r)).move (t,x)) =
      N.move (t,(SlabPreservingMotion.compose l).move (t,(SlabPreservingMotion.compose r).move (t,x)))
    rw [ih]

private theorem compose_stays_outside (l : List (SlabPreservingMotion O B X i)) {S : Set (W U)}
    (hl : ∀ N ∈ l, ∀ t x, x ∈ S → N.move (t,x) = x)
    (t : unitInterval) {x : W U} (hx : x ∉ S) : (SlabPreservingMotion.compose l).move (t,x) ∉ S := by
  intro hy
  have h := SlabPreservingMotion.compose_fixed l t _ (fun N hN => hl N hN t _ hy)
  have he : (SlabPreservingMotion.compose l).move (t,x) = x :=
    (SlabPreservingMotion.compose l).injective t h
  exact hx (he ▸ hy)

/-- Composition preserves the exact carrier germ of each disjoint patch.
The other patches fix the full support of this one pointwise. -/
theorem compose_keeps_patch_image (l r : List (SlabPreservingMotion O B X i))
    (M : SlabPreservingMotion O B X i) {S : Set (W U)}
    (hM : ∀ t x, x ∉ S → M.move (t,x) = x)
    (hOthers : ∀ N ∈ l ++ r, ∀ t x, x ∈ S → N.move (t,x) = x)
    (C : Set (W U)) :
    ((SlabPreservingMotion.compose (l ++ M :: r)).finish '' C) ∩ S = (M.finish '' C) ∩ S := by
  have stay {x : W U} (hx : x ∉ S) : (SlabPreservingMotion.compose (l ++ M :: r)).finish x ∉ S := by
    change (SlabPreservingMotion.compose (l ++ M :: r)).move (1,x) ∉ S
    rw [compose_append_move]
    change (SlabPreservingMotion.compose l).move (1,M.move (1,(SlabPreservingMotion.compose r).move (1,x))) ∉ S
    have hR := compose_stays_outside r (fun N hN => hOthers N (List.mem_append_right _ hN)) 1 hx
    rw [hM _ _ hR]
    exact compose_stays_outside l (fun N hN => hOthers N (List.mem_append_left _ hN)) 1 hR
  ext y
  constructor
  · rintro ⟨⟨x,hx,he⟩,hy⟩
    have hxS : x ∈ S := by by_contra hn; exact stay hn (he.symm ▸ hy)
    have h := SlabPreservingMotion.compose_at_patch l r M hM hOthers 1 hxS
    exact ⟨⟨x,hx,h.symm.trans he⟩,hy⟩
  · rintro ⟨⟨x,hx,he⟩,hy⟩
    have hxS : x ∈ S := by
      by_contra hn
      exact hn ((hM 1 x hn).symm.trans he |>.symm ▸ hy)
    have h := SlabPreservingMotion.compose_at_patch l r M hM hOthers 1 hxS
    exact ⟨⟨x,hx,h.trans he⟩,hy⟩

end Poincare4D.H2J
