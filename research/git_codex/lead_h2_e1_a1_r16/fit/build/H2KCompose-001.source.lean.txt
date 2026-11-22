import H2KStatements

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2R5 H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

namespace RawMotion
variable {O : AnchoredOutput seed} {i : ℕ}

def comp (M N : RawMotion O i) : RawMotion O i where
  move := M.move.comp ⟨fun p => (p.1,N.move p),continuous_fst.prodMk N.move.continuous⟩
  starts := fun x => by change M.move (0,N.move (0,x)) = x; rw [N.starts,M.starts]
  injective := fun t => (M.injective t).comp (N.injective t)
  fixed := fun t x hx => by
    change M.move (t,N.move (t,x)) = x
    rw [N.fixed t x hx,M.fixed t x hx]
  free t := (M.free t).comp (N.free t)

def compose (l : List (RawMotion O i)) : RawMotion O i :=
  l.foldr comp (identity O i)

private theorem support_preserved (M : RawMotion O i) {S : Set (W U)}
    (hfix : ∀ t x, x ∉ S → M.move (t,x) = x) (t : unitInterval) {x : W U} (hx : x ∈ S) :
    M.move (t,x) ∈ S := by
  by_contra hh
  have he : M.move (t,x) = x := M.injective t (hfix t _ hh)
  exact hh (he.symm ▸ hx)

theorem compose_fixed (l : List (RawMotion O i)) (t : unitInterval) (x : W U)
    (hfix : ∀ N ∈ l, N.move (t,x) = x) : (compose l).move (t,x) = x := by
  induction l with
  | nil => rfl
  | cons N l ih =>
    change N.move (t,(compose l).move (t,x)) = x
    rw [ih (fun R hR => hfix R (List.mem_cons_of_mem _ hR)),hfix N List.mem_cons_self]

/-- A chart retains its exact local image after composition with patches
whose supports miss it. Compact chart motions keep each support invariant. -/
theorem compose_at_patch (l₁ l₂ : List (RawMotion O i))
    (M : RawMotion O i) {S : Set (W U)}
    (hM : ∀ t x, x ∉ S → M.move (t,x) = x)
    (hOthers : ∀ N ∈ l₁ ++ l₂, ∀ t x, x ∈ S → N.move (t,x) = x)
    (t : unitInterval) {x : W U} (hx : x ∈ S) :
    (compose (l₁ ++ (M :: l₂))).move (t,x) = M.move (t,x) := by
  have hpatch : M.move (t,x) ∈ S := support_preserved M hM t hx
  have hRight : (compose l₂).move (t,x) = x :=
    compose_fixed l₂ t x (fun N hN => hOthers N (List.mem_append_right _ hN) t x hx)
  have hLeft : (compose l₁).move (t,M.move (t,x)) = M.move (t,x) :=
    compose_fixed l₁ t _ (fun N hN => hOthers N (List.mem_append_left _ hN) t _ hpatch)
  have happ (l r : List (RawMotion O i)) (y : W U) :
      (compose (l ++ r)).move (t,y) = (compose l).move (t,(compose r).move (t,y)) := by
    induction l with
    | nil => rfl
    | cons N l ih =>
      change N.move (t,(compose (l ++ r)).move (t,y)) =
        N.move (t,(compose l).move (t,(compose r).move (t,y)))
      rw [ih]
  rw [happ]
  change (compose l₁).move (t,M.move (t,(compose l₂).move (t,x))) = M.move (t,x)
  rw [hRight,hLeft]

private theorem compose_append_move (l r : List (RawMotion O i)) (t : unitInterval) (x : W U) :
    (RawMotion.compose (l ++ r)).move (t,x) =
      (RawMotion.compose l).move (t,(RawMotion.compose r).move (t,x)) := by
  induction l with
  | nil => rfl
  | cons N l ih =>
    change N.move (t,(RawMotion.compose (l ++ r)).move (t,x)) =
      N.move (t,(RawMotion.compose l).move (t,(RawMotion.compose r).move (t,x)))
    rw [ih]

private theorem compose_stays_outside (l : List (RawMotion O i)) {S : Set (W U)}
    (hl : ∀ N ∈ l, ∀ t x, x ∈ S → N.move (t,x) = x)
    (t : unitInterval) {x : W U} (hx : x ∉ S) : (RawMotion.compose l).move (t,x) ∉ S := by
  intro hy
  have h := RawMotion.compose_fixed l t _ (fun N hN => hl N hN t _ hy)
  have he : (RawMotion.compose l).move (t,x) = x :=
    (RawMotion.compose l).injective t h
  exact hx (he ▸ hy)

/-- Composition preserves the exact carrier germ of each disjoint patch.
The other patches fix the full support of this one pointwise. -/
theorem compose_keeps_patch_image (l r : List (RawMotion O i))
    (M : RawMotion O i) {S : Set (W U)}
    (hM : ∀ t x, x ∉ S → M.move (t,x) = x)
    (hOthers : ∀ N ∈ l ++ r, ∀ t x, x ∈ S → N.move (t,x) = x)
    (C : Set (W U)) :
    ((RawMotion.compose (l ++ M :: r)).finish '' C) ∩ S = (M.finish '' C) ∩ S := by
  have stay {x : W U} (hx : x ∉ S) : (RawMotion.compose (l ++ M :: r)).finish x ∉ S := by
    change (RawMotion.compose (l ++ M :: r)).move (1,x) ∉ S
    rw [compose_append_move]
    change (RawMotion.compose l).move (1,M.move (1,(RawMotion.compose r).move (1,x))) ∉ S
    have hR := compose_stays_outside r (fun N hN => hOthers N (List.mem_append_right _ hN)) 1 hx
    rw [hM _ _ hR]
    exact compose_stays_outside l (fun N hN => hOthers N (List.mem_append_left _ hN)) 1 hR
  ext y
  constructor
  · rintro ⟨⟨x,hx,he⟩,hy⟩
    have hxS : x ∈ S := by by_contra hn; exact stay hn (he.symm ▸ hy)
    have h := RawMotion.compose_at_patch l r M hM hOthers 1 hxS
    exact ⟨⟨x,hx,h.symm.trans he⟩,hy⟩
  · rintro ⟨⟨x,hx,he⟩,hy⟩
    have hxS : x ∈ S := by
      by_contra hn
      exact hn ((hM 1 x hn).symm.trans he |>.symm ▸ hy)
    have h := RawMotion.compose_at_patch l r M hM hOthers 1 hxS
    exact ⟨⟨x,hx,h.trans he⟩,hy⟩

end RawMotion

def ridgeLabels : List (Bool × CutRole) :=
  [(false,.first),(false,.middle),(false,.finish),(true,.first),(true,.middle),(true,.finish)]

theorem ridgeLabels_complete (j : Bool × CutRole) : j ∈ ridgeLabels := by
  rcases j with ⟨s,k⟩
  cases s <;> cases k <;> decide

theorem ridgeLabels_nodup : ridgeLabels.Nodup := by decide

end Poincare4D.H2K
