import H2LReshape

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {B X : ℕ → RelTriad U} {i : ℕ}

namespace SlabPreservingMotion

/-- Compose jointly continuous motions at the same time. The outer
collar and all four carved slabs stay fixed under every finite composition. -/
def comp (M N : SlabPreservingMotion O B X i) : SlabPreservingMotion O B X i where
  move := M.move.comp ⟨fun p => (p.1,N.move p),continuous_fst.prodMk N.move.continuous⟩
  start := fun x => by change M.move (0,N.move (0,x)) = x; rw [N.start,M.start]
  injective := fun t => (M.injective t).comp (N.injective t)
  off_collar := fun t x hx => by
    change M.move (t,N.move (t,x)) = x
    rw [N.off_collar t x hx,M.off_collar t x hx]
  on_slabs := fun t x hx => by
    change M.move (t,N.move (t,x)) = x
    rw [N.on_slabs t x hx,M.on_slabs t x hx]

def compose (l : List (SlabPreservingMotion O B X i)) : SlabPreservingMotion O B X i :=
  l.foldr comp (identity O B X i)

private theorem support_preserved (M : SlabPreservingMotion O B X i) {S : Set (W U)}
    (hfix : ∀ t x, x ∉ S → M.move (t,x) = x) (t : unitInterval) {x : W U} (hx : x ∈ S) :
    M.move (t,x) ∈ S := by
  by_contra hh
  have he : M.move (t,x) = x := M.injective t (hfix t _ hh)
  exact hh (he.symm ▸ hx)

theorem compose_fixed (l : List (SlabPreservingMotion O B X i)) (t : unitInterval) (x : W U)
    (hfix : ∀ N ∈ l, N.move (t,x) = x) : (compose l).move (t,x) = x := by
  induction l with
  | nil => rfl
  | cons N l ih =>
    change N.move (t,(compose l).move (t,x)) = x
    rw [ih (fun R hR => hfix R (List.mem_cons_of_mem _ hR)),hfix N List.mem_cons_self]

/-- A chart retains its exact local image after composition with patches
whose supports miss it. Compact chart motions keep each support invariant. -/
theorem compose_at_patch (l₁ l₂ : List (SlabPreservingMotion O B X i))
    (M : SlabPreservingMotion O B X i) {S : Set (W U)}
    (hM : ∀ t x, x ∉ S → M.move (t,x) = x)
    (hOthers : ∀ N ∈ l₁ ++ l₂, ∀ t x, x ∈ S → N.move (t,x) = x)
    (t : unitInterval) {x : W U} (hx : x ∈ S) :
    (compose (l₁ ++ (M :: l₂))).move (t,x) = M.move (t,x) := by
  have hpatch : M.move (t,x) ∈ S := support_preserved M hM t hx
  have hRight : (compose l₂).move (t,x) = x :=
    compose_fixed l₂ t x (fun N hN => hOthers N (List.mem_append_right _ hN) t x hx)
  have hLeft : (compose l₁).move (t,M.move (t,x)) = M.move (t,x) :=
    compose_fixed l₁ t _ (fun N hN => hOthers N (List.mem_append_left _ hN) t _ hpatch)
  have happ (l r : List (SlabPreservingMotion O B X i)) (y : W U) :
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

end SlabPreservingMotion

/-- An actual inhabitant for the A2 reshape interface on every anchored
output. The identity supplies the existing carriers. -/
theorem canonical_reshape_identity (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    ReshapedCarriers (fun i => SlabPreservingMotion.identity O B X i) (canonicalLayout O B X) := by
  constructor <;> intro i <;> exact (Set.image_id _).symm

end Poincare4D.H2L
