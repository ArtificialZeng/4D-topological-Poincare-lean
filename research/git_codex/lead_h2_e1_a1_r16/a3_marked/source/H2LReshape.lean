import H2LCanonicalA2

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {B X : ℕ → RelTriad U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A single ambient correction to the whole push. Its support may meet
an exposed raw corner, but leaves the four fitted slabs pointwise fixed. -/
structure SlabPreservingMotion (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) where
  move : C(unitInterval × W U,W U)
  start : ∀ x, move (0,x) = x
  injective : ∀ t, Function.Injective (fun x => move (t,x))
  off_collar : ∀ t x, x ∉ range (boundaryCollar U).map → move (t,x) = x
  on_slabs : ∀ t x, x ∈ ((canonicalSlabs O B X).Yslabs i).carrier ∪
    ((canonicalSlabs O B X).Qslabs i).carrier → move (t,x) = x

namespace SlabPreservingMotion

def identity (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    SlabPreservingMotion O B X i where
  move := ⟨Prod.snd,continuous_snd⟩
  start := fun _ => rfl
  injective := fun _ _ _ => id
  off_collar := fun _ _ _ => rfl
  on_slabs := fun _ _ _ => rfl

variable {i : ℕ} (M : SlabPreservingMotion O B X i)

def finish : W U → W U := fun x => M.move (1,x)

theorem finish_image_of_subset {S : Set (W U)}
    (hS : S ⊆ ((canonicalSlabs O B X).Yslabs i).carrier ∪
      ((canonicalSlabs O B X).Qslabs i).carrier) : M.finish '' S = S := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [finish,M.on_slabs 1 y (hS hy)]
  · intro hx
    exact ⟨x,hx,M.on_slabs 1 x (hS hx)⟩

end SlabPreservingMotion

/-- New marks live on the images of all three carriers under the same
ambient correction at a given index. -/
structure ReshapedCarriers
    (M : ∀ i, SlabPreservingMotion O B X i) (L : Layout (canonicalWindows O)) : Prop where
  Y : ∀ i, (L.Yplus i).carrier = (M i).finish '' (canonicalY O i).carrier
  Q : ∀ i, (L.Qplus i).carrier = (M i).finish '' (canonicalQ O i).carrier
  Z : ∀ i, (L.Z i).carrier = (M i).finish '' (canonicalZ O i).carrier

def reshapedSlabs (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (L : Layout (canonicalWindows O)) : SlabLayout L where
  collar := (canonicalSlabs O B X).collar
  Yslabs := (canonicalSlabs O B X).Yslabs
  Qslabs := (canonicalSlabs O B X).Qslabs

def reshapedPush {i : ℕ} (M : SlabPreservingMotion O B X i)
    (L : Layout (canonicalWindows O)) : SlabPushR2 (reshapedSlabs O B X L) i where
  Y_in := (canonicalPush O B X i).Y_in
  Q_in := (canonicalPush O B X i).Q_in
  push := M.move.comp ⟨fun p => (p.1,(canonicalPush O B X i).push p),
    continuous_fst.prodMk (canonicalPush O B X i).push.continuous⟩
  start := fun x => by
    change M.move (0,(canonicalPush O B X i).push (0,x)) = x.val
    rw [(canonicalPush O B X i).start,M.start]
  embedding := fun t => by
    let E := canonicalPush O B X i
    let : CompactSpace ((canonicalWindows O).whole i) :=
      isCompact_iff_compactSpace.mp (tail_shell_compact O _ _)
    have c : Continuous (fun x : (canonicalWindows O).whole i => M.move (t,E.push (t,x))) :=
      M.move.continuous.comp (continuous_const.prodMk
        (E.push.continuous.comp (continuous_const.prodMk continuous_id)))
    exact c.isClosedEmbedding ((M.injective t).comp (E.embedding t).injective)
  fixed := fun t x hx => by
    change M.move (t,(canonicalPush O B X i).push (t,x)) = x.val
    rw [(canonicalPush O B X i).fixed t x hx]
    exact M.off_collar t x hx

private theorem image_of_range {A C D : Type} (g : C → D) (f : A → C) :
    g '' range f = range (fun a => g (f a)) := by
  ext d
  constructor
  · rintro ⟨c,⟨a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨f a,⟨a,rfl⟩,rfl⟩

/-- All frozen A2 conditions survive a common correction relative to the
slabs and to the complement of the fixed physical collar. -/
theorem a2_of_reshaped_carriers (M : ∀ i, SlabPreservingMotion O B X i)
    (L : Layout (canonicalWindows O)) (h : ReshapedCarriers M L) :
    A2TargetR2 L (reshapedSlabs O B X L) (fun i => reshapedPush (M i) L) := by
  obtain ⟨haway,hrest⟩ := a2_on_canonical O B X
  refine ⟨haway,fun i => ?_⟩
  obtain ⟨hY,hQ,hZ,hdis,hstay,hya,hyt,hqa,hqt⟩ := hrest i
  have hYfixed := (M i).finish_image_of_subset (S := ((canonicalSlabs O B X).Yslabs i).carrier)
    subset_union_left
  have hQfixed := (M i).finish_image_of_subset (S := ((canonicalSlabs O B X).Qslabs i).carrier)
    subset_union_right
  have hfixed := (M i).finish_image_of_subset (S := ((canonicalSlabs O B X).Yslabs i).carrier ∪
    ((canonicalSlabs O B X).Qslabs i).carrier) (Subset.rfl)
  have hY' : (canonicalY O i).carrier = range (canonicalPush O B X i).Ymap ∪
      ((canonicalSlabs O B X).Yslabs i).carrier := hY
  have hQ' : (canonicalQ O i).carrier = range (canonicalPush O B X i).Qmap ∪
      ((canonicalSlabs O B X).Qslabs i).carrier := hQ
  have hZ' : (canonicalZ O i).carrier =
      range (fun x : (canonicalWindows O).whole i => (canonicalPush O B X i).push (1,x)) ∪
      (((canonicalSlabs O B X).Yslabs i).carrier ∪ ((canonicalSlabs O B X).Qslabs i).carrier) := hZ
  refine ⟨?_,?_,?_,?_,hstay,hya,hyt,hqa,hqt⟩
  · rw [h.Y i,hY',image_union,hYfixed,image_of_range]
    rfl
  · rw [h.Q i,hQ',image_union,hQfixed,image_of_range]
    rfl
  · rw [h.Z i,hZ',image_union,hfixed,image_of_range]
    rfl
  · rw [Set.disjoint_left] at hdis ⊢
    rintro x ⟨y,rfl⟩ hx
    change (M i).move (1,(canonicalPush O B X i).push (1,y)) ∈
      interior (((canonicalSlabs O B X).Yslabs i).carrier ∪
        ((canonicalSlabs O B X).Qslabs i).carrier) at hx
    have he := (M i).on_slabs 1 _ (interior_subset hx)
    have hy := (M i).injective 1 he
    rw [hy] at hx
    exact hdis ⟨y,rfl⟩ hx

end Poincare4D.H2L
