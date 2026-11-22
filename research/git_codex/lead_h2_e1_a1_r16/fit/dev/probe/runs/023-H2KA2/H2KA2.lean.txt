import H2KStatements
import H2KTrack

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2R5 H2J A2X NativeComparisonTransport H1.Handle H1.Handle.H1F

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable (O : AnchoredOutput seed)

def pushWith {i : ℕ} (L : Layout (canonicalWindows O)) (M : RawMotion O i) :
    SlabPushR2 (slabsFor O L) i where
  Y_in := (smoothPushFor O i L).Y_in
  Q_in := (smoothPushFor O i L).Q_in
  push := M.move.comp ⟨fun p => (p.1,smoothTrack O i p),
    continuous_fst.prodMk (smoothTrack O i).continuous⟩
  start x := by
    change M.move (0,smoothTrack O i (0,x)) = x.val
    rw [smoothTrack_start,M.starts]
  embedding t := by
    let : CompactSpace (whole O i) := isCompact_iff_compactSpace.mp (tail_shell_compact O _ _)
    have hc : Continuous (fun x : whole O i => M.move (t,smoothTrack O i (t,x))) :=
      M.move.continuous.comp (continuous_const.prodMk
        ((smoothTrack O i).continuous.comp (continuous_const.prodMk continuous_id)))
    exact hc.isClosedEmbedding ((M.injective t).comp (smoothTrack_embedding O i t).injective)
  fixed t x hx := by
    change M.move (t,smoothTrack O i (t,x)) = x.val
    rw [smoothTrack_fixed O i t x hx]
    exact M.fixed t x.val (fun h => hx h.2)

theorem pushWith_free {i : ℕ} (L : Layout (canonicalWindows O)) (M : RawMotion O i)
    (x : whole O i) : (pushWith O L M).push (1,x) ∈ freeBand O i :=
  M.free 1 (smoothTrack_finish_free O i x)

theorem short_yToward_in_Q (i : ℕ) :
    (Yslabs O i).toward.carrier ⊆ (canonicalWindows O).Q i := by
  let D := designedFit O i
  rintro _ ⟨⟨p,a⟩,⟨hp,ha⟩,rfl⟩
  have hdep : (a:ℝ) ≤ 2*squeezeScale O i := ha.2
  have hb := D.b_pos
  have hf := D.fit
  have hlt : (a:ℝ) < D.upperClearance := by
    change (a:ℝ) ≤ 2*(D.b/2) at hdep
    linarith
  exact D.upper_contained p (Or.inl (Or.inl hp)) a hlt

theorem short_yAway_enlarges :
    ((Yslabs O 1).away.carrier \ (canonicalWindows O).Y 1).Nonempty := by
  have h := canonical_selection O
  have hn : 0 < (canonicalWindows O).first 1 := by
    rw [← first_zero_of_e1R2 h]
    exact e1_first_strict h.1 (by decide : 0 < 1)
  obtain ⟨p,hp,he⟩ := (designedFit O 1).yAway_extends hn
  exact ⟨foot U p,⟨(p,collarZero),⟨hp,le_rfl,(shortDepth_pos O 1).le⟩,rfl⟩,he⟩

theorem short_slab_on (i : ℕ) (j : SlabRole) :
    SlabOn (slabCarving O i j) (sideSet U (slabSide O i j)) := by
  intro p hp
  change foot U p ∈ sideSet U (slabSide O i j)
  rw [← foot_image_endBases]
  exact mem_image_of_mem _ (baseFor_side O i j hp)

variable {O}

/-- Marked raw pieces after one common correction of the smooth track.
The slab marks are already supplied by the certified fit. -/
structure OpenedCarriers (O : AnchoredOutput seed) where
  motion : ∀ i, RawMotion O i
  Y : ℕ → RelTriad U
  Q : ℕ → RelTriad U
  Z : ℕ → RelTriad U
  Y_eq : ∀ i, (Y i).carrier =
    (motion i).finish '' (range (fun x : (canonicalWindows O).Y i =>
      smoothTrack O i (1,⟨x.val,forward_Y_in_whole i
        ((canonical_selection O).1.2.2.1 i).2.1.le x.property⟩))) ∪ (Yslabs O i).carrier
  Q_eq : ∀ i, (Q i).carrier =
    (motion i).finish '' (range (fun x : (canonicalWindows O).Q i =>
      smoothTrack O i (1,⟨x.val,forward_Q_in_whole i
        ((canonical_selection O).1.2.2.1 i).1.le x.property⟩))) ∪ (Qslabs O i).carrier
  Z_eq : ∀ i, (Z i).carrier =
    (motion i).finish '' (range (fun x : whole O i => smoothTrack O i (1,x))) ∪
      ((Yslabs O i).carrier ∪ (Qslabs O i).carrier)

def layoutOf (C : OpenedCarriers O) (B X : ℕ → RelTriad U) : Layout (canonicalWindows O) :=
  ⟨C.Y,C.Q,C.Z,B,X⟩

private theorem range_composed {α β γ : Type} (g : β → γ) (f : α → β) :
    range (fun x => g (f x)) = g '' range f := by
  exact range_comp g f

theorem a2_of_openedCarriers (C : OpenedCarriers O) (B X : ℕ → RelTriad U) :
    A2TargetR2 (layoutOf C B X) (slabsFor O (layoutOf C B X))
      (fun i => pushWith O (layoutOf C B X) (C.motion i)) := by
  let L := layoutOf C B X
  refine ⟨⟨1,short_yAway_enlarges O⟩,fun i => ?_⟩
  let M := C.motion i
  let E := pushWith O L M
  let fY := fun x : (canonicalWindows O).Y i =>
    smoothTrack O i (1,⟨x.val,forward_Y_in_whole i
      ((canonical_selection O).1.2.2.1 i).2.1.le x.property⟩)
  let fQ := fun x : (canonicalWindows O).Q i =>
    smoothTrack O i (1,⟨x.val,forward_Q_in_whole i
      ((canonical_selection O).1.2.2.1 i).1.le x.property⟩)
  have hY : range E.Ymap = M.finish '' range fY := range_composed M.finish fY
  have hQ : range E.Qmap = M.finish '' range fQ := range_composed M.finish fQ
  let fZ := fun x : whole O i => smoothTrack O i (1,x)
  have hZ : range (fun x : whole O i => E.push (1,x)) =
      M.finish '' range fZ := range_composed M.finish fZ
  have hy := short_slab_on O i .yAway
  have ht := short_slab_on O i .yToward
  have hqa := short_slab_on O i .qAway
  have hqt := short_slab_on O i .qToward
  change SlabOn (slabCarving O i .yAway) (sideSet U (lowerSide (canonicalWindows O) i)) at hy
  change SlabOn (slabCarving O i .yToward) (sideSet U (upperSide (canonicalWindows O) i)) at ht
  change SlabOn (slabCarving O i .qAway) (sideSet U (upperSide (canonicalWindows O) i)) at hqa
  change SlabOn (slabCarving O i .qToward) (sideSet U (upperSide (canonicalWindows O) i)) at hqt
  rw [lowerSide_eq] at hy
  rw [upperSide_eq] at ht hqa hqt
  refine ⟨?_,?_,?_,?_,short_yToward_in_Q O i,hy,ht,hqa,hqt⟩
  · change (C.Y i).carrier = range E.Ymap ∪ (Yslabs O i).carrier
    rw [hY]
    exact C.Y_eq i
  · change (C.Q i).carrier = range E.Qmap ∪ (Qslabs O i).carrier
    rw [hQ]
    exact C.Q_eq i
  · change (C.Z i).carrier = range (fun x : whole O i => E.push (1,x)) ∪
      ((Yslabs O i).carrier ∪ (Qslabs O i).carrier)
    rw [hZ]
    exact C.Z_eq i
  · refine (freeBand_off_slabs O i).mono_left ?_ |>.mono_right interior_subset
    rintro _ ⟨x,rfl⟩
    exact pushWith_free O L M x

end Poincare4D.H2K
