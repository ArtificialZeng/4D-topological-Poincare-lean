import H2NLayoutOf

/-! A2 on the parametric layout, the R2 instance, and the accepted
layout as the instance `D = designedFit O`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2R5 H2J A2X NativeComparisonTransport H1.Handle H1.Handle.H1F H2K

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {O : AnchoredOutput seed}

theorem short_yToward_in_QOf (D : FitFamily O) (hb : ∀ i, (D i).b = (designedFit O i).b) (i : ℕ) :
    (YslabsOf D i).toward.carrier ⊆ (canonicalWindows O).Q i := by
  rintro _ ⟨⟨p,a⟩,⟨hp,ha⟩,rfl⟩
  have hdep : (a:ℝ) ≤ 2*squeezeScale O i := ha.2
  have hb' := (D i).b_pos
  have hf := (D i).fit
  have he := hb i
  have hlt : (a:ℝ) < (D i).upperClearance := by
    change (a:ℝ) ≤ 2*((designedFit O i).b/2) at hdep
    rw [← he] at hdep
    linarith
  exact (D i).upper_contained p (Or.inl (Or.inl hp)) a hlt

theorem short_yAway_enlargesOf (D : FitFamily O) :
    ((YslabsOf D 1).away.carrier \ (canonicalWindows O).Y 1).Nonempty := by
  have h := canonical_selection O
  have hn : 0 < (canonicalWindows O).first 1 := by
    rw [← first_zero_of_e1R2 h]
    exact e1_first_strict h.1 (by decide : 0 < 1)
  obtain ⟨p,hp,he⟩ := (D 1).yAway_extends hn
  exact ⟨foot U p,⟨(p,collarZero),⟨hp,le_rfl,(shortDepth_pos O 1).le⟩,rfl⟩,he⟩

theorem short_slab_onOf (D : FitFamily O) (i : ℕ) (j : SlabRole) :
    SlabOn (slabCarvingOf D i j) (sideSet U (slabSide O i j)) := by
  intro p hp
  change foot U p ∈ sideSet U (slabSide O i j)
  rw [← foot_image_endBases]
  exact mem_image_of_mem _ (baseOf_side D i j hp)

/-- Frozen A2 on the layout over any fit family with the accepted squeeze scale. -/
theorem a2_on_jointOf (D : FitFamily O) (hb : ∀ i, (D i).b = (designedFit O i).b)
    (B X : ℕ → RelTriad U) :
    A2TargetR2 (jointLayoutOf D B X) (jointSlabsOf D B X) (jointPushOf D B X) := by
  refine ⟨⟨1,short_yAway_enlargesOf D⟩,fun i => ?_⟩
  let M := rawMotionAt O i
  let E := jointPushOf D B X i
  let fY := fun x : (canonicalWindows O).Y i =>
    smoothTrack O i (1,⟨x.val,forward_Y_in_whole i
      ((canonical_selection O).1.2.2.1 i).2.1.le x.property⟩)
  let fQ := fun x : (canonicalWindows O).Q i =>
    smoothTrack O i (1,⟨x.val,forward_Q_in_whole i
      ((canonical_selection O).1.2.2.1 i).1.le x.property⟩)
  have hY : range E.Ymap = M.finish '' range fY := range_comp M.finish fY
  have hQ : range E.Qmap = M.finish '' range fQ := range_comp M.finish fQ
  let fZ := fun x : whole O i => smoothTrack O i (1,x)
  have hZ : range (fun x : whole O i => E.push (1,x)) =
      M.finish '' range fZ := range_comp M.finish fZ
  have hy := short_slab_onOf D i .yAway
  have ht := short_slab_onOf D i .yToward
  have hqa := short_slab_onOf D i .qAway
  have hqt := short_slab_onOf D i .qToward
  change SlabOn (slabCarvingOf D i .yAway) (sideSet U (lowerSide (canonicalWindows O) i)) at hy
  change SlabOn (slabCarvingOf D i .yToward) (sideSet U (upperSide (canonicalWindows O) i)) at ht
  change SlabOn (slabCarvingOf D i .qAway) (sideSet U (upperSide (canonicalWindows O) i)) at hqa
  change SlabOn (slabCarvingOf D i .qToward) (sideSet U (upperSide (canonicalWindows O) i)) at hqt
  rw [lowerSide_eq] at hy
  rw [upperSide_eq] at ht hqa hqt
  refine ⟨?_,?_,?_,?_,short_yToward_in_QOf D hb i,hy,ht,hqa,hqt⟩
  · change (yTriadOf D i).carrier = range E.Ymap ∪ (YslabsOf D i).carrier
    rw [hY]
    rfl
  · change (qTriadOf D i).carrier = range E.Qmap ∪ (QslabsOf D i).carrier
    rw [hQ]
    rfl
  · change (zTriadOf D i).carrier = range (fun x : whole O i => E.push (1,x)) ∪
      ((YslabsOf D i).carrier ∪ (QslabsOf D i).carrier)
    rw [hZ]
    rfl
  · refine (freeBand_off_slabsOf D i).mono_left ?_ |>.mono_right interior_subset
    rintro _ ⟨x,rfl⟩
    exact pushWith_free O (jointLayoutOf D B X) M x

/-! The accepted layout is the instance `D = designedFit O`. -/

theorem jointLayoutOf_designedFit (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    jointLayoutOf (designedFit O) B X = jointLayout O B X := rfl

theorem jointSlabsOf_designedFit (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    jointSlabsOf (designedFit O) B X = jointSlabs O B X := rfl

theorem jointPushOf_designedFit (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    jointPushOf (designedFit O) B X = jointPush O B X := rfl

/-! Layout revision R2. -/

def jointLayoutR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) : Layout (canonicalWindows O) :=
  jointLayoutOf (designedFitR2 O) B X

def jointSlabsR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    SlabLayout (jointLayoutR2 O B X) :=
  jointSlabsOf (designedFitR2 O) B X

def jointPushR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    SlabPushR2 (jointSlabsR2 O B X) i :=
  jointPushOf (designedFitR2 O) B X i

/-- Gate root: frozen A2 on the R2 layout. -/
theorem a2_on_jointR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    A2TargetR2 (jointLayoutR2 O B X) (jointSlabsR2 O B X) (jointPushR2 O B X) :=
  a2_on_jointOf (designedFitR2 O) (designedFitR2_b O) B X

end Poincare4D.H2N
