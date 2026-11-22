import H2NFitR2
import H2KJointLayout

/-! The joint layout, parametric in the fit family.

The accepted construction reads the fit only through its four bases (the
slab footprints), its squeeze scale `b` (through `squeezeScale`, which feeds
the smooth track, the raw motion and the slab depth), and, in A2, the fields
`b_pos`, `fit`, `upper_contained`, `yAway_extends`, the side and disjointness
fields.  Here the bases are read from an arbitrary family `D`; the squeeze
scale stays the accepted `squeezeScale O i`, and A2 needs only
`(D i).b = (designedFit O i).b`.  The accepted layout is the instance
`D = designedFit O` (`jointLayoutOf_designedFit`, by `rfl`). -/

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

variable (O : AnchoredOutput seed)

/-- A fit family on the anchored windows. -/
abbrev FitFamily := ∀ i, SharpFittedPatches (canonicalWindows O) i

variable {O}

def baseOf (D : FitFamily O) (i : ℕ) : SlabRole → Set (P ⊕ U)
  | .yAway => (D i).yAway
  | .yToward => (D i).yToward
  | .qAway => (D i).qAway
  | .qToward => (D i).qToward

theorem baseOf_compact (D : FitFamily O) (i : ℕ) (j : SlabRole) : IsCompact (baseOf D i j) := by
  cases j
  · exact (D i).yAway_compact
  · exact (D i).yToward_compact
  · exact (D i).qAway_compact
  · exact (D i).qToward_compact

theorem baseOf_side (D : FitFamily O) (i : ℕ) (j : SlabRole) :
    baseOf D i j ⊆ endBases U (slabSide O i j) := by
  cases j
  · exact (D i).yAway_side
  · exact (D i).yToward_side
  · exact (D i).qAway_side
  · exact (D i).qToward_side

theorem awayOf_off_upper (D : FitFamily O) (i : ℕ) (j : SlabRole)
    (h : slabSide O i j = upperSide (canonicalWindows O) i) :
    Disjoint (baseOf D i .yAway) (baseOf D i j) :=
  (bases_at_different_ends (U := U) (by rw [h]; exact lowerSide_ne_upper O i)).mono
    (baseOf_side D i .yAway) (baseOf_side D i j)

theorem baseOf_pairwise (D : FitFamily O) (i : ℕ) :
    Pairwise (fun j k => Disjoint (baseOf D i j) (baseOf D i k)) := by
  intro j k h
  cases j <;> cases k
  all_goals try exact False.elim (h rfl)
  · exact awayOf_off_upper D i _ rfl
  · exact awayOf_off_upper D i _ rfl
  · exact awayOf_off_upper D i _ rfl
  · exact (awayOf_off_upper D i _ rfl).symm
  · exact (D i).yToward_disjoint_qAway
  · exact (D i).yToward_disjoint_qToward
  · exact (awayOf_off_upper D i _ rfl).symm
  · exact (D i).yToward_disjoint_qAway.symm
  · exact (D i).qAway_disjoint_qToward
  · exact (awayOf_off_upper D i _ rfl).symm
  · exact (D i).yToward_disjoint_qToward.symm
  · exact (D i).qAway_disjoint_qToward.symm

def slabTriadOf (D : FitFamily O) (i : ℕ) (j : SlabRole) : RelTriad U :=
  footprintTriad (boundaryCollar U) (baseOf D i j) (baseOf_compact D i j)
    collarZero (shortDepth O i) (shortDepth_pos O i)

def slabCarvingOf (D : FitFamily O) (i : ℕ) (j : SlabRole) :
    CarvedSlab (boundaryCollar U) (slabTriadOf D i j) :=
  carveFootprint (boundaryCollar U) (baseOf D i j) (baseOf_compact D i j)
    collarZero (shortDepth O i) (shortDepth_pos O i)

def YslabsOf (D : FitFamily O) (i : ℕ) : SlabPair (boundaryCollar U) :=
  ⟨slabTriadOf D i .yAway,slabTriadOf D i .yToward,slabCarvingOf D i .yAway,slabCarvingOf D i .yToward⟩

def QslabsOf (D : FitFamily O) (i : ℕ) : SlabPair (boundaryCollar U) :=
  ⟨slabTriadOf D i .qAway,slabTriadOf D i .qToward,slabCarvingOf D i .qAway,slabCarvingOf D i .qToward⟩

def slabsForOf (D : FitFamily O) (L : Layout (canonicalWindows O)) : SlabLayout L :=
  ⟨boundaryCollar U,YslabsOf D,QslabsOf D⟩

theorem freeBand_off_slabOf (D : FitFamily O) (i : ℕ) (j : SlabRole) :
    Disjoint (freeBand O i) (slabTriadOf D i j).carrier := by
  apply disjoint_left.2
  rintro _ hx ⟨⟨p,a⟩,⟨hp,ha⟩,rfl⟩
  have hlev := level_of_footprint (baseOf_side D i j hp) a
  have hdepth : (a : ℝ) ≤ 2*squeezeScale O i := ha.2
  have h := squeezeScale_pos O i
  change level U ((boundaryCollar U).map (p,a)) ∈
    Ioo (3*squeezeScale O i/8) (1-3*squeezeScale O i/8) at hx
  rw [hlev] at hx
  split at hx
  · linarith [hx.1]
  · linarith [hx.2]

theorem freeBand_off_slabsOf (D : FitFamily O) (i : ℕ) :
    Disjoint (freeBand O i) ((YslabsOf D i).carrier ∪ (QslabsOf D i).carrier) :=
  (disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨freeBand_off_slabOf D i .yAway,
    freeBand_off_slabOf D i .yToward⟩,disjoint_union_right.2 ⟨freeBand_off_slabOf D i .qAway,
    freeBand_off_slabOf D i .qToward⟩⟩)

theorem slab_carriers_pairwiseOf (D : FitFamily O) (i : ℕ) :
    Pairwise (fun j k => Disjoint (slabTriadOf D i j).carrier (slabTriadOf D i k).carrier) := by
  intro j k h
  apply disjoint_left.2
  rintro x ⟨p,hp,rfl⟩ ⟨q,hq,hqp⟩
  have he := (boundaryCollar U).embedding.injective hqp
  subst q
  exact (disjoint_left.1 (baseOf_pairwise D i h)) hp.1 hq.1

def ySlabMarksOf (D : FitFamily O) (i : ℕ) : RelTriad U :=
  disjointTriadUnion (slabTriadOf D i .yAway) (slabTriadOf D i .yToward)
    (slab_carriers_pairwiseOf D i (show SlabRole.yAway ≠ .yToward by decide))

def qSlabMarksOf (D : FitFamily O) (i : ℕ) : RelTriad U :=
  disjointTriadUnion (slabTriadOf D i .qAway) (slabTriadOf D i .qToward)
    (slab_carriers_pairwiseOf D i (show SlabRole.qAway ≠ .qToward by decide))

def allSlabMarksOf (D : FitFamily O) (i : ℕ) : RelTriad U :=
  disjointTriadUnion (ySlabMarksOf D i) (qSlabMarksOf D i)
    (disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨
      slab_carriers_pairwiseOf D i (show SlabRole.yAway ≠ .qAway by decide),
      slab_carriers_pairwiseOf D i (show SlabRole.yAway ≠ .qToward by decide)⟩,
      disjoint_union_right.2 ⟨
      slab_carriers_pairwiseOf D i (show SlabRole.yToward ≠ .qAway by decide),
      slab_carriers_pairwiseOf D i (show SlabRole.yToward ≠ .qToward by decide)⟩⟩)

theorem image_off_slabsOf (D : FitFamily O) (i : ℕ)
    {C : Set (W U)} (hC : C ⊆ freeBand O i) :
    Disjoint ((rawMotionAt O i).finish '' C) ((allSlabMarksOf D i).carrier) := by
  apply (freeBand_off_slabsOf D i).mono_left
  rintro _ ⟨x,hx,rfl⟩
  exact (rawMotionAt O i).free 1 (hC hx)

def yTriadOf (D : FitFamily O) (i : ℕ) : RelTriad U :=
  disjointTriadUnion (markImage (rawMotionAt O i) (ySpec O i).rawMarking) (ySlabMarksOf D i)
    ((image_off_slabsOf D i (smoothImage_free O i
      (forward_Y_in_whole i ((canonical_selection O).1.2.2.1 i).2.1.le))).mono_right subset_union_left)

def qTriadOf (D : FitFamily O) (i : ℕ) : RelTriad U :=
  disjointTriadUnion (markImage (rawMotionAt O i) (qSpec O i).rawMarking) (qSlabMarksOf D i)
    ((image_off_slabsOf D i (smoothImage_free O i
      (forward_Q_in_whole i ((canonical_selection O).1.2.2.1 i).1.le))).mono_right subset_union_right)

def zTriadOf (D : FitFamily O) (i : ℕ) : RelTriad U :=
  disjointTriadUnion (markImage (rawMotionAt O i) (zRawMarking O i)) (allSlabMarksOf D i)
    (image_off_slabsOf D i (smoothImage_free O i (Subset.rfl : whole O i ⊆ whole O i)))

def jointLayoutOf (D : FitFamily O) (B X : ℕ → RelTriad U) : Layout (canonicalWindows O) :=
  ⟨yTriadOf D,qTriadOf D,zTriadOf D,B,X⟩

def jointSlabsOf (D : FitFamily O) (B X : ℕ → RelTriad U) : SlabLayout (jointLayoutOf D B X) :=
  slabsForOf D (jointLayoutOf D B X)

def pushWithOf (D : FitFamily O) {i : ℕ} (L : Layout (canonicalWindows O)) (M : RawMotion O i) :
    SlabPushR2 (slabsForOf D L) i where
  Y_in := (smoothPushFor O i L).Y_in
  Q_in := (smoothPushFor O i L).Q_in
  push := M.move.comp ⟨fun p => (p.1,smoothTrack O i p),
    continuous_fst.prodMk (smoothTrack O i).continuous⟩
  start := (pushWith O L M).start
  embedding := (pushWith O L M).embedding
  fixed := (pushWith O L M).fixed

def jointPushOf (D : FitFamily O) (B X : ℕ → RelTriad U) (i : ℕ) :
    SlabPushR2 (jointSlabsOf D B X) i :=
  pushWithOf D (jointLayoutOf D B X) (rawMotionAt O i)

end Poincare4D.H2N
