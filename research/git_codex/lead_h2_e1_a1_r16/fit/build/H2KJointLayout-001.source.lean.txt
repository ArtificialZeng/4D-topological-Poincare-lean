import H2KChamberMarks
import H2KMarkImage
import H2KA2

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def ySlabMarks (O : AnchoredOutput seed) (i : ℕ) : RelTriad U :=
  disjointTriadUnion (slabTriad O i .yAway) (slabTriad O i .yToward)
    (slab_carriers_pairwise O i (show SlabRole.yAway ≠ .yToward by decide))

def qSlabMarks (O : AnchoredOutput seed) (i : ℕ) : RelTriad U :=
  disjointTriadUnion (slabTriad O i .qAway) (slabTriad O i .qToward)
    (slab_carriers_pairwise O i (show SlabRole.qAway ≠ .qToward by decide))

def allSlabMarks (O : AnchoredOutput seed) (i : ℕ) : RelTriad U :=
  disjointTriadUnion (ySlabMarks O i) (qSlabMarks O i)
    (disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨
      slab_carriers_pairwise O i (show SlabRole.yAway ≠ .qAway by decide),
      slab_carriers_pairwise O i (show SlabRole.yAway ≠ .qToward by decide)⟩,
      disjoint_union_right.2 ⟨
      slab_carriers_pairwise O i (show SlabRole.yToward ≠ .qAway by decide),
      slab_carriers_pairwise O i (show SlabRole.yToward ≠ .qToward by decide)⟩⟩)

private theorem image_off_slabs (O : AnchoredOutput seed) (i : ℕ)
    {C : Set (W U)} (hC : C ⊆ freeBand O i) :
    Disjoint ((rawMotionAt O i).finish '' C) ((allSlabMarks O i).carrier) := by
  apply (freeBand_off_slabs O i).mono_left
  rintro _ ⟨x,hx,rfl⟩
  exact (rawMotionAt O i).free 1 (hC hx)

def yTriad (O : AnchoredOutput seed) (i : ℕ) : RelTriad U :=
  disjointTriadUnion (markImage (rawMotionAt O i) (ySpec O i).rawMarking) (ySlabMarks O i)
    ((image_off_slabs O i (smoothImage_free O i
      (forward_Y_in_whole i ((canonical_selection O).1.2.2.1 i).2.1.le))).mono_right subset_union_left)

def qTriad (O : AnchoredOutput seed) (i : ℕ) : RelTriad U :=
  disjointTriadUnion (markImage (rawMotionAt O i) (qSpec O i).rawMarking) (qSlabMarks O i)
    ((image_off_slabs O i (smoothImage_free O i
      (forward_Q_in_whole i ((canonical_selection O).1.2.2.1 i).1.le))).mono_right subset_union_right)

def zRawMarking (O : AnchoredOutput seed) (i : ℕ) : RelTriad U :=
  extendProduct emptyMarking (rawZ_compact O i)
    (capAt_compact O i (yLowerEnd O i) (rawZ_compact O i))
    (capAt_compact O i (!yLowerEnd O i) (rawZ_compact O i))
    (empty_subset _) inter_subset_left inter_subset_left
    (fun _ h => h.elim) (fun _ h => h.elim)

def zTriad (O : AnchoredOutput seed) (i : ℕ) : RelTriad U :=
  disjointTriadUnion (markImage (rawMotionAt O i) (zRawMarking O i)) (allSlabMarks O i)
    (image_off_slabs O i (smoothImage_free O i (Subset.rfl : whole O i ⊆ whole O i)))

def openedFit (O : AnchoredOutput seed) : OpenedCarriers O where
  motion := rawMotionAt O
  Y := yTriad O
  Q := qTriad O
  Z := zTriad O
  Y_eq := fun _ => rfl
  Q_eq := fun _ => rfl
  Z_eq := fun _ => rfl

/-- One named designed layout, with its new geometric marks and exact
carrier images fixed on the anchored H1 output. -/
def jointLayout (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    Layout (canonicalWindows O) := layoutOf (openedFit O) B X

def jointSlabs (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    SlabLayout (jointLayout O B X) := slabsFor O (jointLayout O B X)

def jointPush (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    SlabPushR2 (jointSlabs O B X) i :=
  pushWith O (jointLayout O B X) (rawMotionAt O i)

theorem a2_on_joint (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    A2TargetR2 (jointLayout O B X) (jointSlabs O B X) (jointPush O B X) :=
  a2_of_openedCarriers (openedFit O) B X

end Poincare4D.H2K
