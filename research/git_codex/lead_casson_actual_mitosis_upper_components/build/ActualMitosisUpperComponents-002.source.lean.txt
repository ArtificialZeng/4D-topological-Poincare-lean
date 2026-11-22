import R34Row4

/-! The placed upper six components of an actual thirteen-stage internal tower.
Zero-based depths 6 through 11 are Freedman's stages 7 through 12.
The supplied map is the original marked placement in the old six-stage tower. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique)
open CassonDesignRealization.ArbitraryTree
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (levelSet antitone_levelSet
  block_not_mem_two_levels)
open PlacementContractR3 (Stage Spines stageMap blockIn physicalBoundary rootMark RootTorus
  lowerSpine connecting)
open Thm51Rows34 (InternalTower castTorus)

/-- The ancestor at the first depth of the actual upper six levels. -/
def upperAncestor (T : LevelTree) (k : ℕ) : Vertex T (6+k) → Vertex T 6 :=
  Nat.rec (motive := fun j => Vertex T (6+j) → Vertex T 6) id
    (fun j prev w => prev (T.children (6+j) w).1) k

theorem region_subset_upperAncestor (T : LevelTree) (k : ℕ) (w : Vertex T (6+k)) :
    region T (6+k) w ⊆ region T 6 (upperAncestor T k w) := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    exact (region_nested T (6+k) w).trans (ih (T.children (6+k) w).1)

/-- The original blocks in one of the upper sub-towers, in the truncation at depth 11. -/
def upperSix (T : LevelTree) (v : Vertex T 6) : Set (Stage T 11) :=
  ⋃ k : Fin 6, ⋃ w : {w : Vertex T (6+k.val) // upperAncestor T k.val w = v},
    range (blockIn T 11 (6+k.val) (by omega) w.val)

/-- The same six levels, with every original block and no imposed partition. -/
def upperSixAll (T : LevelTree) : Set (Stage T 11) :=
  ⋃ k : Fin 6, ⋃ w : Vertex T (6+k.val),
    range (blockIn T 11 (6+k.val) (by omega) w)

theorem iUnion_upperSix (T : LevelTree) : (⋃ v, upperSix T v) = upperSixAll T := by
  ext x
  simp only [upperSix, upperSixAll, mem_iUnion]
  constructor
  · rintro ⟨v, k, ⟨w, _⟩, hw⟩
    exact ⟨k, w, hw⟩
  · rintro ⟨k, w, hw⟩
    exact ⟨upperAncestor T k.val w, k, ⟨w, rfl⟩, hw⟩

theorem isCompact_upperSix (T : LevelTree) (v : Vertex T 6) : IsCompact (upperSix T v) := by
  classical
  unfold upperSix
  exact isCompact_iUnion fun k => isCompact_iUnion fun w => isCompact_range
    (blockIn T 11 (6+k.val) (by omega) w.val).continuous

theorem upperSix_subset_region (T : LevelTree) (v : Vertex T 6)
    {x : Stage T 11} (hx : x ∈ upperSix T v) : x.val ∈ region T 6 v := by
  simp only [upperSix, mem_iUnion] at hx
  obtain ⟨k, ⟨w, hw⟩, p, rfl⟩ := hx
  have h : nodeBlock T (6+k.val) w p ∈ region T 6 (upperAncestor T k.val w) :=
    region_subset_upperAncestor T k.val w ⟨block (T.sign (6+k.val) w) p, rfl⟩
  rw [hw] at h
  exact h

theorem pairwise_disjoint_upperSix (T : LevelTree) :
    Pairwise (fun v w : Vertex T 6 => Disjoint (upperSix T v) (upperSix T w)) := by
  intro v w hv
  exact disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp (disjoint_regions T 6 hv) (upperSix_subset_region T v hx)
      (upperSix_subset_region T w hy)

theorem rootOuter_not_mem_firstLevel (T : LevelTree) (a : RootTorus T) :
    rootOuter T a ∉ levelSet T 1 := by
  intro ha
  obtain ⟨v, x, hx⟩ := mem_iUnion.mp ha
  change nodeEmbedding T 0 (T.children 0 v).1
    (cap (T.sign 0 (T.children 0 v).1) (T.children 0 v).2 (T.kinkCount 1 v) x) =
      rootOuter T a at hx
  generalize he : T.children 0 v = p at hx
  rcases p with ⟨p,k⟩
  have hp := rootVertex_unique T p
  subst p
  change cap (T.sign 0 (rootVertex T)) k (T.kinkCount 1 v) x = rootOuter T a at hx
  exact outer_not_mem_cap (T.sign 0 (rootVertex T)) k (T.kinkCount 1 v) a ⟨x,hx⟩

theorem rootMark_val (T : LevelTree) (m : ℕ) (a : RootTorus T) :
    (rootMark T m a).val = rootOuter T a := by
  change nodeEmbedding T 0 (rootVertex T)
    (block (T.sign 0 (rootVertex T)) (FiniteCorrectedOuterMark.correctedMark
      (T.sign 0 (rootVertex T)) a)) = _
  rw [block_outer]
  rfl

/-- Inclusion of the actual twelve-stage truncation into the given thirteen-stage source,
followed by the original marked Mitosis placement. -/
def placedTruncation {Q T : LevelTree} (I : InternalTower Q 5 T 12) :
    C(Stage T 11, Stage Q 5) :=
  I.into.comp (stageMap T (by decide : 11 ≤ 12))

def placedUpperSix {Q T : LevelTree} (I : InternalTower Q 5 T 12)
    (v : Vertex T 6) : Set (Stage Q 5) :=
  placedTruncation I '' upperSix T v

theorem isEmbedding_placedTruncation {Q T : LevelTree} (I : InternalTower Q 5 T 12) :
    IsEmbedding (placedTruncation I) := by
  apply I.embedding.comp
  exact IsEmbedding.inclusion (PlacementContractR3.stageSet_mono T (by decide : 11 ≤ 12))

theorem isCompact_placedUpperSix {Q T : LevelTree} (I : InternalTower Q 5 T 12)
    (v : Vertex T 6) : IsCompact (placedUpperSix I v) :=
  (isCompact_upperSix T v).image (placedTruncation I).continuous

theorem pairwise_disjoint_placedUpperSix {Q T : LevelTree} (I : InternalTower Q 5 T 12) :
    Pairwise (fun v w : Vertex T 6 => Disjoint (placedUpperSix I v) (placedUpperSix I w)) := by
  intro v w hv
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
  have he : y = x := (isEmbedding_placedTruncation I).injective h
  exact disjoint_left.mp (pairwise_disjoint_upperSix T hv) hx (he ▸ hy)

theorem iUnion_placedUpperSix {Q T : LevelTree} (I : InternalTower Q 5 T 12) :
    (⋃ v, placedUpperSix I v) = placedTruncation I '' upperSixAll T := by
  simp only [placedUpperSix, ← image_iUnion, iUnion_upperSix]

private theorem castTorus_cancel {a b : ℕ} (h : a = b) (x : FiniteKinkPorts.OuterTorus b) :
    castTorus h (castTorus h.symm x) = x := by
  cases h
  rfl

theorem placedUpperSix_avoids_boundary {Q T : LevelTree} (I : InternalTower Q 5 T 12)
    (v : Vertex T 6) : Disjoint (placedUpperSix I v) (physicalBoundary Q 5) := by
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ hb
  have hr : placedTruncation I x ∈ range (rootMark Q 5) := by
    rw [← I.boundary_meet]
    exact ⟨mem_range_self (stageMap T (by decide : 11 ≤ 12) x), hb⟩
  obtain ⟨b, hb⟩ := hr
  let a : RootTorus T := castTorus I.rootKinks_eq.symm b
  have hmark : I.into (rootMark T 12 a) = rootMark Q 5 b :=
    (I.root_eq a).trans (congrArg (rootMark Q 5) (castTorus_cancel I.rootKinks_eq b))
  have hx' : stageMap T (by decide : 11 ≤ 12) x = rootMark T 12 a :=
    I.embedding.injective (hb.symm.trans hmark.symm)
  have hval : x.val = rootOuter T a := (congrArg Subtype.val hx').trans (rootMark_val T 12 a)
  exact rootOuter_not_mem_firstLevel T a (hval ▸ (antitone_levelSet T (by decide : 1 ≤ 6))
    (mem_iUnion.mpr ⟨v, upperSix_subset_region T v hx⟩))

/-- Even the deepest of the four retained lower spines lies below the
whole caps carrying the upper six blocks. -/
theorem lowerFourSpine_avoids_upperLevel (T : LevelTree) (D : Spines T 12)
    {x : Stage T 12} (hx : x ∈ lowerSpine D ⟨3, by decide⟩) :
    x.val ∉ levelSet T 6 := by
  rcases hx with h | h
  · obtain ⟨d, hd⟩ := mem_iUnion.mp h
    obtain ⟨v, p, rfl⟩ := mem_iUnion.mp hd
    have hdepth : d.val < 4 := d.isLt
    exact fun hu =>
      block_not_mem_two_levels T d.val v (FiniteKinkCore.coreDisk (T.sign d.val v) p)
        ((antitone_levelSet T (by omega : d.val+2 ≤ 6)) hu)
  · obtain ⟨d, hd⟩ := mem_iUnion.mp h
    obtain ⟨a, p, rfl⟩ := mem_iUnion.mp hd
    have hdepth : d.val < 3 := d.isLt
    exact fun hu =>
      block_not_mem_two_levels T d.val a.1 (connecting D ⟨d.val, by omega⟩ a p)
        ((antitone_levelSet T (by omega : d.val+2 ≤ 6)) hu)

/-- The actual placed upper components miss the old fourth spine when
the supplied placement has the original fourth-spine Agreement. -/
theorem placedUpperSix_avoids_protected_spines {Q T : LevelTree}
    (I : InternalTower Q 5 T 12) (S : Spines Q 5) (D : Spines T 12)
    (hA : I.Agreement S D 3 (by decide) (by decide)) (v : Vertex T 6) :
    Disjoint (placedUpperSix I v) (lowerSpine S ⟨3, by decide⟩) := by
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ hs
  change I.into '' lowerSpine D ⟨3, by decide⟩ = lowerSpine S ⟨3, by decide⟩ at hA
  obtain ⟨y, hy, hyx⟩ := hA.symm ▸ hs
  have he : x.val = y.val := congrArg Subtype.val (I.embedding.injective hyx).symm
  exact lowerFourSpine_avoids_upperLevel T D hy
    (he ▸ mem_iUnion.mpr ⟨v, upperSix_subset_region T v hx⟩)

end Poincare4D.ActualMitosis
