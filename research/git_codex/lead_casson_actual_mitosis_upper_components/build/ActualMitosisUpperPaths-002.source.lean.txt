import ActualMitosisUpperComponents
import Poincare4D.FiniteKinkAttachmentPaths

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage blockIn)
open Thm51Rows34 (InternalTower)

private theorem upperBlock_subset (T : LevelTree) (v : Vertex T 6)
    (k : ℕ) (hk : k < 6) (w : Vertex T (6+k)) (hw : upperAncestor T k w = v) :
    range (blockIn T 11 (6+k) (by omega) w) ⊆ upperSix T v := by
  intro x hx
  exact mem_iUnion.mpr ⟨⟨k,hk⟩, mem_iUnion.mpr ⟨⟨w,hw⟩,hx⟩⟩

private theorem upper_joinedIn (T : LevelTree) (v : Vertex T 6)
    (b : Stage T 11) (hb : b ∈ range (blockIn T 11 6 (by decide) v))
    (k : ℕ) (hk : k < 6) (w : Vertex T (6+k)) (hw : upperAncestor T k w = v)
    (x : Stage T 11) (hx : x ∈ range (blockIn T 11 (6+k) (by omega) w)) :
    JoinedIn (upperSix T v) b x := by
  induction k generalizing x with
  | zero =>
    change w = v at hw
    subst w
    exact ((isPathConnected_range (blockIn T 11 6 (by decide) v).continuous).joinedIn
      b hb x hx).mono (upperBlock_subset T v 0 (by decide) v rfl)
  | succ k ih =>
    let a := (T.children (6+k) w).1
    let s := FiniteKinkAttachmentPaths.markingPoint (T.kinkCount (6+(k+1)) w)
    let p := CoreFramedTubeBridge.explicitAttachMap (T.sign (6+k) a)
      (fun _ => T.kinkCount (6+(k+1)) w) (T.children (6+k) w).2 s
    let q := FiniteCorrectedOuterMark.correctedMark (T.sign (6+(k+1)) w) s
    let y := blockIn T 11 (6+k) (by omega) a p
    have hy : y = blockIn T 11 (6+(k+1)) (by omega) w q := by
      apply Subtype.ext
      exact (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff
        T (6+k) w p q).mpr ⟨s,rfl,rfl⟩
    have h₁ := ih (by omega) a hw y (mem_range_self p)
    have h₂ := (isPathConnected_range (blockIn T 11 (6+(k+1)) (by omega) w).continuous).joinedIn
      y ⟨q,hy.symm⟩ x hx
    exact h₁.trans (h₂.mono (upperBlock_subset T v (k+1) hk w hw))

/-- Actual paths travel through the original corrected attaching tori. -/
theorem isPathConnected_upperSix (T : LevelTree) (v : Vertex T 6) :
    IsPathConnected (upperSix T v) := by
  let p := FiniteKinkFundamentalGroup.actualBasepoint (T.sign 6 v)
  let b := blockIn T 11 6 (by decide) v p
  have hb : b ∈ range (blockIn T 11 6 (by decide) v) := mem_range_self p
  refine ⟨b, upperBlock_subset T v 0 (by decide) v rfl hb, ?_⟩
  intro x hx
  simp only [upperSix, mem_iUnion] at hx
  obtain ⟨k, ⟨w, hw⟩, h⟩ := hx
  exact upper_joinedIn T v b hb k.val k.isLt w hw x h

theorem isPathConnected_placedUpperSix {Q T : LevelTree} (I : InternalTower Q 5 T 12)
    (v : Vertex T 6) : IsPathConnected (placedUpperSix I v) :=
  (isPathConnected_upperSix T v).image (placedTruncation I).continuous

/-- The pieces are the connected components of the actual placed union. -/
theorem connectedComponentIn_placedUpperSix {Q T : LevelTree} (I : InternalTower Q 5 T 12)
    (v : Vertex T 6) {x : Stage Q 5} (hx : x ∈ placedUpperSix I v) :
    connectedComponentIn (placedTruncation I '' upperSixAll T) x = placedUpperSix I v := by
  classical
  let A := placedUpperSix I v
  let B := ⋃ w : {w : Vertex T 6 // w ≠ v}, placedUpperSix I w.val
  let F := placedTruncation I '' upperSixAll T
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro y hyA hyB
    obtain ⟨w, hw⟩ := mem_iUnion.mp hyB
    exact disjoint_left.mp (pairwise_disjoint_placedUpperSix I w.property.symm) hyA hw
  have hF : F = A ∪ B := by
    dsimp only [F]
    rw [← iUnion_placedUpperSix I]
    ext y
    constructor
    · intro hy
      obtain ⟨w, hw⟩ := mem_iUnion.mp hy
      by_cases hv : w = v
      · subst w
        exact Or.inl hw
      · exact Or.inr (mem_iUnion.mpr ⟨⟨w, hv⟩, hw⟩)
    · rintro (hy | hy)
      · exact mem_iUnion.mpr ⟨v, hy⟩
      · obtain ⟨w, hw⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨w.val, hw⟩
  have hA : IsClosed A := (isCompact_placedUpperSix I v).isClosed
  have hB : IsClosed B := isClosed_iUnion_of_finite fun w =>
    (isCompact_placedUpperSix I w.val).isClosed
  have hAF : A ⊆ F := hF ▸ subset_union_left
  have hCF := connectedComponentIn_subset F x
  have hcover : connectedComponentIn F x ⊆ Bᶜ ∪ Aᶜ := by
    intro y hy
    rcases hF ▸ hCF hy with ha | hb
    · exact Or.inl (fun hh => disjoint_left.mp hAB ha hh)
    · exact Or.inr (fun hh => disjoint_left.mp hAB hh hb)
  have hpre : IsPreconnected A := (isPathConnected_placedUpperSix I v).isConnected.2
  refine Subset.antisymm ?_ (hpre.subset_connectedComponentIn hx hAF)
  intro y hy
  by_contra hyA
  obtain ⟨z, hz, hzB, hzA⟩ := isPreconnected_connectedComponentIn
    Bᶜ Aᶜ hB.isOpen_compl hA.isOpen_compl hcover
    ⟨x, mem_connectedComponentIn (hAF hx), fun hh => disjoint_left.mp hAB hx hh⟩
    ⟨y, hy, hyA⟩
  exact (hF ▸ hCF hz).elim hzA hzB

end Poincare4D.ActualMitosis
