import R10FRelativeEngulfingR42
import FiniteCompactSeparation

/-! Ordinary open protected neighborhoods are already consequences of the
placed finite geometry. The unresolved requirement is their smooth ball shape. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 ActualMitosis
open R41

theorem physicalBoundary_closed {Q : LevelTree} {m : ℕ} (G : SmoothStage Q m) :
    IsClosed (physicalBoundary Q m) := by
  letI := G.charts
  letI := G.manifold
  rw [← G.boundary_eq]
  exact (𝓡∂ 4).isClosed_boundary (M := Stage Q m) (n := ∞) (by simp)

theorem lowerSpine_closed {Q : LevelTree} {m : ℕ} (G : Spines Q m) (j : Fin (m+1)) :
    IsClosed (lowerSpine G j) := by
  apply IsCompact.isClosed
  unfold lowerSpine
  apply IsCompact.union <;> apply isCompact_iUnion <;> intro d <;>
    apply isCompact_iUnion <;> intro a <;> exact isCompact_range (ContinuousMap.continuous _)

theorem placed_upper_avoids_protected {Q : LevelTree} {G : GeometricTower Q 5}
    (P : PlacementThirteen G) (v : Vertex P.tree 6) :
    placedUpperSix P.into v ⊆
      (physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩)ᶜ := by
  intro x hx hp
  let y := R41.upperInProtectedThree P v ⟨x,hx⟩
  have he : y.val = x := R41.upperInProtectedThree_val P v ⟨x,hx⟩
  have hy : y.val ∉ physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩ := y.property
  exact hy (he.symm ▸ hp)

/-- The simultaneous neighborhoods are protected independently of any
engulfing, shrinking or compatibility of the placement family. -/
theorem exists_protected_upper_neighborhoods {Q : LevelTree} {G : GeometricTower Q 5}
    (P : PlacementThirteen G) :
    ∃ U : Vertex P.tree 6 → Opens (Stage Q 5),
      (∀ v, placedUpperSix P.into v ⊆ U v) ∧
      (∀ v, (U v : Set (Stage Q 5)) ⊆
        (physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩)ᶜ) ∧
      Pairwise (fun v w => Disjoint (U v : Set (Stage Q 5)) (U w)) := by
  obtain ⟨O,hO,hd⟩ := FiniteNormalTubeSeparation.exists_pairwise_disjoint_open_neighborhoods
    (placedUpperSix P.into) (isCompact_placedUpperSix P.into) (pairwise_disjoint_placedUpperSix P.into)
  have hW := ((physicalBoundary_closed G.smoothStage).union
    (lowerSpine_closed G.spines ⟨2,by decide⟩)).isOpen_compl
  exact ⟨fun v => ⟨O v ∩ _,(hO v).1.inter hW⟩,
    fun v x hx => ⟨(hO v).2 hx,placed_upper_avoids_protected P v hx⟩,
    fun _ => inter_subset_right,
    fun v w hne => (hd hne).mono inter_subset_left inter_subset_left⟩

end Poincare4D.R10F.R42
