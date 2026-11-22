import R10FAmbientShrinkR42
import R10FDisjointMotionR42
import R10FThreeSpineNullity

/-! The geometric residue of relative engulfing. No smallness, motion or
closed target balls are part of the input. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3
open Thm51Rows34.R2 (BlockPin)
open ActualMitosis
open R41
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

structure ProtectedUpperCharts {Q : LevelTree} {G : GeometricTower Q 5}
    (P : PlacementThirteen G) where
  opens : Vertex P.tree 6 → Opens (Stage Q 5)
  chart : letI := G.smoothStage.charts
    ∀ v, E₄ ≃ₘ⟮𝓘(ℝ,E₄),𝓡∂ 4⟯ opens v
  upper : ∀ v, placedUpperSix P.into v ⊆ opens v
  avoids_protected : ∀ v, (opens v : Set (Stage Q 5)) ⊆
    (physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩)ᶜ
  disjoint : Pairwise (fun v w => Disjoint (opens v : Set (Stage Q 5)) (opens w))

def ProtectedUpperChartLeaf (P : PlacementFamilyLeaf) : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5) (pin : BlockPin G),
    Nonempty (ProtectedUpperCharts (placed P G pin))

theorem engulfed_of_protected_charts {Q : LevelTree} {G : GeometricTower Q 5}
    {P : PlacementThirteen G} (U : ProtectedUpperCharts P) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (Engulfed P ε) := by
  letI := G.smoothStage.charts
  have h v := shrink_chart_compact (U.opens v) (U.chart v)
    (isCompact_placedUpperSix P.into v) (U.upper v) hε
  choose A B hfix hball hsmall hcarries using h
  obtain ⟨move,hmove,houtside⟩ := disjoint_motions
    (fun v => (U.opens v : Set (Stage Q 5))) U.disjoint A hfix
  have hprotected (x : Stage Q 5) (hx :
      x ∈ physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩) :
      move x = x := by
    apply houtside
    rintro h
    obtain ⟨v,hv⟩ := mem_iUnion.mp h
    exact U.avoids_protected v hv hx
  refine ⟨{
    move := move.toHomeomorph
    smooth := move.contMDiff
    inverse_smooth := move.symm.contMDiff
    fixes_boundary := fun x hx => hprotected x (Or.inl hx)
    fixes_spines := fun j x hx => hprotected x (Or.inr
      (lowerSpine_monoR3 G.spines (show j.val ≤ (2 : ℕ) by omega) hx))
    ball := B
    disjoint_ball := fun v w hne => (U.disjoint hne).mono (hball v) (hball w)
    small_ball := hsmall
    carries_upper := ?_ }⟩
  intro v y
  rintro ⟨x,hx,rfl⟩
  change move x ∈ range (B v).chart
  rw [hmove v (U.upper v hx)]
  exact hcarries v ⟨x,hx,rfl⟩

theorem relativeEngulfing_of_protected_charts (P : PlacementFamilyLeaf)
    (U : ProtectedUpperChartLeaf P) : Nonempty (RelativeEngulfingLeaf P) :=
  ⟨fun Q G pin _ε hε => (engulfed_of_protected_charts (U Q G pin).some hε).some⟩

end Poincare4D.R10F.R42
