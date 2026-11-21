import R10FIntrinsicInteriorR43
import R10FPositiveExteriorR42

noncomputable section
set_option autoImplicit false
open Set Metric Topology TopologicalSpace Function
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3
open R41 R42

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem closedFourBall_open_part_avoids_boundary {Q : LevelTree} {m : ℕ}
    (G : SmoothStage Q m) {f : FourBall → Stage Q m} (hc : Continuous f)
    (hi : Injective f) {x : FourBall} (hx : ‖x.val‖ < 1) :
    f x ∉ physicalBoundary Q m := by
  letI := G.charts
  let U : Opens E₄ := ⟨ball 0 1,isOpen_ball⟩
  let i : U → FourBall := Set.inclusion ball_subset_closedBall
  have hci : Continuous i := continuous_subtype_val.subtype_mk _
  let u : U := ⟨x.val,mem_ball_zero_iff.mpr hx⟩
  have h : (𝓡∂ 4).IsInteriorPoint ((f ∘ i) u) :=
    interior_of_equal_dim_injection 𝓘(ℝ,E₄) (𝓡∂ 4) rfl (hc.comp hci)
      (hi.comp (inclusion_injective ball_subset_closedBall)) BoundarylessManifold.isInteriorPoint
  rw [← G.boundary_eq]
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint (f x)).mp h

def occurrenceInHost {Q : LevelTree}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (B : BallOccurrence P E Q)
    (x : FourBall) : Stage Q 5 :=
  B.into (((engulf P E B.localHost B.pin B.ε B.positive).ball B.vertex).chart x)

theorem occurrenceInHost_range {Q : LevelTree}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (B : BallOccurrence P E Q) :
    range (occurrenceInHost B) = B.ballImage := range_comp _ _

/-- For an arbitrary engulfing family only the spherical rims can make
extraneous boundary contact. Every interior point is automatically excluded. -/
theorem initialBallBoundary_iff_rim {Q : LevelTree}
    {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (I : IterationData P E Q hQ) :
    InitialBallBoundaryLeaf I ↔
      ∀ v (x : FourBall), ‖x.val‖ = 1 →
        occurrenceInHost (I.occurrence 0 v) x ∈ physicalBoundary Q 5 →
        occurrenceInHost (I.occurrence 0 v) x ∈ range (rootMark Q 5) := by
  constructor
  · intro h v x _ hx
    exact h v ⟨(occurrenceInHost_range _ ▸ mem_range_self x),hx⟩
  · intro h v y hy
    let B := I.occurrence 0 v
    obtain ⟨x,rfl⟩ := (occurrenceInHost_range B).symm ▸ hy.1
    have hx : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    rcases lt_or_eq_of_le hx with hl | he
    · let b := (engulf P E B.localHost B.pin B.ε B.positive).ball B.vertex
      exact (closedFourBall_open_part_avoids_boundary (sourceHost Q hQ).smoothStage
        (B.into.continuous.comp b.chart.continuous) (B.embedding.injective.comp b.embedding.injective)
        hl hy.2).elim
    · exact h v x he hy.2

end Poincare4D.R10F.R43
