import R10FProtectedCoversR43
import R10FIntrinsicInteriorR43
import R10FPositiveExteriorR42

noncomputable section
set_option autoImplicit false
open Set Metric Topology TopologicalSpace Function
open scoped ContDiff Manifold ContinuousMap

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 ActualMitosis
open R41 R42

def EngulfingBallsInInterior {P : PlacementFamilyLeaf} (E : RelativeEngulfingLeaf P) : Prop :=
  ∀ Q G pin ε hε v,
    range ((engulf P E (Q := Q) G pin ε hε).ball v).chart ⊆ (physicalBoundary Q 5)ᶜ

/-- The controlled shrink can choose the entire closed ball inside the
protected open chart, so its spherical boundary is kept off the host boundary. -/
theorem engulfed_with_interior_balls {Q : LevelTree} {G : GeometricTower Q 5}
    {P : PlacementThirteen G} (U : ProtectedUpperCharts P) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Engulfed P ε, ∀ v, range (H.ball v).chart ⊆ (physicalBoundary Q 5)ᶜ := by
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
    carries_upper := ?_ },fun v _ hy hb => U.avoids_protected v (hball v hy) (Or.inl hb)⟩
  intro v y
  rintro ⟨x,hx,rfl⟩
  change move x ∈ range (B v).chart
  rw [hmove v (U.upper v hx)]
  exact hcarries v ⟨x,hx,rfl⟩

theorem relativeEngulfing_with_interior_balls (P : PlacementFamilyLeaf)
    (U : ProtectedUpperChartLeaf P) :
    ∃ E : RelativeEngulfingLeaf P, EngulfingBallsInInterior E := by
  let h Q G pin ε hε := engulfed_with_interior_balls (U Q G pin).some (ε := ε) hε
  exact ⟨fun Q G pin ε hε => (h Q G pin ε hε).choose,
    fun Q G pin ε hε => (h Q G pin ε hε).choose_spec⟩

theorem occurrence_disjoint_boundary {Q : LevelTree} (hQ : CoreCassonTarget.NoTerminalVertices Q)
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (H : EngulfingBallsInInterior E)
    (B : BallOccurrence P E Q) : Disjoint B.ballImage (physicalBoundary Q 5) := by
  apply disjoint_left.mpr
  rintro y ⟨z,hz,rfl⟩
  exact placedStage_interior_maps_interior B.localHost.smoothStage
    (sourceHost Q hQ).smoothStage B.into B.embedding.injective
    (H B.localTree B.localHost B.pin B.ε B.positive B.vertex hz)

theorem initialBallBoundary_of_interior_balls {Q : LevelTree}
    {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (H : EngulfingBallsInInterior E)
    (I : IterationData P E Q hQ) : InitialBallBoundaryLeaf I := by
  intro v y hy
  exact ((disjoint_left.mp (occurrence_disjoint_boundary hQ H (I.occurrence 0 v))) hy.1 hy.2).elim

end Poincare4D.R10F.R43
