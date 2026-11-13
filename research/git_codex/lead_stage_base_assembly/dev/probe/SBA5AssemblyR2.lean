import SBA5GapR2
import SBA5BoundaryR2
import SmoothStageReduction
import SSRimRounding
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.SBA5
open FiniteBranchingPlumbingTower (LevelTree)
open SmoothStageLead ParentCollarLead

/-- The actual off-seam StageBase, with A1 as its sole mathematical input. -/
theorem stageBaseData_of_A1R2 (hA1 : SBase.A1) (T : LevelTree) (m : ℕ) :
    Nonempty (StageBase T m) := ⟨BaseR2.baseOfA1 T m hA1⟩

def assembleCollarR2 {T : LevelTree} {m : ℕ} (B : StageBase T m) (s : SeamIndex T m)
    (H : R2.Halves s) (Q : R2.ParentCharts s H) (O : R2.CollarOpenness s H)
    (hp : ∀ τ j, Compat (Q.chart τ) (B.chart j))
    (hc : ∀ τ θ j, Compat (R2.childChart s H (R2.collarEmbedding_of_open s H O) τ θ) (B.chart j)) :
    SeamCollar B s where
  ε := H.P.ε
  ε_pos := H.P.ε_pos
  ε_lt := H.P.ε_lt
  Γ := R2.glued s H
  periodic := fun _ hq => R2.glued_periodic s H hq
  inj := fun _ hq _ hq' he => R2.glued_inj s H hq hq' he
  emb := R2.collarEmbedding_of_open s H O
  seam := fun _ hq hi hz => R2.glued_seam s H hq hi hz
  off_seams := fun _ hq hs => R2.glued_off_seams s H hq hs
  off_others := fun _ hq t ht => R2.glued_off_others s H hq t ht
  child := fun _ hq hi => R2.glued_child s H hq hi
  child_interior := fun _ hq hi hz => R2.glued_child_interior s H hq hi hz
  parent := fun _ _ hi => R2.glued_parent s H hi
  boundary := fun _ hq => R2.glued_boundary s H hq
  parentChart := Q.chart
  parentChart_source := Q.source
  parentChart_apply := Q.apply
  parentChart_base := hp
  childChart := R2.childChart s H (R2.collarEmbedding_of_open s H O)
  childChart_source := R2.childChart_source s H (R2.collarEmbedding_of_open s H O)
  childChart_apply := R2.childChart_apply s H (R2.collarEmbedding_of_open s H O)
  childChart_base := hc

/-- R2 only: seven frozen leaf Props and the smaller named residual.
No base-existence, boundary, avoidance or piece-chart data are assumed. -/
theorem stageBase_of_leavesR2
    (hA1 : SBase.A1) (hA4 : SBase.A4)
    (hA2 : pcollA2TargetR2) (hLocal : pcollCornerSmoothTarget)
    (hOutside : pcollA3OutsideTarget) (hJunction : pcollA3JunctionTargetR2)
    (hPlug : pcollParentHalfTargetR2) (hGap : R2.CollarResidualTargetR2) : stageBaseTarget := by
  intro T m
  let B := BaseR2.baseOfA1 T m hA1
  refine ⟨B,fun s => ?_⟩
  obtain ⟨H,Q,O,hp,hc⟩ := hGap hLocal hOutside hJunction hA1 T m s
    (R2.halves_of_leaves s hA4 hA2) (fun H => R2.parentCharts_of_plug s H hPlug)
  exact ⟨assembleCollarR2 B s H Q O hp hc⟩

theorem smoothStage_of_leavesR2
    (hA1 : SBase.A1) (hA4 : SBase.A4)
    (hA2 : pcollA2TargetR2) (hLocal : pcollCornerSmoothTarget)
    (hOutside : pcollA3OutsideTarget) (hJunction : pcollA3JunctionTargetR2)
    (hPlug : pcollParentHalfTargetR2) (hGap : R2.CollarResidualTargetR2) : smoothStageTarget :=
  smoothStage_of_targets (stageBase_of_leavesR2 hA1 hA4 hA2 hLocal hOutside hJunction hPlug hGap)
    SSRimRounding.singleSeamRoundingTarget_holds
end Poincare4D.SBA5
