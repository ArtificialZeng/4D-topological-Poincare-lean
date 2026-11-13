import SBA5Gap
import SmoothStageReduction
import SSRimRounding
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
namespace Poincare4D.SBA5
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open SmoothStageLead ParentCollarLead

/-- Literal record assembly. Every remaining field comes from the named
residual record; no unresolved geometry is hidden in this theorem. -/
def assembleCollar {T : LevelTree} {m : ℕ} (B : StageBase T m) (s : SeamIndex T m)
    (P : Parent s) (C : Child s) (R : CollarRemainder B s P C) : SeamCollar B s where
  ε := width s P C
  ε_pos := width_pos s P C
  ε_lt := width_lt s P C
  Γ := glued s P C
  periodic := fun _ hq => glued_periodic s P C hq
  inj := fun _ hq _ hq' he => glued_inj s P C hq hq' he
  emb := R.emb
  seam := fun _ hq hi hz => glued_seam s P C hq hi hz
  off_seams := R.off_seams
  off_others := R.off_others
  child := fun _ hq hi => glued_child s P C hq hi
  child_interior := fun _ hq hi hz => glued_child_interior s P C hq hi hz
  parent := fun _ _ hi => glued_parent s P C hi
  boundary := R.boundary
  parentChart := R.parentChart
  parentChart_source := R.parentChart_source
  parentChart_apply := R.parentChart_apply
  parentChart_base := R.parentChart_base
  childChart := R.childChart
  childChart_source := R.childChart_source
  childChart_apply := R.childChart_apply
  childChart_base := R.childChart_base

/-- CONDITIONAL: the seven frozen leaf Props PLUS AssemblyResidualTarget.
This is not a leaf-only proof of A5. The extra Prop remains open. -/
theorem stageBase_of_leaves
    (hA1 : SBase.A1) (hA4 : SBase.A4)
    (hA2 : pcollA2Target) (hLocal : pcollCornerSmoothTarget)
    (hOutside : pcollA3OutsideTarget) (hJunction : pcollA3JunctionTarget)
    (hPlug : pcollParentHalfTarget) (hGap : AssemblyResidualTarget) : stageBaseTarget := by
  intro T m
  let A : ∀ d (v : Vertex T d), RawAtlas (T.sign d v) := fun d v =>
    Classical.choice (rawAtlas_of_A1 hA1 (T.sign d v))
  let P : ∀ s : SeamIndex T m, Parent s := fun s =>
    Classical.choice (hA2 _ (T.sign s.d s.parent) s.port s.count)
  let C : ∀ s : SeamIndex T m, Child s := fun s =>
    Classical.choice (childHalf_of_A4 hA4 (T.sign (s.d+1) s.w)
      (ExplicitFiniteGeneratorTubes.radius_pos _ _))
  obtain ⟨B,hB⟩ := hGap hLocal hOutside hJunction hPlug T m A P C
  refine ⟨B,fun s => ?_⟩
  obtain ⟨R⟩ := hB s
  exact ⟨assembleCollar B s (P s) (C s) R⟩

/-- The existing rounding/reduction consumes the SAME conditional base result. -/
theorem smoothStage_of_leaves
    (hA1 : SBase.A1) (hA4 : SBase.A4)
    (hA2 : pcollA2Target) (hLocal : pcollCornerSmoothTarget)
    (hOutside : pcollA3OutsideTarget) (hJunction : pcollA3JunctionTarget)
    (hPlug : pcollParentHalfTarget) (hGap : AssemblyResidualTarget) : smoothStageTarget :=
  smoothStage_of_targets (stageBase_of_leaves hA1 hA4 hA2 hLocal hOutside hJunction hPlug hGap)
    SSRimRounding.singleSeamRoundingTarget_holds
end Poincare4D.SBA5
