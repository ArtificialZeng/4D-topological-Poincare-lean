import SBA5R3ParentReduction
import SBA5AssemblyR2
import PCSSmooth
import PCSOutside
import PCSPlug
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.SBA5
open FiniteBranchingPlumbingTower (LevelTree)
open SmoothStageLead ParentCollarLead

theorem stageBase_of_leavesR3_of_residual
    (hA1 : SBase.A1) (hA4 : SBase.A4)
    (hA2 : pcollA2TargetR2) (hLocal : pcollCornerSmoothTarget)
    (hOutside : pcollA3OutsideTarget) (hJunction : pcollA3JunctionTargetR2)
    (hPlug : pcollParentHalfTargetR2) (hGap : R3.CollarResidualTargetR3) : stageBaseTarget := by
  intro T m
  let B := baseOfA1Certified T m hA1
  refine ⟨B,fun s => ?_⟩
  obtain ⟨H,Q,O,hp,hc⟩ := hGap hLocal hOutside hJunction hA1 T m s
    (R2.halves_of_leaves s hA4 hA2) (fun H => R2.parentCharts_of_plug s H hPlug)
  exact ⟨assembleCollarR2 B s H Q O hp hc⟩

theorem smoothStage_of_leavesR3_of_residual
    (hA1 : SBase.A1) (hA4 : SBase.A4)
    (hA2 : pcollA2TargetR2) (hLocal : pcollCornerSmoothTarget)
    (hOutside : pcollA3OutsideTarget) (hJunction : pcollA3JunctionTargetR2)
    (hPlug : pcollParentHalfTargetR2) (hGap : R3.CollarResidualTargetR3) : smoothStageTarget :=
  smoothStage_of_targets (stageBase_of_leavesR3_of_residual hA1 hA4 hA2 hLocal hOutside hJunction hPlug hGap)
    SSRimRounding.singleSeamRoundingTarget_holds

theorem smoothStage_of_A2_junction_and_parent
    (hA2 : pcollA2TargetR2) (hJunction : pcollA3JunctionTargetR2)
    (hParent : R3.ParentCompatibilityTargetR3) : smoothStageTarget :=
  smoothStage_of_leavesR3_of_residual SBase.a1_holds SBase.a4_holds hA2
    pcollCornerSmoothTarget_holds pcollA3OutsideTarget_holds hJunction pcollParentHalfTargetR2_holds
    (R3.collarResidualTargetR3_iff_parent.mpr hParent)
end Poincare4D.SBA5
