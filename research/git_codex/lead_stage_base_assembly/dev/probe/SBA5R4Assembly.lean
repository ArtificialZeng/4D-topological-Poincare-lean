import SBA5R4Statements
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R4
open FiniteBranchingPlumbingTower (LevelTree)
open SmoothStageLead ParentCollarLead

theorem stageBase_of_A2certified_and_parentR4
    (hA2 : pcollA2CertifiedTargetR2) (hParent : ParentCompatibilityTargetR4) : stageBaseTarget := by
  intro T m
  let B := baseOfA1Certified T m SBase.a1_holds
  refine ⟨B,fun s => ?_⟩
  obtain ⟨P,_,hP⟩ := hA2 _ (T.sign s.d s.parent) s.port s.count 1 zero_lt_one
  let H := R3.concreteHalves s P
  obtain ⟨Q,hQ⟩ := hParent SBase.a1_holds T m s P hP
  let O := R2.collarOpenness_holds s H
  exact ⟨assembleCollarR2 B s H Q O hQ
    (R3.child_compat_certified_base s P SBase.a1_holds (R2.collarEmbedding_of_open s H O))⟩

theorem smoothStage_of_A2certified_and_parentR4 :
    pcollA2CertifiedTargetR2 → ParentCompatibilityTargetR4 → smoothStageTarget := by
  intro hA2 hParent
  exact smoothStage_of_targets (stageBase_of_A2certified_and_parentR4 hA2 hParent)
    SSRimRounding.singleSeamRoundingTarget_holds
end Poincare4D.SBA5.R4
