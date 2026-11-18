import B7ACanonicalRange
import Nov18SmoothStageClosed
import SBA5R4Assembly
import SmoothStageSanity

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContinuousMap
namespace Poincare4D.B7A

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage SmoothStage SmoothEmbedding4)
open SmoothStageLead

private theorem unaryStageBaseWithCollars :
    ∃ B : StageBase unaryTree 1, ∀ s : SeamIndex unaryTree 1, Nonempty (SeamCollar B s) :=
  SBA5.R4.stageBase_of_A2certified_and_parentR4
    ParentCollarLead.pcollA2CertifiedTargetR2_holds_nov18
    SBA5.R4.parentCompatibilityTargetR4_holds unaryTree 1

/-- The rounded stage-one atlas of the unary tree supplied by the verified A2 and R4 constructions. -/
def unaryCanonicalStage : SmoothStage unaryTree 1 :=
  smoothStageOf unaryStageBaseWithCollars.choose fun s =>
    SSRimRounding.roundedSeam (unaryStageBaseWithCollars.choose_spec s).some

/-- In the supplied unary host, any exact parametrization of its closed branch
fails the original smooth-embedding condition. -/
theorem unary_not_smoothEmbedding4_of_exact_branch_range {U : LevelTree}
    (S : SmoothStage U 0) (f : C(Stage U 0, Stage unaryTree 1))
    (hRange : range f = Row4Design.branchSet unaryTree 0 (seamRootPort unarySeam)) :
    letI := S.charts
    letI := unaryCanonicalStage.charts
    ¬ SmoothEmbedding4 f := by
  let B := unaryStageBaseWithCollars.choose
  let C : ∀ s : SeamIndex unaryTree 1, SeamCollar B s :=
    fun s => (unaryStageBaseWithCollars.choose_spec s).some
  exact not_smoothEmbedding4_of_exact_branch_range (C unarySeam) S unaryCanonicalStage
    (rimChart_mem_canonical_stage_atlas C unarySeam) f hRange

/-- The already constructed unary subtower inclusion realizes the fixed branch image. -/
theorem unary_into_not_smoothEmbedding4 :
    let S := (ParentCollarLead.smoothStageTarget_holds_nov18
      (tree unaryTree (seamRootPort unarySeam)) 0).some
    letI := S.charts
    letI := unaryCanonicalStage.charts
    ¬ SmoothEmbedding4 (into unaryTree (seamRootPort unarySeam) 0) :=
  unary_not_smoothEmbedding4_of_exact_branch_range
    (ParentCollarLead.smoothStageTarget_holds_nov18 (tree unaryTree (seamRootPort unarySeam)) 0).some
    _ (into_range unaryTree (seamRootPort unarySeam) 0)

end Poincare4D.B7A
