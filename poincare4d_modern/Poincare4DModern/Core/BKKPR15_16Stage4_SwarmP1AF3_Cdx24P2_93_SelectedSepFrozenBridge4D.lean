import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_92_SelectedExactSepClosure4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

/-- The actual selected exact separation eliminates the Sub2.4
witness slot directly into the unchanged Pillar A proposition. -/
theorem cdx24P2_hP1A_v3_of_sub25
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Trim_hP1A_v3_of_existential_sub24_and_sub25
    sub24Prot_exists_v5_and_extraBodyDisc
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hEx => hEx.toFull)
    cdx24P2_selected_stage1_and_exact_sep h25

/-- The V15 witness chain may choose its Case A geometry using the
full separated output of the selected Stage-1 construction. -/
theorem cdx24P2_hP1A_v3_of_v15_sub25
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hJoint : V0D04JointCaseAR2BV3AndChildB) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Trim_hP1A_v3_of_existential_sub24_and_v15_sub25
    sub24Prot_exists_v5_and_extraBodyDisc
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hEx => hEx.toFull)
    cdx24P2_selected_stage1_and_exact_sep hCaseA hJoint

#print axioms cdx24P2_hP1A_v3_of_sub25
#print axioms cdx24P2_hP1A_v3_of_v15_sub25
end Poincare4DModern.Core
