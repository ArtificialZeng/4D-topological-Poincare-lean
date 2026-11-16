import SBA5R4CaseLocal
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R4
open ParentCollarLead SmoothStageLead

theorem parentCompatibilityTargetR4_of_local_and_cone
    (hLocal : BoundaryLocalCaseTargetR4) (hCone : BoundaryConeCaseTargetR4) :
    ParentCompatibilityTargetR4 :=
  parentCompatibilityTargetR4_of_boundary_cases hLocal (boundaryOutsideCaseTargetR4_of_cone hCone) hCone

theorem smoothStage_of_A2certified_of_local_and_cone
    (hA2 : pcollA2CertifiedTargetR2) (hLocal : BoundaryLocalCaseTargetR4)
    (hCone : BoundaryConeCaseTargetR4) : smoothStageTarget :=
  smoothStage_of_A2certified_of_common_cases hA2 hLocal (boundaryOutsideCaseTargetR4_of_cone hCone) hCone
end Poincare4D.SBA5.R4
