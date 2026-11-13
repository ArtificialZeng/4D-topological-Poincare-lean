import SBA5R4ParentCompat2
import SBA5R4Assembly
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R4
open ParentCollarLead SmoothStageLead

theorem smoothStage_of_A2certified_and_boundary_cases
    (hA2 : pcollA2CertifiedTargetR2) (hLocal : BoundaryLocalCaseTargetR4)
    (hOutside : BoundaryOutsideCaseTargetR4) (hCone : BoundaryConeCaseTargetR4) : smoothStageTarget :=
  smoothStage_of_A2certified_and_parentR4 hA2
    (parentCompatibilityTargetR4_of_boundary_cases hLocal hOutside hCone)
end Poincare4D.SBA5.R4
