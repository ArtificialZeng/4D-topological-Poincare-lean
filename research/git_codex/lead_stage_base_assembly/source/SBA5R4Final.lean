import SBA5R4CommonLocal
import SBA5R4CommonOutside
import SBA5R4CommonCone
import SBA5R4PhaseChartCompat
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R4
open ParentCollarLead SmoothStageLead

theorem smoothStage_of_A2certified_of_common_cases
    (hA2 : pcollA2CertifiedTargetR2) (hLocal : BoundaryLocalCaseTargetR4)
    (hOutside : BoundaryOutsideCaseTargetR4) (hCone : BoundaryConeCaseTargetR4) : smoothStageTarget :=
  smoothStage_of_A2certified_and_boundary_cases hA2 hLocal hOutside hCone
end Poincare4D.SBA5.R4
