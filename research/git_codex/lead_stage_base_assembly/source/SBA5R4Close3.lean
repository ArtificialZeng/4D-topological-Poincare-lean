import SBA5R4Endpoint
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R4
open ParentCollarLead SmoothStageLead ThreeStageSmoothAtlas

theorem localEndpointTargetR4_holds : LocalEndpointTargetR4 := by
  intro n sign k N P hP τ e he q hq hz hphase hs ht
  rcases hphase with hl|hr
  · exact common_endpoint P τ false q hq hz (by simpa [jSide,jTau] using hl) e he
  · apply common_endpoint P τ true q hq hz _ e he
    simp [jSide,jTau,hr] <;> ring

theorem boundaryLocalCaseTargetR4_holds : BoundaryLocalCaseTargetR4 :=
  boundaryLocalCaseTargetR4_of_endpoints localEndpointTargetR4_holds

theorem parentCompatibilityTargetR4_holds : ParentCompatibilityTargetR4 :=
  parentCompatibilityTargetR4_of_local_and_cone boundaryLocalCaseTargetR4_holds boundaryConeCaseTargetR4_holds

theorem smoothStage_of_A2certified : pcollA2CertifiedTargetR2 → smoothStageTarget :=
  fun hA2 => smoothStage_of_A2certified_of_endpoints hA2 localEndpointTargetR4_holds
end Poincare4D.SBA5.R4
