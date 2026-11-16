import SBA5R4EndpointGap
import SBA5R4EndpointFlat
import SBA5R4EndpointWeight
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R4
open ParentCollarLead SmoothStageLead

theorem boundaryLocalCaseTargetR4_of_endpoints (hEdge : LocalEndpointTargetR4) : BoundaryLocalCaseTargetR4 := by
  intro n sign k N P hP τ e he q hq hz hl hu hs ht
  by_cases hleft : q.1.re = P.η₀
  · exact hEdge n sign k N P hP τ e he q hq hz (Or.inl hleft) hs ht
  by_cases hright : q.1.re = 1/2-P.η₀
  · exact hEdge n sign k N P hP τ e he q hq hz (Or.inr hright) hs ht
  exact common_strict_local P τ q hq hz (lt_of_le_of_ne hl (Ne.symm hleft)) (lt_of_le_of_ne hu hright) e he

theorem localEndpointTargetR4_of_boundaryLocalCase (h : BoundaryLocalCaseTargetR4) : LocalEndpointTargetR4 := by
  intro n sign k N P hP τ e he q hq hz hphase hs ht
  have hsep : P.η₀ ≤ 1/2-P.η₀ := by linarith [P.η₀_small]
  rcases hphase with hleft|hright
  · exact h n sign k N P hP τ e he q hq hz (by rw [hleft]) (by rw [hleft]; exact hsep) hs ht
  · exact h n sign k N P hP τ e he q hq hz (by rw [hright]; exact hsep) (by rw [hright]) hs ht

theorem boundaryLocalCaseTargetR4_iff_endpoints : BoundaryLocalCaseTargetR4 ↔ LocalEndpointTargetR4 :=
  ⟨localEndpointTargetR4_of_boundaryLocalCase,boundaryLocalCaseTargetR4_of_endpoints⟩

theorem smoothStage_of_A2certified_of_endpoints
    (hA2 : pcollA2CertifiedTargetR2) (hEdge : LocalEndpointTargetR4) : smoothStageTarget :=
  smoothStage_of_A2certified_of_local_and_cone hA2 (boundaryLocalCaseTargetR4_of_endpoints hEdge)
    boundaryConeCaseTargetR4_holds
end Poincare4D.SBA5.R4
