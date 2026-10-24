import StageAnnularClearingCore
import StageBlockIsotopyTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualStageAnnularClearing

/-- Exact consumption of Claude's frozen ORIGINAL Stage extension interface.
This remains conditional until Main supplies the actual proof of that interface. -/
theorem stageAnnularClearing_of_blockIsotopy
    (h : ActualStageBlockIsotopyNext.stageBlockIsotopyTarget) :
    stageAnnularClearingTarget := by
  apply stageAnnularClearing_of_original_extension
  intro T N v G K hc hi hz ht hb hK hf
  obtain ⟨H,hHc,hHi,hHz,hHt,hmark,hother,_hHK,hHfix,hclosure,_hinvclosure,hboundary⟩ :=
    h T N N le_rfl v G K hc hi hz ht hb hK hf
  exact ⟨H,hHc,hHi,hHz,hHt,(fun t p => (hmark t p).1),hother,
    hHfix,hclosure,hboundary⟩

end Poincare4D.ActualStageAnnularClearing
