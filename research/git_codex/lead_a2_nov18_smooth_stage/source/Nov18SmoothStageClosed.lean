import PCA2CoreClose18
import CLRRemaining
import PCTSFinal
import SBA5R4Close3

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead

open SmoothStageLead

theorem coreConeInteriorProduced_holds_nov18 :
    PCA2.CoreConeInteriorProduced junctionSmallTarget_holds :=
  PCA2.coreConeInteriorProduced_of_noncore_suppliers junctionSmallTarget_holds
    PCA2.outsideGammaInjective_holds
    (fun _ sign k N ε₀ hε₀ =>
      coneLocalRemainingCase_holds junctionSmallTarget_holds sign k N ε₀ hε₀)

theorem fundamentalInjectivityProduced_holds_nov18 :
    PCA2.FundamentalInjectivityProduced junctionSmallTarget_holds :=
  PCA2.fundamentalInjectivityProduced_of_gamma_coneLocal_coreInterior junctionSmallTarget_holds
    PCA2.outsideGammaInjective_holds
    (fun _ sign k N ε₀ hε₀ =>
      coneLocalRemainingCase_holds junctionSmallTarget_holds sign k N ε₀ hε₀)
    coreConeInteriorProduced_holds_nov18

theorem pcollA2CertifiedTargetR2_holds_nov18 : pcollA2CertifiedTargetR2 :=
  pcollA2CertifiedTargetR2_of_injectivity fundamentalInjectivityProduced_holds_nov18

theorem smoothStageTarget_holds_nov18 : smoothStageTarget :=
  Poincare4D.SBA5.R4.smoothStage_of_A2certified pcollA2CertifiedTargetR2_holds_nov18

#print axioms coreConeInteriorProduced_holds_nov18
#print axioms fundamentalInjectivityProduced_holds_nov18
#print axioms pcollA2CertifiedTargetR2_holds_nov18
#print axioms smoothStageTarget_holds_nov18

end Poincare4D.ParentCollarLead
