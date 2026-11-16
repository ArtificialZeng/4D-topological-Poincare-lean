import PCA2Certified
import PCA2ReadoutInj
import PCA2EmbWindow

/-! Composite for the off-tubes reduction's owner. Injection/embedding are still explicit inputs. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
open PCA2

/-- The off-tubes reduction can be substituted by its owner without restating or changing it. -/
theorem pcollA2TargetR2_of_inj_emb_smooth_and_offTubesReduction
    (hJ : junctionSmallTarget)
    (hTI : FundamentalInjectivityProduced hJ → OffTubesAnnulusProduced hJ)
    (hI : FundamentalInjectivityProduced hJ)
    (hE : EmbProduced hJ) (hS : SmoothNegProduced hJ) : pcollA2TargetR2 :=
  pcollA2TargetR2_of_junctionSmall hJ (hTI hI) hI hE hS

/-- Certified version of the same composite, retaining exactly the unresolved inputs displayed. -/
theorem pcollA2CertifiedTargetR2_of_inj_emb_smooth_and_offTubesReduction
    (hJ : junctionSmallTarget)
    (hTI : FundamentalInjectivityProduced hJ → OffTubesAnnulusProduced hJ)
    (hI : FundamentalInjectivityProduced hJ)
    (hE : EmbProduced hJ) (hS : SmoothNegProduced hJ) : pcollA2CertifiedTargetR2 :=
  pcollA2CertifiedTargetR2_of_junctionSmall hJ (hTI hI) hI hE hS

end Poincare4D.ParentCollarLead
