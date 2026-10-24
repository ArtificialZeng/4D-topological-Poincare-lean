import NegativeBlowupCore
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace Poincare4D.ActualNegativeCornerBlowup
theorem negativeBlowupTarget_holds : negativeBlowupTarget :=
  ⟨blowup_inverse,blowup_smooth,blowup_forward,blowup_zero⟩
theorem negativeBlowup_raw :
    (∀ (i r : Bool) (R A : ℝ), 0≤R →
      ThreeStageSmoothAtlas.collarBaseInv true (R*Real.sin A) (phaseSigma i r R A)=blowupBase i r (R,A)) ∧
    (∀ (i r : Bool) (x : ℝ×ℝ), |x.1|<Real.pi/2 → ContDiffAt ℝ ∞ (blowupBase i r) x) ∧
    (∀ (i r : Bool) (R A : ℝ), 0≤R →
      ThreeStageSmoothAtlas.collarBase true (R*Real.sin A) (blowupBase i r (R,A))=phaseSigma i r R A) ∧
    (∀ i r A, blowupBase i r (0,A)=(if r then 3*Real.pi/2 else Real.pi/2,0)) :=
  negativeBlowupTarget_holds
end Poincare4D.ActualNegativeCornerBlowup
#print axioms Poincare4D.ActualNegativeCornerBlowup.negativeBlowupTarget_holds
