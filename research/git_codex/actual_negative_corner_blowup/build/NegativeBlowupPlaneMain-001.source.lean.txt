import NegativeBlowupPlaneCore
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace Poincare4D.ActualNegativeCornerBlowup
open ThreeStageSmoothAtlas BoundaryPeriodicLocal

theorem negativeBlowupPlaneTarget_holds : negativeBlowupPlaneTarget := by
  refine ⟨blowupPlane_smooth,?_,blowupPlane_zero,exists_quadrant_parameters⟩
  intro i r R A h0 h1
  exact ⟨blowupPlane_eq i r R A h0 h1,blowupPlane_realization i r R A h0 h1⟩

theorem negativeBlowupPlane_raw :
    (∀ i r, ContDiff ℝ ∞ (blowupPlane i r)) ∧
    (∀ (i r : Bool) (R A : ℝ), 0≤R → R≤Real.pi/8 →
      blowupPlane i r (⟨R,A⟩:ℂ)=rawBlowupPoint i r R A ∧
      crossParent true (blowupPlane i r (⟨R,A⟩:ℂ))=
        (collarRadius1 (R*Real.sin A) (phaseSigma i r R A).1 •
          (Circle.exp (phaseSigma i r R A).2:ℂ),
         collarRadius2 (R*Real.sin A) (phaseSigma i r R A).1 •
          (Circle.exp (phaseSigma i r R A).2:ℂ))) ∧
    (∀ i r A, blowupPlane i r (⟨0,A⟩:ℂ)=
      (⟨((if r then 3*Real.pi/2 else Real.pi/2)-leftParameter true)/
        (rightParameter true-leftParameter true)/2,0⟩,0)) ∧
    (∀ (k d : ℝ), 0≤k → 0≤d →
      ∃ R A:ℝ,0≤R ∧ A∈Set.Icc 0 (Real.pi/2) ∧ k=R*Real.cos A ∧ d=R*Real.sin A ∧
        R=Real.sqrt (k^2+d^2) ∧ R≤k+d) := negativeBlowupPlaneTarget_holds
end Poincare4D.ActualNegativeCornerBlowup
#print axioms Poincare4D.ActualNegativeCornerBlowup.negativeBlowupPlaneTarget_holds
