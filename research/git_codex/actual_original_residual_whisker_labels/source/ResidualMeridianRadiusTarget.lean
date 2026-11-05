import ResidualMeridianLatitude

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualWhiskerLabels
open ActualRoundedCompressionProfiles (radialProfile)
open ActualTwoCapCompressionSphere (fixedProfileFacts)

/-- The actual scalar radius on the same latitude, including its two cut endpoints. -/
def residualMeridianRadiusTarget : Prop :=
∀ κ δ a b : ℝ, 0 < κ → κ < 1/4 → fixedProfileFacts κ δ a b →
    let r := 1-κ/2
    let hstar := Real.sqrt (1-((Real.sqrt 3/2)*r)^2)
    let rho := fun h : ℝ => radialProfile a b h * Real.sqrt (1-h^2)
    1/2 < hstar ∧ hstar < 1 ∧ Continuous rho ∧
    (∀ h : ℝ, |h|≤hstar → 0 < rho h ∧ |rho h-1|<κ) ∧
    rho (-hstar)=r ∧ rho hstar=r ∧
    (∀ h : ℝ, |h|≤b → |rho h-1|<κ/4) ∧
    ∀ h : ℝ, |h|≤a → rho h=1

#print axioms residualMeridianRadiusTarget
end Poincare4D.ActualOriginalResidualWhiskerLabels
