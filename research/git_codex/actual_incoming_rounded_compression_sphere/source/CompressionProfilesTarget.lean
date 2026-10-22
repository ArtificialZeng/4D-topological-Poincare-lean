import RoundedCompressionTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRoundedCompressionProfiles
open Set Metric Filter Topology
open scoped ContDiff

/-- A real phase clock, constant on the caps and strictly increasing between. -/
def phaseClock (δ b h:ℝ) : ℝ :=
  δ+(2*Real.pi-2*δ)*Real.smoothTransition ((h+b)/(2*b))

/-- Adjustable true scalar plateau; a and b need not have a fixed ratio. -/
def middleCutoff (a b h:ℝ) : ℝ :=
  Real.smoothTransition ((h+b)/(b-a)) *
    (1-Real.smoothTransition ((h-a)/(b-a)))

def capScale : ℝ := 2/Real.sqrt 3

/-- Total explicit profile: local regularity at the square-root singularities
will follow from the REAL zero germ of the coefficient, not a formal product rule. -/
def radialProfile (a b h:ℝ) : ℝ :=
  (1-middleCutoff a b h)*capScale +
    middleCutoff a b h*(Real.sqrt (1-h^2))⁻¹

/-- Concrete profile producer for the frozen original sphere. All successful
profiles and margins are OUTPUTS. The explicit formulas are retained. -/
def compressionProfilesTarget : Prop :=
  ∀ (ε δ:ℝ),0<ε → ε<1/4 → 0<δ → δ<Real.pi →
    ∃ (a b:ℝ),0<a ∧ a<b ∧ b<1/2 ∧
      ContDiff ℝ ∞ (phaseClock δ b) ∧
      ContDiff ℝ ∞ (radialProfile a b) ∧
      (∀ h,0<radialProfile a b h) ∧
      (∀ h,h≤-b → phaseClock δ b h=δ) ∧
      (∀ h,b≤h → phaseClock δ b h=2*Real.pi-δ) ∧
      (∀ h,|h|<b → 0<deriv (phaseClock δ b) h) ∧
      phaseClock δ b (-a)<2*δ ∧ 2*Real.pi-2*δ<phaseClock δ b a ∧
      (∀ h,b≤|h| → radialProfile a b h=2/Real.sqrt 3) ∧
      (∀ h,|h|≤a → radialProfile a b h=(Real.sqrt (1-h^2))⁻¹) ∧
      (∀ h,|h|≤b →
        |radialProfile a b h*Real.sqrt (1-h^2)-1|<ε/4)
end Poincare4D.ActualRoundedCompressionProfiles
