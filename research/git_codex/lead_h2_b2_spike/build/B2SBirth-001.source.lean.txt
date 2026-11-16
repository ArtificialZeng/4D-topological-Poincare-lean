import B2SBirthNoCrit
import B2SBirthChart
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace Poincare4D.B2S

/-- Product-cutoff birth with explicit parameters, actual critical locus, smooth
height and compact support relative to the positive regular baseline.
This is NOT the accepted LocalBirth producer: normalized chart transport is open. -/
theorem product_birth_exists {a R c : ℝ} (C : ProductCutoffs a R c)
    (ha : 0 < a) (hR : 0 < R) (hc : 0 < c) :
    ∃ s r : ℝ, 0 < s ∧ 0 < r ∧ r < a ∧ s = 3*r^2 ∧
      (∀ p : BirthSpace, fderiv ℝ (productBirth C s s) p = 0 ↔ p = (r,0) ∨ p = (-r,0)) ∧
      ContDiff ℝ ∞ (productBirth C s s) ∧
      IsCompact (productSupport a R) ∧
      EqOn (productBirth C s s) (positiveBaseline s) (productSupport a R)ᶜ := by
  let s := smallBirthParameter a R c
  have hs : 0 < s := smallBirthParameter_pos ha hR hc
  have hX : (1+2*c)*(s+s) ≤ a^2 := smallBirthParameter_axial ha hR hc
  have hT : (s+s)*a*c < R^2 := smallBirthParameter_transverse ha hR hc
  let r := Real.sqrt (s/3)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have he : s = 3*r^2 := by
    dsimp [r]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hsum : s+s ≤ a^2 := by
    have hp : 0 ≤ 2*c*(s+s) := by positivity
    nlinarith
  have hra : r < a := by nlinarith
  refine ⟨s,r,hs,hr,hra,he,?_,productBirth_smooth C s s,
    productSupport_compact a R,productBirth_outside C s s⟩
  intro p
  exact product_birth_critical_exact C ha hR hc.le hs hr hra.le he hX hT p
end Poincare4D.B2S
