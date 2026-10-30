import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! DS206 frozen literal threshold map. This is a map of the original complex
plane, not a supplied radial equivalence. The two-radius assembly is separate. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.RadialThreshold

def thresholdMap (c k : ℝ) (z : ℂ) : ℂ :=
  (k + (1-k)*c / max c ‖z‖) • z

/-- Exact original map, inverse, entire fixed disk, outer norm, zero and conjugation.
The homeomorphism is an OUTPUT, not a premise. -/
def radialThresholdTarget : Prop :=
  ∀ (c k : ℝ), 0<c → 0<k → ∃ H : ℂ ≃ₜ ℂ,
    (∀ z, H z=thresholdMap c k z) ∧
    (∀ z, H.symm z=thresholdMap c (1/k) z) ∧
    (∀ z, ‖z‖≤c → H z=z) ∧
    (∀ z, c≤‖z‖ → ‖H z‖=c+k*(‖z‖-c)) ∧
    H 0=0 ∧
    (∀ z, H (star z)=star (H z))

#check @radialThresholdTarget
#print axioms radialThresholdTarget
end Poincare4D.RadialThreshold
