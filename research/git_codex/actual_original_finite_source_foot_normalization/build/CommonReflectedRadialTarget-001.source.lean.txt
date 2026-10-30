import ActualFiniteSourceFootTarget
import TwoRadiusArithmetic
import RadialThreshold

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSourceFootNormalization
open Set Function Metric Topology

def commonReflectedRadialTarget : Prop :=
  ∀ (r a : ℝ), 0<r → r/2<a →
    ∃ χ : ℂ ≃ₜ ℂ,
      χ 0=0 ∧
      χ '' closedBall (0:ℂ) a=closedBall 0 GlobalSelfPlumbing.portRadius ∧
      χ '' closedBall (0:ℂ) (r/2)=closedBall 0 GlobalSelfPlumbing.normalRadius ∧
      (∀ z, χ (star z)=star (χ z)) ∧
      (∀ z, ‖z‖=a → χ z=(GlobalSelfPlumbing.portRadius/a) • star z) ∧
      (∀ z, ‖z‖≤r/2 → χ z=(GlobalSelfPlumbing.normalRadius/(r/2)) • star z)

end Poincare4D.ActualOriginalFiniteSourceFootNormalization
#print axioms Poincare4D.ActualOriginalFiniteSourceFootNormalization.commonReflectedRadialTarget
