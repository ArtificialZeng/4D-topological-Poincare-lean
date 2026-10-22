import WholeBoundaryIndexFinal
import WholeCollarTarget
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualOriginalBoundaryRatioExcision
open ActualIntegerFramingObstruction RectangleRadialExcision RectangleExcisionTakeover
open ActualTwistWholeBoundaryIndex ActualWhitneyCircle

def oneP : Punctured := ⟨1, one_ne_zero⟩

/-- Exact original source parameter, with the entire opposite semicircle unchanged.
The rectangle homeomorphism is pinned to its genuine radial pointwise formula. -/
def bottomRatioExcisionTarget : Prop :=
  ∀ (τ ε : ℝ), 0 < τ → τ < 1 → 0 < ε →
  0 < 1/2 - ε*τ → 1/2 + ε*(1-τ) < 1 →
  ∀ (b : Circle ≃ₜ frontier rectangle),
    (∀ z, (b z).val = boundaryPoint τ z) →
  ∀ (ell : C(unitInterval,Punctured))
    (rho : C(frontier rectangle,Punctured)) (c : C(Circle,Punctured)),
    ell 0 = oneP → ell 1 = oneP →
    (∀ q : frontier rectangle, ∀ hq : q.val.re ∈ Set.Icc (0:ℝ) 1,
      q.val.im = 0 → rho q = ell ⟨q.val.re,hq⟩) →
    (∀ q : frontier rectangle,
      q.val.re = 0 ∨ q.val.re = 1 ∨ q.val.im = 2 → rho q = oneP) →
    (∀ z : Circle, 0 ≤ z.val.im →
      c z = ell (Set.projIcc 0 1 zero_le_one
        (((circleTime z : ℝ)-1/2)/ε+τ))) →
    (∀ z : Circle, z.val.im ≤ 0 → c z = oneP) →
    integerWinding c = -integerWinding (rho.comp ⟨b,b.continuous⟩)

#print axioms bottomRatioExcisionTarget
end Poincare4D.ActualOriginalBoundaryRatioExcision
