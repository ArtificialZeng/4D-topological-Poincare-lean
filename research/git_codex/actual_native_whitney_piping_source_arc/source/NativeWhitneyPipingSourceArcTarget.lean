import WholeBoundaryTarget
import RegularPlanarArcs

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff

namespace Poincare4D.ActualNativeWhitneyPipingSourceArc
open WholeWhitneyCollar (upper)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualWholeWhitneyBoundarySection (complexLens)

/-- Signed height in the actual original chart, positive on the outside of
the upper parabola. -/
def pipingUpperHeight (z : ℂ) : ℝ :=
  (planeCoordinates z).2 - (planeCoordinates z).1 * (1 - (planeCoordinates z).1)

/-- An actual arc of the original lens ends transversely at the specified
upper-edge parameter, retaining all finite source exclusions. -/
def nativeWhitneyPipingSourceArcTarget : Prop :=
  ∀ (p : ℂ) (t₀ : ℝ), p ∈ interior complexLens → t₀ ∈ Ioo (0 : ℝ) 1 →
    let q := planeCoordinates.symm (upper t₀)
    ∀ B : Set ℂ, B.Finite → p ∉ B → q ∉ B →
    ∃ γ : ℝ → ℂ,
      γ 0 = p ∧ γ 1 = q ∧ Injective γ ∧ ContDiff ℝ ∞ γ ∧
      (∀ t : ℝ, deriv γ t ≠ 0) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ interior complexLens) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ B) ∧
      deriv (pipingUpperHeight ∘ γ) 1 =
        (planeCoordinates (deriv γ 1)).2 - (1 - 2 * t₀) * (planeCoordinates (deriv γ 1)).1 ∧
      0 < deriv (pipingUpperHeight ∘ γ) 1

end Poincare4D.ActualNativeWhitneyPipingSourceArc
#print axioms Poincare4D.ActualNativeWhitneyPipingSourceArc.nativeWhitneyPipingSourceArcTarget
