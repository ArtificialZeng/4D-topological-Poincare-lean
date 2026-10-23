import CleanBoundaryThreeColumnsCore
import MovingBoundaryChart
import Mathlib.LinearAlgebra.LinearIndependent.Basic

noncomputable section
set_option autoImplicit false
open Set Function
universe u v
namespace Poincare4D.ActualCleanBoundaryThreeColumns
open WhitneyBoundaryRealization CleanArcRealization

/-- The actual existing boundaryColumns definition, with no change of columns.
The original geometric consumer must still supply the stated rank/intersection
and shared-axis derivative equality. -/
theorem boundaryColumns_linearIndependent
    (δ χ : Plane → FourSpace) (t : ℝ)
    (hδ : Injective (fderiv ℝ δ (t : Plane)))
    (hχ : Injective (fderiv ℝ χ (t : Plane)))
    (hshared : fderiv ℝ δ (t : Plane) 1 = fderiv ℝ χ (t : Plane) 1)
    (hinter : (fderiv ℝ δ (t : Plane)).range ⊓ (fderiv ℝ χ (t : Plane)).range =
      Submodule.span ℝ ({fderiv ℝ δ (t : Plane) 1} : Set FourSpace)) :
    LinearIndependent ℝ (boundaryColumns δ χ t) := by
  exact cleanBoundaryThreeColumnsTarget_holds FourSpace
    (fderiv ℝ δ (t : Plane)) (fderiv ℝ χ (t : Plane)) hδ hχ hshared hinter

/-- Reuse native injective linear-coordinate transport; no surjectivity or
choice of a favorable frame is needed. -/
theorem threeColumns_injective_coordinate_transport
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : ℂ →L[ℝ] E) (T : E →L[ℝ] F)
    (hA : Injective A) (hB : Injective B) (hT : Injective T)
    (hshared : A 1 = B 1)
    (hinter : A.range ⊓ B.range = Submodule.span ℝ ({A 1} : Set E)) :
    LinearIndependent ℝ (![T (A 1), T (A Complex.I), T (B Complex.I)] : Fin 3 → F) := by
  have hh := (cleanBoundaryThreeColumnsTarget_holds E A B hA hB hshared hinter).map'
    T.toLinearMap (LinearMap.ker_eq_bot.mpr hT)
  convert hh using 1
  ext i
  fin_cases i <;> rfl

end Poincare4D.ActualCleanBoundaryThreeColumns
