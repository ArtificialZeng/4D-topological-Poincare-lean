import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fin.VecNotation

noncomputable section
set_option autoImplicit false
open Set Function
universe u
namespace Poincare4D.ActualCleanBoundaryThreeColumns

/-- Injective two-planes sharing their first column and meeting only along
that column have three genuinely linearly independent boundary columns. -/
def cleanBoundaryThreeColumnsTarget : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : ℂ →L[ℝ] E),
    Injective A → Injective B → A 1 = B 1 →
    A.range ⊓ B.range = Submodule.span ℝ ({A 1} : Set E) →
    LinearIndependent ℝ (![A 1, A Complex.I, B Complex.I] : Fin 3 → E)

end Poincare4D.ActualCleanBoundaryThreeColumns
