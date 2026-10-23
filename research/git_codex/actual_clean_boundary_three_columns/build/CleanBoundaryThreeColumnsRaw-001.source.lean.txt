import CleanBoundaryThreeColumnsConsumer

noncomputable section
set_option autoImplicit false
open Set Function
universe u
namespace Poincare4D.ActualCleanBoundaryThreeColumns

/-- Exact frozen generic telescope. -/
theorem actual_clean_boundary_three_columns :
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : ℂ →L[ℝ] E),
    Injective A → Injective B → A 1 = B 1 →
    A.range ⊓ B.range = Submodule.span ℝ ({A 1} : Set E) →
    LinearIndependent ℝ (![A 1, A Complex.I, B Complex.I] : Fin 3 → E) :=
  cleanBoundaryThreeColumnsTarget_holds

#print axioms actual_clean_boundary_three_columns
#print axioms boundaryColumns_linearIndependent
#print axioms threeColumns_injective_coordinate_transport
end Poincare4D.ActualCleanBoundaryThreeColumns
