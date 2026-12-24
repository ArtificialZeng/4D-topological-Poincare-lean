import Submission.P4D.Port436
import Submission.P4D.ModelComparisonTransport
import Submission.P4D.TargetDifferential

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual target homeomorphism transports the original strict relative
comparison, preserving the exact original source pair and complete homotopy. -/
noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory
namespace LashofChartHandleComparison
open LashofRelativeComparisonIsoTransport
variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {M Q Q' : Type u} [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace Q']
  [TopologicalSpace.MetrizableSpace M]
  [ChartedSpace E M] [ChartedSpace E Q] [ChartedSpace E Q']
  {X K : Set M}

theorem target_relative_comparison (e : Q ≃ₜ Q') (hXK : X ⊆ K)
    (comparison : StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Q) hXK)
      (LashofFormalGermSSet.restriction (E := E) (Q := Q) hXK)
      (LashofFormalGermSSet.differential (E := E) M Q K)
      (LashofFormalGermSSet.differential (E := E) M Q X)) :
    StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Q') hXK)
      (LashofFormalGermSSet.restriction (E := E) (Q := Q') hXK)
      (LashofFormalGermSSet.differential (E := E) M Q' K)
      (LashofFormalGermSSet.differential (E := E) M Q' X) := by
  exact transport _ _ _ _ _ _ _ _
    (LashofRegularTargetHomeomorph.targetIso e.symm K)
    (LashofRegularTargetHomeomorph.targetIso e.symm X)
    (LashofFormalTargetHomeomorph.targetIso (E := E) e.symm K)
    (LashofFormalTargetHomeomorph.targetIso (E := E) e.symm X)
    (LashofRegularTargetHomeomorph.restriction_targetIso e.symm hXK)
    (LashofFormalTargetHomeomorph.restriction_targetIso (E := E) e.symm hXK)
    (LashofFormalTargetHomeomorph.differential_square (E := E) e.symm K)
    (LashofFormalTargetHomeomorph.differential_square (E := E) e.symm X)
    comparison

#print axioms target_relative_comparison
end LashofChartHandleComparison
