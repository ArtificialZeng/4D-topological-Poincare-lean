import Submission.P4D.Port436
import Submission.P4D.SourceChartRelativeComparison
import Submission.P4D.ModelDifferential

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Model independence transports the actual strict comparison. Every model
transport map is the proven map on the original physical microbundle germs. -/
noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory
namespace LashofChartHandleComparison
open LashofRelativeComparisonIsoTransport
variable {E E' : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [TopologicalSpace E'] [AddCommGroup E'] [IsTopologicalAddGroup E']
  {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
  [TopologicalSpace.MetrizableSpace M]
  [ChartedSpace E M] [ChartedSpace E Q] [ChartedSpace E' M] [ChartedSpace E' Q]
  {X K : Set M}

theorem model_relative_comparison (hXK : X ⊆ K)
    (comparison : StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Q) hXK)
      (LashofFormalGermSSet.restriction (E := E) (Q := Q) hXK)
      (LashofFormalGermSSet.differential (E := E) M Q K)
      (LashofFormalGermSSet.differential (E := E) M Q X)) :
    StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Q) hXK)
      (LashofFormalGermSSet.restriction (E := E') (Q := Q) hXK)
      (LashofFormalGermSSet.differential (E := E') M Q K)
      (LashofFormalGermSSet.differential (E := E') M Q X) := by
  exact transport _ _ _ _ _ _ _ _ (Iso.refl _) (Iso.refl _)
    (LashofFormalModelIndependence.modelIso (E := E') (E' := E) K)
    (LashofFormalModelIndependence.modelIso (E := E') (E' := E) X)
    (by simp)
    (LashofFormalModelIndependence.restriction_square (E := E') (E' := E) hXK)
    (by simpa using (LashofFormalModelIndependence.differential_square
      (E := E') (E' := E) (M := M) (Q := Q) K))
    (by simpa using (LashofFormalModelIndependence.differential_square
      (E := E') (E' := E) (M := M) (Q := Q) X))
    comparison

#print axioms model_relative_comparison
end LashofChartHandleComparison
