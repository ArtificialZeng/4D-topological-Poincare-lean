import Submission.P4D.Port436
import Submission.P4D.DifferentialClosedGluing

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set CategoryTheory

namespace LashofNamedCoverPullback
variable {E M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace E M] [ChartedSpace E Q]
  {X Y K Z : Set M}

omit [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [ChartedSpace E M] [ChartedSpace E Q] in
/-- Original named corner objects of a closed cover, without dependent rewrite
casts left in the restriction morphisms. -/
theorem regular_isPullback (hX : IsClosed X) (hY : IsClosed Y)
    (hK : X ∪ Y = K) (hZ : X ∩ Y = Z)
    (hXK : X ⊆ K) (hYK : Y ⊆ K) (hZX : Z ⊆ X) (hZY : Z ⊆ Y) :
    IsPullback (LashofRegularGermSSet.restriction (Q := Q) hXK)
      (LashofRegularGermSSet.restriction (Q := Q) hYK)
      (LashofRegularGermSSet.restriction (Q := Q) hZX)
      (LashofRegularGermSSet.restriction (Q := Q) hZY) := by
  subst K
  subst Z
  exact LashofRegularClosedSSet.restriction_isPullback hX hY

/-- The same exact named-corner identification for original formal germs. -/
theorem formal_isPullback (hX : IsClosed X) (hY : IsClosed Y)
    (hK : X ∪ Y = K) (hZ : X ∩ Y = Z)
    (hXK : X ⊆ K) (hYK : Y ⊆ K) (hZX : Z ⊆ X) (hZY : Z ⊆ Y) :
    IsPullback (LashofFormalGermSSet.restriction (E := E) (Q := Q) hXK)
      (LashofFormalGermSSet.restriction (E := E) (Q := Q) hYK)
      (LashofFormalGermSSet.restriction (E := E) (Q := Q) hZX)
      (LashofFormalGermSSet.restriction (E := E) (Q := Q) hZY) := by
  subst K
  subst Z
  exact LashofFormalClosedSSet.restriction_isPullback hX hY

end LashofNamedCoverPullback
#print axioms LashofNamedCoverPullback.regular_isPullback
#print axioms LashofNamedCoverPullback.formal_isPullback
