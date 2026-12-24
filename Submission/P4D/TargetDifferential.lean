import Submission.P4D.Port436
import Submission.P4D.TargetDifferentialRepresentative
import Submission.P4D.RegularTargetSSet

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
universe u
open Set Topology CategoryTheory

namespace LashofFormalTargetHomeomorph
open LashofFormalSpatialGerms
variable {E P M : Type*} {Q Q' : Type u} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [TopologicalSpace Q'] [ChartedSpace E M]
  [ChartedSpace E Q] [ChartedSpace E Q']
  [TopologicalSpace.MetrizableSpace M] {X : Set M}

/-- The actual differential commutes with actual regular target
postcomposition, on the original formal quotient. -/
theorem regularDifferential_targetGerm [CompactSpace P] [T2Space P]
    (e : Q ≃ₜ Q') (f : LashofRegularGerms.Germ P M Q X) :
    regularDifferential (E := E) (DS051RegularTargetHomeomorph.targetGerm e f) =
      targetGerm e (regularDifferential (E := E) f) := by
  induction f using Quotient.inductionOn with
  | h f =>
    apply Quotient.sound
    exact (target_differential_agrees e f
      (DS051RegularTargetHomeomorph.targetFamily e f.family)
      (DS051RegularTargetHomeomorph.targetFamily_eval e f.family)).symm

/-- Precise naturality square for the ORIGINAL differential and the actual
regular/formal target isomorphisms, in the original spatial carrier. -/
theorem differential_square (e : Q ≃ₜ Q') (X : Set M) :
    LashofFormalGermSSet.differential (E := E) M Q X ≫ (targetIso e X).hom =
      (LashofRegularTargetHomeomorph.targetIso e X).hom ≫
        LashofFormalGermSSet.differential (E := E) M Q' X := by
  ext n f
  exact (regularDifferential_targetGerm e f).symm

end LashofFormalTargetHomeomorph
#print axioms LashofFormalTargetHomeomorph.regularDifferential_targetGerm
#print axioms LashofFormalTargetHomeomorph.differential_square
