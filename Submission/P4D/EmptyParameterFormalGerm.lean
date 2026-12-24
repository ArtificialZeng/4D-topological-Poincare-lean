import Submission.P4D.Port436
import Submission.P4D.FormalReparam

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual formal germ quotient over an empty parameter is subsingleton.
Its spatial set may be nonempty; the two actual neighborhoods are intersected. -/
set_option autoImplicit false
open Set Topology

namespace LashofFormalSpatialGerms

variable {E P M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q] {X : Set M}

theorem formalGerm_eq_of_isEmpty_parameter [IsEmpty P]
    (F G : FormalGerm (E := E) P M Q X) : F = G := by
  induction F using Quotient.inductionOn with
  | h F =>
    induction G using Quotient.inductionOn with
    | h G =>
      apply Quotient.sound
      refine ⟨F.domain ⊓ G.domain,
        (fun x hx => ⟨F.contains hx,G.contains hx⟩),
        inf_le_left,inf_le_right,univ,isOpen_univ,(fun _ => mem_univ _),?_⟩
      intro z _
      exact isEmptyElim z.val.1.1

instance subsingletonFormalGermOfIsEmptyParameter [IsEmpty P] :
    Subsingleton (FormalGerm (E := E) P M Q X) :=
  ⟨formalGerm_eq_of_isEmpty_parameter⟩

end LashofFormalSpatialGerms

#print axioms LashofFormalSpatialGerms.formalGerm_eq_of_isEmpty_parameter
