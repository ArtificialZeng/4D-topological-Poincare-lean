import Submission.P4D.Port436
import Submission.P4D.RegularFamilyGerms

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Empty parameter domains make actual regular germs unique. The spatial
set X may be nonempty: source neighborhoods are genuinely intersected. -/
set_option autoImplicit false
open Set Topology

namespace LashofRegularGerms

variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
    [TopologicalSpace Q] {X : Set M}

/-- All actual regular germs agree when only their parameter space is empty. -/
theorem germ_eq_of_isEmpty_parameter [IsEmpty P] (f g : Germ P M Q X) :
    f = g := by
  induction f using Quotient.inductionOn with
  | h f =>
    induction g using Quotient.inductionOn with
    | h g =>
      apply Quotient.sound
      refine ⟨f.domain ⊓ g.domain,
        (fun x hx => ⟨f.contains hx, g.contains hx⟩),
        inf_le_left, inf_le_right, ?_⟩
      intro p _x
      exact isEmptyElim p

instance subsingletonGermOfIsEmptyParameter [IsEmpty P] :
    Subsingleton (Germ P M Q X) := ⟨germ_eq_of_isEmpty_parameter⟩

end LashofRegularGerms
