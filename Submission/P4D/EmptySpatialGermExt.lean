import Submission.P4D.Port436
import Submission.P4D.RegularDifferential

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Germs at an empty spatial carrier, unlike their representatives, agree
on the actual empty spatial neighborhood. Parameters remain arbitrary. -/
noncomputable section
set_option autoImplicit false
open Set CategoryTheory

namespace LashofEmptySpatialGermExt
variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q]

theorem regular_germ_empty_ext
    (f g : LashofRegularGerms.Germ P M Q (∅ : Set M)) : f = g := by
  induction f using Quotient.inductionOn with
  | h f =>
    induction g using Quotient.inductionOn with
    | h g =>
      apply Quotient.sound
      exact ⟨⊥, empty_subset _, bot_le, bot_le, fun _ x => False.elim x.property⟩

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [ChartedSpace E M] [ChartedSpace E Q]

theorem formal_germ_empty_ext
    (f g : LashofFormalSpatialGerms.FormalGerm (E := E) P M Q (∅ : Set M)) :
    f = g := by
  induction f using Quotient.inductionOn with
  | h f =>
    induction g using Quotient.inductionOn with
    | h g =>
      apply Quotient.sound
      refine ⟨⊥, empty_subset _, bot_le, bot_le, ∅, isOpen_empty, ?_, ?_⟩
      · intro b
        exact False.elim b.2.property
      · intro z hz
        exact False.elim hz

theorem regular_map_eq_of_empty {X : Set M} (hX : X = ∅) (K : SSet)
    (f g : K ⟶ LashofRegularGermSSet.regular M Q X) : f = g := by
  subst X
  ext n x
  exact regular_germ_empty_ext _ _

theorem formal_map_eq_of_empty {X : Set M} (hX : X = ∅) (K : SSet)
    (f g : K ⟶ LashofFormalGermSSet.formal (E := E) M Q X) : f = g := by
  subst X
  ext n x
  exact formal_germ_empty_ext _ _

end LashofEmptySpatialGermExt
#print axioms LashofEmptySpatialGermExt.regular_germ_empty_ext
#print axioms LashofEmptySpatialGermExt.formal_germ_empty_ext
#print axioms LashofEmptySpatialGermExt.regular_map_eq_of_empty
#print axioms LashofEmptySpatialGermExt.formal_map_eq_of_empty
