import Submission.P4D.Port436
import Submission.P4D.FormalTargetGerm
import Submission.P4D.FormalGermSSet

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
universe u
open Set CategoryTheory
open LashofRegularGermSSet (parameterMap)

namespace LashofFormalTargetHomeomorph
variable {E M : Type*} {Q Q' : Type u} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [TopologicalSpace Q'] [ChartedSpace E M] [ChartedSpace E Q]
  [ChartedSpace E Q']

/-- Actual simplicial target map on every original coordinate simplex. -/
def targetMap (e : Q ≃ₜ Q') (X : Set M) :
    LashofFormalGermSSet.formal (E := E) M Q X ⟶
      LashofFormalGermSSet.formal (E := E) M Q' X where
  app _ := ↾fun F => targetGerm e F
  naturality _ _ f := by
    ext F
    exact targetGerm_reparam e F (parameterMap f.unop)

/-- The original formal simplicial object is transported by the actual target
homeomorphism and its inverse, retaining original source and carrier. -/
def targetIso (e : Q ≃ₜ Q') (X : Set M) :
    LashofFormalGermSSet.formal (E := E) M Q X ≅
      LashofFormalGermSSet.formal (E := E) M Q' X where
  hom := targetMap e X
  inv := targetMap e.symm X
  hom_inv_id := by ext n F; exact targetGerm_symm e F
  inv_hom_id := by ext n F; exact targetGerm_symm_apply e F

theorem restriction_targetMap (e : Q ≃ₜ Q') {X K : Set M} (hXK : X ⊆ K) :
    LashofFormalGermSSet.restriction (E := E) (Q := Q) hXK ≫ targetMap e X =
      targetMap e K ≫ LashofFormalGermSSet.restriction (E := E) (Q := Q') hXK := by
  ext n F
  exact targetGerm_restrict e hXK F

theorem restriction_targetIso (e : Q ≃ₜ Q') {X K : Set M} (hXK : X ⊆ K) :
    LashofFormalGermSSet.restriction (E := E) (Q := Q) hXK ≫ (targetIso e X).hom =
      (targetIso e K).hom ≫ LashofFormalGermSSet.restriction (E := E) (Q := Q') hXK :=
  restriction_targetMap e hXK

end LashofFormalTargetHomeomorph
#print axioms LashofFormalTargetHomeomorph.targetMap
#print axioms LashofFormalTargetHomeomorph.targetIso
#print axioms LashofFormalTargetHomeomorph.restriction_targetMap
#print axioms LashofFormalTargetHomeomorph.restriction_targetIso
