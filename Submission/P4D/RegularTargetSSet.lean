import Submission.P4D.Port436
import Submission.P4D.RegularTargetHomeomorph
import Submission.P4D.RegularGermSSet

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
universe u
open Set CategoryTheory
open LashofRegularGermSSet (parameterMap)

namespace LashofRegularTargetHomeomorph
variable {M : Type*} {Q Q' : Type u} [TopologicalSpace M]
  [TopologicalSpace Q] [TopologicalSpace Q']

/-- Simplicial assembly of DeepSeek's actual target map on regular germs. -/
def targetMap (e : Q ≃ₜ Q') (X : Set M) :
    LashofRegularGermSSet.regular M Q X ⟶ LashofRegularGermSSet.regular M Q' X where
  app _ := ↾fun f => DS051RegularTargetHomeomorph.targetGerm e f
  naturality _ _ a := by
    ext f
    exact DS051RegularTargetHomeomorph.targetGerm_reparam e f (parameterMap a.unop)

/-- Both directions are actual target postcomposition, with DeepSeek's
proved inverse identities on the original regular germ quotient. -/
def targetIso (e : Q ≃ₜ Q') (X : Set M) :
    LashofRegularGermSSet.regular M Q X ≅ LashofRegularGermSSet.regular M Q' X where
  hom := targetMap e X
  inv := targetMap e.symm X
  hom_inv_id := by ext n f; exact DS051RegularTargetHomeomorph.targetGerm_symm e f
  inv_hom_id := by ext n f; exact DS051RegularTargetHomeomorph.targetGerm_symm_apply e f

theorem restriction_targetIso (e : Q ≃ₜ Q') {X K : Set M} (hXK : X ⊆ K) :
    LashofRegularGermSSet.restriction (Q := Q) hXK ≫ (targetIso e X).hom =
      (targetIso e K).hom ≫ LashofRegularGermSSet.restriction (Q := Q') hXK := by
  ext n f
  exact DS051RegularTargetHomeomorph.targetGerm_restrict e hXK f

end LashofRegularTargetHomeomorph
#print axioms LashofRegularTargetHomeomorph.targetMap
#print axioms LashofRegularTargetHomeomorph.targetIso
#print axioms LashofRegularTargetHomeomorph.restriction_targetIso
