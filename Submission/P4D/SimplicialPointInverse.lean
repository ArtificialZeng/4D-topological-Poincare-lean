import Submission.P4D.Port436
import Submission.P4D.CanonicalPointInverse
import Submission.P4D.FormalGermSSet

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual canonical point inverse as a morphism of the EXISTING
simplicial germ carriers. No inverse/naturality certificate is an input. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite
open scoped Simplicial

namespace LashofFormalPointSimplicialInverse

/-- Every component is the canonical function on the original formal quotient;
arbitrary parameter naturality supplies ALL simplex-category arrows. -/
def pointInverseMap (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    LashofFormalGermSSet.formal (E := E) E E ({0} : Set E) ⟶
      LashofRegularGermSSet.regular E E ({0} : Set E) where
  app _ := ↾fun F => LashofFormalCanonicalPointInverse.pointInverse F
  naturality _ _ f := by
    ext F
    exact LashofFormalCanonicalPointInverse.pointInverse_reparam F
      (LashofRegularGermSSet.parameterMap f.unop)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

@[simp] theorem pointInverseMap_app {n : SimplexCategoryᵒᵖ}
    (F : (LashofFormalGermSSet.formal (E := E) E E ({0} : Set E)).obj n) :
    (pointInverseMap E).app n F = LashofFormalCanonicalPointInverse.pointInverse F := rfl

/-- The actual differential followed by the actual simplicial point inverse
is STRICTLY the identity on the original regular germ simplicial set. -/
theorem differential_comp_pointInverse (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    LashofFormalGermSSet.differential (E := E) E E ({0} : Set E) ≫ pointInverseMap E =
      𝟙 (LashofRegularGermSSet.regular E E ({0} : Set E)) := by
  ext n g
  exact LashofFormalCanonicalPointInverse.pointInverse_regularDifferential g

#print axioms pointInverseMap
#print axioms differential_comp_pointInverse

end LashofFormalPointSimplicialInverse
