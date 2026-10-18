import ManifoldPointInverse
import FormalGermSSet

/-! The actual canonical point inverse as a morphism of the EXISTING
simplicial germ carriers. No inverse/naturality certificate is an input. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite
open scoped Simplicial

namespace LashofManifoldPointSimplicialInverse

/-- Every component is the canonical function on the original formal quotient;
arbitrary parameter naturality supplies ALL simplex-category arrows. -/
def pointInverseMap (E Q : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace Q] [ChartedSpace E Q] :
    LashofFormalGermSSet.formal (E := E) E Q ({0} : Set E) ⟶
      LashofRegularGermSSet.regular E Q ({0} : Set E) where
  app _ := ↾fun F => LashofFormalManifoldPointInverse.pointInverse F
  naturality _ _ f := by
    ext F
    exact LashofFormalManifoldPointInverse.pointInverse_reparam F
      (LashofRegularGermSSet.parameterMap f.unop)

variable {E Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace Q] [ChartedSpace E Q]

@[simp] theorem pointInverseMap_app {n : SimplexCategoryᵒᵖ}
    (F : (LashofFormalGermSSet.formal (E := E) E Q ({0} : Set E)).obj n) :
    (pointInverseMap E Q).app n F = LashofFormalManifoldPointInverse.pointInverse F := rfl

/-- The actual differential followed by the actual simplicial point inverse
is STRICTLY the identity on the original regular germ simplicial set. -/
theorem differential_comp_pointInverse (E Q : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace Q] [ChartedSpace E Q] :
    LashofFormalGermSSet.differential (E := E) E Q ({0} : Set E) ≫ pointInverseMap E Q =
      𝟙 (LashofRegularGermSSet.regular E Q ({0} : Set E)) := by
  ext n g
  exact LashofFormalManifoldPointInverse.pointInverse_regularDifferential g

#print axioms pointInverseMap
#print axioms differential_comp_pointInverse

end LashofManifoldPointSimplicialInverse
