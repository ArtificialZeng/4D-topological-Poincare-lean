import Submission.P4D.Port436
import Submission.P4D.FormalReparam
import Submission.P4D.RegularGermSSet

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual simplicial set of formal spatial germs, using the same original
coordinate simplices and parameter maps as the regular-family simplicial set.
All monotone maps act, including degeneracies. No Kan or equivalence certificate
is a field of this object. -/

noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms
open LashofRegularGermSSet (Parameter parameterMap parameterMap_id parameterMap_comp)

namespace LashofFormalGermSSet

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]

/-- Degree n is the actual formal germ quotient on the original coordinate
n-simplex, with its original ambient tangent microbundle. -/
def formal (M Q : Type*) [TopologicalSpace M] [TopologicalSpace Q]
    [ChartedSpace E M] [ChartedSpace E Q] (X : Set M) : SSet where
  obj n := FormalGerm (E := E) (Parameter n.unop) M Q X
  map f := ↾fun g => reparam g (parameterMap f.unop)
  map_id n := by
    ext g
    exact (congrArg (reparam g) (parameterMap_id n.unop)).trans (reparam_id g)
  map_comp f g := by
    ext h
    change reparam h (parameterMap (g.unop ≫ f.unop)) =
      reparam (reparam h (parameterMap f.unop)) (parameterMap g.unop)
    rw [parameterMap_comp, reparam_comp]

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E M] [ChartedSpace E Q] {X K : Set M}

/-- Every simplex-category map acts by the original continuous parameter map. -/
@[simp]
theorem formal_map {a b : SimplexCategory} (f : a ⟶ b)
    (g : (formal (E := E) M Q X).obj (op b)) :
    (formal (E := E) M Q X).map f.op g = reparam g (parameterMap f) := rfl

/-- The ordinary faces are exactly continuous pullback along the original
coordinate cofaces, not a newly defined face action. -/
@[simp]
theorem formal_face {n : ℕ} (X : Set M)
    (g : (formal (E := E) M Q X) _⦋n + 1⦌) (j : Fin (n + 2)) :
    (formal (E := E) M Q X).δ j g =
      reparam g (LashofHornGermRepresentatives.cofaceMap j) := rfl

/-- Spatial restriction of the original formal germs is a simplicial map. -/
def restriction (hXK : X ⊆ K) :
    formal (E := E) M Q K ⟶ formal (E := E) M Q X where
  app _ := ↾fun F => LashofFormalSpatialGerms.restrict hXK F
  naturality _ _ f := by
    ext F
    exact restrict_reparam hXK F (parameterMap f.unop)

@[simp]
theorem restriction_app {n : SimplexCategoryᵒᵖ} (hXK : X ⊆ K)
    (F : (formal (E := E) M Q K).obj n) :
    (restriction (E := E) (Q := Q) hXK).app n F =
      LashofFormalSpatialGerms.restrict hXK F := rfl

end LashofFormalGermSSet

#print axioms LashofFormalGermSSet.formal
#print axioms LashofFormalGermSSet.formal_map
#print axioms LashofFormalGermSSet.formal_face
#print axioms LashofFormalGermSSet.restriction
#print axioms LashofFormalGermSSet.restriction_app
