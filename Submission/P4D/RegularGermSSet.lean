import Submission.P4D.Port436
import Submission.P4D.LocalStandardFaceLifting
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The literal simplicial set of spatial germs of regular parameter families.
The parameters are the existing coordinate simplices; equality remains uniform
on one open spatial neighborhood. No horn filler is built into the object.
Lashof, Aarhus notes, printed pp. 292–294. -/

noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite
open scoped Simplicial ContinuousMap
open Convexity.StdSimplex
open LashofRegularGerms

namespace LashofRegularGermSSet

abbrev Parameter (n : SimplexCategory) := coordinateSet ℝ (Fin (n.len + 1))

/-- All monotone vertex maps act on the actual coordinate simplex, including
the degeneracies. -/
def parameterMap {a b : SimplexCategory} (f : a ⟶ b) : C(Parameter a, Parameter b) :=
  ⟨coordinateMap f.toOrderHom, continuous_coordinateMap f.toOrderHom⟩

@[simp] theorem parameterMap_id (a : SimplexCategory) :
    parameterMap (𝟙 a) = ContinuousMap.id (Parameter a) := by
  apply ContinuousMap.ext
  intro x
  exact coordinateMap_id_apply x

@[simp] theorem parameterMap_comp {a b c : SimplexCategory}
    (f : a ⟶ b) (g : b ⟶ c) :
    parameterMap (f ≫ g) = (parameterMap g).comp (parameterMap f) := by
  apply ContinuousMap.ext
  intro x
  exact (coordinateMap_comp_apply f.toOrderHom g.toOrderHom x).symm

/-- Degree n consists of the already-defined, actual regular-family germs on
the coordinate n-simplex. In particular this is not a nerve of formal proof data. -/
def regular (M Q : Type*) [TopologicalSpace M] [TopologicalSpace Q]
    (X : Set M) : SSet where
  obj n := Germ (Parameter n.unop) M Q X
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
  {X K : Set M}

/-- The simplicial map is exactly restriction of the original spatial germs. -/
def restriction (hXK : X ⊆ K) : regular M Q K ⟶ regular M Q X where
  app _ := ↾fun f => LashofLocalGermRestriction.restrict hXK f
  naturality _ _ f := by
    ext g
    exact LashofLocalStandardFaces.restrict_reparam hXK g (parameterMap f.unop)

@[simp] theorem regular_face {n : ℕ} (X : Set M)
    (g : (regular M Q X) _⦋n+1⦌) (j : Fin (n+2)) :
    (regular M Q X).δ j g =
      reparam g (LashofHornGermRepresentatives.cofaceMap j) := rfl

@[simp] theorem restriction_app {n : SimplexCategoryᵒᵖ} (hXK : X ⊆ K)
    (g : (regular M Q K).obj n) :
    (restriction (Q := Q) hXK).app n g =
      LashofLocalGermRestriction.restrict hXK g := rfl

end LashofRegularGermSSet

#print axioms LashofRegularGermSSet.regular
#print axioms LashofRegularGermSSet.restriction
