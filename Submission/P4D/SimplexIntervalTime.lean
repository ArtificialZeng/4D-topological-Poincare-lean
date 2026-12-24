import Submission.P4D.Port436
import Submission.P4D.RegularGermSSet
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The interval time determined by a simplex of the simplicial interval.
It is the second barycentric coordinate after the canonical coordinate map. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite
open scoped Simplicial ContinuousMap
open Convexity.StdSimplex LashofRegularGermSSet

namespace LashofPointSimplicialContraction

universe u

/-- Realize a simplex of Δ[1] as its actual continuous interval coordinate. -/
def simplexTime {n : SimplexCategory} (θ : (Δ[1] : SSet.{u}).obj (op n)) :
    C(Parameter n, unitInterval) :=
  ⟨fun x => coordinateHomeomorphI (parameterMap (SSet.stdSimplex.objEquiv θ) x),
    coordinateHomeomorphI.continuous.comp (parameterMap _).continuous⟩

/-- The time coordinate commutes with every simplex-category map. -/
theorem simplexTime_natural {m n : SimplexCategory} (f : m ⟶ n)
    (θ : (Δ[1] : SSet.{u}).obj (op n)) :
    simplexTime ((Δ[1] : SSet.{u}).map f.op θ) =
      (simplexTime θ).comp (parameterMap f) := by
  apply ContinuousMap.ext
  intro x
  change coordinateHomeomorphI
      (parameterMap (f ≫ SSet.stdSimplex.objEquiv θ) x) =
    coordinateHomeomorphI
      (parameterMap (SSet.stdSimplex.objEquiv θ) (parameterMap f x))
  rw [parameterMap_comp]
  rfl

/-- The initial simplicial inclusion gives constant time zero. -/
@[simp] theorem simplexTime_ι₀ {X : SSet.{u}} {n : SimplexCategory}
    (x : X.obj (op n)) :
    simplexTime ((SSet.ι₀.app (op n) x).2) =
      ContinuousMap.const (Parameter n) 0 := by
  apply ContinuousMap.ext
  intro y
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ
    (fun _ : Fin (n.len + 1) => (0 : Fin 2)) y.val 1 = 0
  simp [FunOnFinite.linearMap_apply_apply]

/-- The final simplicial inclusion gives constant time one. -/
@[simp] theorem simplexTime_ι₁ {X : SSet.{u}} {n : SimplexCategory}
    (x : X.obj (op n)) :
    simplexTime ((SSet.ι₁.app (op n) x).2) =
      ContinuousMap.const (Parameter n) 1 := by
  apply ContinuousMap.ext
  intro y
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ
    (fun _ : Fin (n.len + 1) => (1 : Fin 2)) y.val 1 = 1
  simpa [FunOnFinite.linearMap_apply_apply] using y.property.2

end LashofPointSimplicialContraction

#print axioms LashofPointSimplicialContraction.simplexTime
#print axioms LashofPointSimplicialContraction.simplexTime_natural
#print axioms LashofPointSimplicialContraction.simplexTime_ι₀
#print axioms LashofPointSimplicialContraction.simplexTime_ι₁
