import Submission.P4D.Port436
import Submission.P4D.PointHomotopyCoordinates

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Exact original interval/coordinate-simplex parameter maps. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory
open scoped Simplicial ContinuousMap
open Convexity.StdSimplex LashofRegularGermSSet
namespace LashofPointRelativeRepresentatives

def intervalCoordinate : C(Parameter ⦋1⦌, unitInterval) :=
  ⟨coordinateHomeomorphI,coordinateHomeomorphI.continuous⟩

def intervalSimplex : C(unitInterval, Parameter ⦋1⦌) :=
  ⟨coordinateHomeomorphI.symm,coordinateHomeomorphI.symm.continuous⟩

theorem intervalCoordinate_intervalSimplex :
    intervalCoordinate.comp intervalSimplex = ContinuousMap.id unitInterval := by
  apply ContinuousMap.ext
  intro x
  exact coordinateHomeomorphI.apply_symm_apply x

theorem intervalSimplex_intervalCoordinate :
    intervalSimplex.comp intervalCoordinate = ContinuousMap.id (Parameter ⦋1⦌) := by
  apply ContinuousMap.ext
  intro x
  exact coordinateHomeomorphI.symm_apply_apply x

theorem intervalCoordinate_start :
    intervalCoordinate.comp (parameterMap (SimplexCategory.δ (1 : Fin 2))) =
      ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ (SimplexCategory.δ (1 : Fin 2)).toOrderHom x.val 1 = 0
  have he : ((SimplexCategory.δ (1 : Fin 2)).toOrderHom : Fin 1 → Fin 2) =
      (fun _ => 0) := by funext i; fin_cases i; rfl
  rw [he]
  simp [FunOnFinite.linearMap_apply_apply]

theorem intervalCoordinate_end :
    intervalCoordinate.comp (parameterMap (SimplexCategory.δ (0 : Fin 2))) =
      ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ (SimplexCategory.δ (0 : Fin 2)).toOrderHom x.val 1 = 1
  have he : ((SimplexCategory.δ (0 : Fin 2)).toOrderHom : Fin 1 → Fin 2) =
      (fun _ => 1) := by funext i; fin_cases i; rfl
  rw [he]
  simpa [FunOnFinite.linearMap_apply_apply] using x.property.2

theorem intervalSimplex_start :
    intervalSimplex.comp (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval)) =
      parameterMap (SimplexCategory.δ (1 : Fin 2)) := by
  apply ContinuousMap.ext
  intro x
  apply coordinateHomeomorphI.injective
  exact (coordinateHomeomorphI.apply_symm_apply (0 : unitInterval)).trans
    (congrArg (fun f : C(Parameter ⦋0⦌,unitInterval) => f x) intervalCoordinate_start).symm

theorem intervalSimplex_end :
    intervalSimplex.comp (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval)) =
      parameterMap (SimplexCategory.δ (0 : Fin 2)) := by
  apply ContinuousMap.ext
  intro x
  apply coordinateHomeomorphI.injective
  exact (coordinateHomeomorphI.apply_symm_apply (1 : unitInterval)).trans
    (congrArg (fun f : C(Parameter ⦋0⦌,unitInterval) => f x) intervalCoordinate_end).symm

#print axioms intervalCoordinate_start
#print axioms intervalCoordinate_end
#print axioms intervalSimplex_start
#print axioms intervalSimplex_end
end LashofPointRelativeRepresentatives
