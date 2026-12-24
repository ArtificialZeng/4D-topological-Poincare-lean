import Submission.P4D.Port436
import Submission.P4D.ShellIsotopyEndpoint
import Submission.P4D.IntervalCoordinateMaps

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open CategoryTheory
open scoped Simplicial ContinuousMap
open LashofRegularGermSSet LashofPointRelativeRepresentatives
namespace LashofOriginalShellComparison

def pointTime : C(Parameter ⦋1⦌, Parameter ⦋0⦌ × unitInterval) :=
  (parameterMap (SimplexCategory.σ (0 : Fin 1))).prodMk intervalCoordinate

theorem pointTime_start :
    pointTime.comp (parameterMap (SimplexCategory.δ (1 : Fin 2))) = atTime 0 := by
  apply ContinuousMap.ext
  intro x
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · exact congrArg (fun f : C(Parameter ⦋0⦌,unitInterval) => f x) intervalCoordinate_start

theorem pointTime_end :
    pointTime.comp (parameterMap (SimplexCategory.δ (0 : Fin 2))) = atTime 1 := by
  apply ContinuousMap.ext
  intro x
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · exact congrArg (fun f : C(Parameter ⦋0⦌,unitInterval) => f x) intervalCoordinate_end

theorem pointTime_forget :
    (DS027.forgetTime (P := Parameter ⦋0⦌)).comp pointTime =
      parameterMap (SimplexCategory.σ (0 : Fin 1)) := rfl

#print axioms pointTime_start
#print axioms pointTime_end
#print axioms pointTime_forget
end LashofOriginalShellComparison
