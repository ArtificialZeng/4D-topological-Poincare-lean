import VariableGlobalMain
import InnerChart

/-! Same actual variable-width native homotopy, same original inner torus.
This exact geometric avoidance is the missing premise for transferring unique
marked-torus incidence to the modified original disk. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3RoundingTorusAvoidance
open Set Metric Function Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas.Incoming (fVal)
open ActualC3VariableGlobal (nativeH)
open ActualC3NativeRadiusReadout (readoutRect)

def roundingTorusAvoidanceTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true)
    (s : I) (x : ℝ × ℝ), x ∈ readoutRect →
    ∀ u : Circle × Circle,
      fVal T (T.children 1 w).1 (nativeH T w hk (s,x)) ≠
        TorusNeighborhood.innerTorPoint T (T.children 1 w).1 (T.children 1 w).2 u

end Poincare4D.ActualC3RoundingTorusAvoidance
#print Poincare4D.ActualC3RoundingTorusAvoidance.roundingTorusAvoidanceTarget
