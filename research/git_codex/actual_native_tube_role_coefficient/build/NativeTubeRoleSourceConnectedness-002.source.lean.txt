import NativeTubeFixedNormalTarget
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient

/-- Real connectedness of the actual unit two-sphere source, from its true
three-dimensional Euclidean model. This concerns no ambient working level. -/
theorem actual_source_sphere_connected :
    IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [←Module.finrank_eq_rank]
    norm_num
  exact isConnected_sphere hdim 0 (show (0:ℝ) ≤ 1 by norm_num)

theorem actual_source_sphere_preconnected : PreconnectedSpace CleanSphereArcs.SphereTwo :=
  Subtype.preconnectedSpace actual_source_sphere_connected.isPreconnected

def actualSourceSpherePoint : CleanSphereArcs.SphereTwo :=
  ⟨actual_source_sphere_connected.nonempty.choose,
    actual_source_sphere_connected.nonempty.choose_spec⟩

#print axioms actual_source_sphere_connected
#print axioms actual_source_sphere_preconnected
#print axioms actualSourceSpherePoint
end Poincare4D.ActualNativeTubeRoleCoefficient
