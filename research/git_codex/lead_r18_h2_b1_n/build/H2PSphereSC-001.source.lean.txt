import DifferentialGeometry.Topology.FundamentalGroup.Sphere

/-! Simple connectedness of the unit 4-sphere `S⁴ ⊂ EuclideanSpace ℝ (Fin 5)`. -/

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace

namespace Poincare4D.H2N
open DifferentialGeometry.Topology

theorem unitSphereE5_simplyConnected :
    SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  let v : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.single 0 (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  refine simplyConnectedSpace_sphere_of_orthogonal_rank_gt_one v hv ?_
  have h5 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 5 := finrank_euclideanSpace_fin
  have hspan : Module.finrank ℝ (ℝ ∙ v) = 1 :=
    finrank_span_singleton (norm_ne_zero_iff.1 (by rw [hv]; norm_num))
  have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
  have h4 : Module.finrank ℝ (ℝ ∙ v)ᗮ = 4 := by omega
  rw [← Module.finrank_eq_rank, h4]; norm_num

end Poincare4D.H2N
