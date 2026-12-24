import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.Homology.Local.Noncompact
import Submission.P4D.DifferentialGeometry.Topology.Homology.Spheres.CompactZero

set_option maxSynthPendingDepth 3

noncomputable section


namespace DifferentialGeometry.Topology

open scoped Manifold ContDiff ContinuousMap
open Metric

theorem compactSpace_of_homotopyEquiv_sphere {n : ℕ} {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : CompactSpace M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact SingularPair.compactSpace_of_homotopyEquiv_sphere_zero e
  · exact SingularPair.compactSpace_of_homotopyEquiv_sphere_of_one_le hn e

end DifferentialGeometry.Topology
