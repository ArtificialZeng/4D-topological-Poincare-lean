import FixedSheetTarget
import CompressionMapSmooth
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
set_option autoImplicit false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualCompactDiskSphereCover
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane)
open ActualFixedSheetTransverseStep (SphereModel)

/-- A positive scaling of the actual canonical smooth sphere projection covers
any compact complex set. The compact set may be empty. No embedding is asserted. -/
def compactDiskSphereCoverTarget : Prop :=
  ∀ (K : Set ℂ), IsCompact K →
    ∃ (R : ℝ) (q : CellBoundary 3 → ℂ), 0 < R ∧
      q = (fun p => R • CompressionSphere.sxy p) ∧
      ContMDiff SphereModel IPlane ∞ q ∧ K ⊆ range q

end Poincare4D.ActualCompactDiskSphereCover
