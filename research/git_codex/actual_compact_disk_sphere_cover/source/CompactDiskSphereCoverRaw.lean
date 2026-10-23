import CompactDiskSphereCoverCore
noncomputable section
set_option autoImplicit false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualCompactDiskSphereCover
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane)
open ActualFixedSheetTransverseStep (SphereModel)

theorem actual_compact_disk_sphere_cover :
  ∀ (K : Set ℂ), IsCompact K →
    ∃ (R : ℝ) (q : CellBoundary 3 → ℂ), 0 < R ∧
      q = (fun p => R • CompressionSphere.sxy p) ∧
      ContMDiff SphereModel IPlane ∞ q ∧ K ⊆ range q :=
  compactDiskSphereCoverTarget_holds

end Poincare4D.ActualCompactDiskSphereCover
#print axioms Poincare4D.ActualCompactDiskSphereCover.actual_compact_disk_sphere_cover
