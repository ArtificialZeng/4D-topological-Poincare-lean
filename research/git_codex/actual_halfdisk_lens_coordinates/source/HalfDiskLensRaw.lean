import HalfDiskOriginalRegularity

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualHalfDiskLensCoordinates

/-- Literal original geometric target, with the actual lens and rational clock. -/
theorem actual_halfDisk_lens_coordinates :
  ∃ D : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ℂ (ℝ × ℝ) ∞,
    (D : ℂ → ℝ × ℝ) = toLens ∧ (D.symm : ℝ × ℝ → ℂ) = fromLens ∧
    D.source = sourceHalfPlane ∧ D.target = targetHalfPlane ∧
    upperHalfDisk ⊆ D.source ∧ WholeWhitneyCollar.lens ⊆ D.target ∧
    D '' upperHalfDisk = WholeWhitneyCollar.lens ∧
    (∀ t : ℝ, D (t : ℂ) = WholeWhitneyCollar.diam ((t + 1) / 2)) ∧
    (∀ t : ℝ, D (WhitneyBoundaryRealization.UpperArc.circle t) =
      WholeWhitneyCollar.upper ((t + 1) / 2)) := halfDiskLensCoordinatesTarget_holds

#print axioms actual_halfDisk_lens_coordinates
#print axioms actual_original_boundary_parameters
#print axioms actual_original_halfDisk_rank

end Poincare4D.ActualHalfDiskLensCoordinates
