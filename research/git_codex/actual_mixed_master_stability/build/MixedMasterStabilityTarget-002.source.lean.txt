import FixedSheetTarget
import DifferentialGeometry.Topology.Manifold.Coincidences

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedMasterStability
open ManifoldRelativeImmersion ActualFixedSheetTransverseStep DifferentialGeometry.Topology

/-- True compact mixed-transversality stability for an arbitrary genuine joint
family. The original sphere g is fixed. Only C1 at the original compact fibre
is assumed; no successful later parameter or stability neighborhood is input. -/
def mixedMasterStabilityTarget : Prop :=
  ∀ (P:Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (X:Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f:P→ℂ→X) (g:CellBoundary 3→X) (C:Set ℂ),
    IsCompact C → ContMDiff SphereModel JFour ∞ g →
    (∀ z∈C, ContMDiffAt (𝓘(ℝ,P).prod IPlane) JFour 1 (uncurry f) ((0:P),z)) →
    NativeMixedSurjectiveOn (f 0) g (C ×ˢ univ) →
    ∀ᶠ v in 𝓝 (0:P), NativeMixedSurjectiveOn (f v) g (C ×ˢ univ)

/-- An actual open common parameter gate, suitable for the next finite master
construction, obtained from the same original compact-fibre hypotheses. -/
def mixedMasterOpenGateTarget : Prop :=
  ∀ (P:Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (X:Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f:P→ℂ→X) (g:CellBoundary 3→X) (C:Set ℂ),
    IsCompact C → ContMDiff SphereModel JFour ∞ g →
    (∀ z∈C, ContMDiffAt (𝓘(ℝ,P).prod IPlane) JFour 1 (uncurry f) ((0:P),z)) →
    NativeMixedSurjectiveOn (f 0) g (C ×ˢ univ) →
    ∃ (V:Set P),IsOpen V ∧ (0:P)∈V ∧
      ∀ v∈V, NativeMixedSurjectiveOn (f v) g (C ×ˢ univ)
end Poincare4D.ActualMixedMasterStability
