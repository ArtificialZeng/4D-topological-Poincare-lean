import DGPComplex
import DGPReparametrize

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- Relative disk general position for the native five-dimensional carrier,
with an exact outer annulus and controlled homotopies for the whole family. -/
theorem diskGeneralPosition_holds : DiskGeneralPosition U := by
  intro E _ _ e X N B hB k V hV hVi Q hQ
  let A (i : Fin k) := (Q i).reparametrize e
  have hA (i : Fin k) : (A i).seed '' shell ℂ (A i).r ⊆ (Q i).seed '' shell E (Q i).r := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨e z,shellMap e _ hz,rfl⟩
  obtain ⟨G,hG⟩ := relative_disk_general_position_complex N B V hV hVi A
    (fun i j hij => (hQ hij).mono (hA i) (hA j))
  let H (i : Fin k) := (G i).undoReparametrize e
  have hH (i : Fin k) : (H i).read '' unitDisk E ⊆ (G i).read '' unitDisk ℂ := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨e.symm z,diskMap e.symm hz,rfl⟩
  exact ⟨H,fun i j hij => (hG hij).mono (hH i) (hH j)⟩

end Poincare4D.H1.Handle.DGP
