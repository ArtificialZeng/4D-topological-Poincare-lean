import DGPStatements
import DifferentialGeometry.Topology.PlanarJordan.InnermostDisk

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry DifferentialGeometry.Topology NativeComparisonTransport PlanarJordan
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

abbrev cutDisk := closedBall (0 : Disk 2) 1
abbrev cutBall := ball (0 : Disk 2) 1
abbrev cutCircle := sphere (0 : Disk 2) 1

/-- A selected innermost circle on an actual smooth disk. The cut is the
bounded Jordan region of the actual isolated zero set. -/
structure InteriorCutCircle {X : Set (W U)} (N : NeatFrontier U X) (f : Disk 2 → W U) where
  window : Set (Disk 2)
  open_window : IsOpen window
  window_in_disk : window ⊆ cutBall
  compact_level : IsCompact {z | z ∈ window ∧ N.ρ (f z) = N.c}
  connected_level : IsConnected {z | z ∈ window ∧ N.ρ (f z) = N.c}
  inside_in_disk : closure (Schoenflies.inside {z | z ∈ window ∧ N.ρ (f z) = N.c}) ⊆ cutBall
  inside_clear : ∀ z ∈ Schoenflies.inside {z | z ∈ window ∧ N.ρ (f z) = N.c}, N.ρ (f z) ≠ N.c

def InteriorCutCircle.closedCut {X : Set (W U)} {N : NeatFrontier U X} {f : Disk 2 → W U}
    (C : InteriorCutCircle N f) : Set (Disk 2) :=
  closure (Schoenflies.inside {z | z ∈ C.window ∧ N.ρ (f z) = N.c})

end Poincare4D.H1.Handle.I3C
