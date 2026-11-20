import I5XClearContours

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff BigOperators

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def protectedDiskImages {B X : Set (W U)} {N : NeatFrontier U X}
    (D : DiskFamily B X N) (i : Fin D.count) : Set (W U) :=
  (D.disk i).core '' sphere 0 1 ∪
    ⋃ j : {j : Fin D.count | j ≠ i}, (D.disk j.val).core '' closedBall 0 1

/-- Pure geometric selection data before any result is chosen. The
innermost planar region is small enough to isolate a union of contours. -/
structure IsolatedContour {B X : Set (W U)} {N : NeatFrontier U X}
    (D : DiskFamily B X N) where
  diskIndex : Fin D.count
  mode : Mode
  core : InteriorTwoCore X N mode
  core_in_band : core.site.disk ⊆ B
  region : Set (Disk 2)
  region_open : IsOpen region
  clears : (D.disk diskIndex).core '' (ball 0 1 ∩ region) ⊆
    core.site.disk ∪ protectedSide mode X
  disjoint_protected : Disjoint core.site.disk
    (protectedDiskImages D diskIndex ∪ (D.disk diskIndex).core '' (closedBall 0 1 \ region))
  removed : (innerLevel N (D.disk diskIndex).core ∩ region).Nonempty
  retained_clopen : IsClopen {z : innerLevel N (D.disk diskIndex).core | z.val ∉ region}

end Poincare4D.H1.Handle.I5X
