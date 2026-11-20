import I5XRegularGerms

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

/-- An untouched disk can be used with the actual new defining function. -/
def FrontierDisk.transfer_off_support {B X : Set (W U)} {N : NeatFrontier U X}
    {mode : Mode} (M : TradeMove B X N mode) (Res : M.Result) (D : FrontierDisk B X N)
    (hoff : ∀ w ∈ D.core '' closedBall 0 1, w ∉ closure M.support) :
    FrontierDisk B Res.tail Res.neat where
  core := D.core
  smooth := D.smooth
  injOn := D.injOn
  immersion := D.immersion
  in_band_interior := D.in_band_interior
  attaching := by
    rintro _ ⟨z, hz, rfl⟩
    exact (M.frontier_eq_off_closure Res (hoff _ (mem_image_of_mem _ (sphere_subset_closedBall hz)))).mp
      (D.attaching (mem_image_of_mem _ hz))
  regular := by
    intro z hz hEq
    have hCL := mem_image_of_mem D.core hz
    have hF' : D.core z ∈ frontier Res.tail := by rw [neat_frontier_eq Res.neat]; exact hEq
    have hO := hoff _ hCL
    have hF := (M.frontier_eq_off_closure Res hO).mpr hF'
    exact M.regular_persists_off_support Res D.smooth z hF (D.in_band_interior hCL).2 hO
      (D.regular z hz (N.frontier_subset hF))
  finitely_many := by
    have hEq := M.innerLevel_eq_sdiff_of_cleared_region Res D.core ∅
      (by simp) (fun z hz _ => hoff _ (mem_image_of_mem _ (ball_subset_closedBall hz)))
    rw [hEq, sdiff_empty]
    exact D.finitely_many

end Poincare4D.H1.Handle.I5X
