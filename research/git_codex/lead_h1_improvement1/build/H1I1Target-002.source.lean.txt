import H1I1Defining
import RevH1Checks

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I1
open ActualClosedTailCompactRegion

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Frozen H1 leaf I1: remove exactly the compact components of sufficiently deep
original regular tails. The stage-free reduction uses the identity selection. -/
theorem improveTarget_zero_holds : ∀ R : OriginalRealization U, improveTarget R 0 := by
  intro R
  apply RevH1.improveTarget_of_stageFree R 0
  intro lo hi n _ _
  obtain ⟨b, hb, hdeep⟩ := retained_deep R (lo+1) hi
  refine ⟨retainedSet R (lo+1), b, hb, retained_closed R (lo+1),
    retained_neat R (lo+1), ?_, hdeep, retained_invUpTo_one R (lo+1) n⟩
  intro x hx
  exact (level_strictMono R (Nat.lt_succ_self lo)).trans_le hx.1

end Poincare4D.H1
