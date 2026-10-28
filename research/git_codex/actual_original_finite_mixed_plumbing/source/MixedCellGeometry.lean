import FiniteMixedPlumbingTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteMixedPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualDoublePointPlumbing

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  {f g : ℂ → X} {S K : Set ℂ} {x y : ℂ} {q : X}

/-- The whole closed plumbing cell, not just its axes, is contained in the
actual branch-isolating neighborhood. -/
theorem mixedCell_subset_neighborhood (P : IsolatedMixedPlumbing f g S K x y q) :
    mixedCell P⊆P.neighborhood := by
  rintro z (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
  · exact P.left_closed_in hu
  · exact P.right_closed_in hu

/-- Closed source footprints map into the same physical neighborhood under
the original maps, rather than only under model embeddings. -/
theorem left_source_mapsTo (P : IsolatedMixedPlumbing f g S K x y q) :
    MapsTo f (closedBall x P.plumbing.radius) P.neighborhood := by
  intro z hz
  have hu : z-x∈closedBall (0:ℂ) P.plumbing.radius := by
    simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hz
  have h0 : (0:ℂ)∈closedBall (0:ℂ) P.plumbing.radius :=
    mem_closedBall_self P.plumbing.radius_pos.le
  have hmem := P.left_closed_in (show (z-x,0)∈closedPolydisk P.plumbing.radius from ⟨hu,h0⟩)
  have heq : x+(z-x)=z := by abel
  rwa [P.plumbing.left_eq (z-x) hu,heq] at hmem

theorem right_source_mapsTo (P : IsolatedMixedPlumbing f g S K x y q) :
    MapsTo g (closedBall y P.plumbing.radius) P.neighborhood := by
  intro z hz
  have hu : z-y∈closedBall (0:ℂ) P.plumbing.radius := by
    simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hz
  have h0 : (0:ℂ)∈closedBall (0:ℂ) P.plumbing.radius :=
    mem_closedBall_self P.plumbing.radius_pos.le
  have hmem := P.right_closed_in (show (z-y,0)∈closedPolydisk P.plumbing.radius from ⟨hu,h0⟩)
  have heq : y+(z-y)=z := by abel
  rwa [P.plumbing.right_eq (z-y) hu,heq] at hmem

/-- Compactness is obtained from the actual inverse chart on its certified
closed target, separately for both plumbing parametrizations. -/
theorem mixedCell_isCompact (P : IsolatedMixedPlumbing f g S K x y q) :
    IsCompact (mixedCell P) := by
  have hleft : ContinuousOn (H0 P.plumbing.normalForm) (closedPolydisk P.plumbing.radius) :=
    P.plumbing.normalForm.chart.symm.contMDiffOn.continuousOn.mono P.plumbing.closed_target
  have hright : ContinuousOn (H1 P.plumbing.normalForm) (closedPolydisk P.plumbing.radius) :=
    P.plumbing.normalForm.chart.symm.contMDiffOn.continuousOn.comp
      continuous_swap.continuousOn (fun _ hz => P.plumbing.closed_target (swap_mem_closedPolydisk hz))
  exact (P.plumbing.closed_compact.image_of_continuousOn hleft).union
    (P.plumbing.closed_compact.image_of_continuousOn hright)

end Poincare4D.ActualOriginalFiniteMixedPlumbing
#print axioms Poincare4D.ActualOriginalFiniteMixedPlumbing.mixedCell_isCompact
