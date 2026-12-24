import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.Manifold.CoveringAtlas

noncomputable section

/-! A local homeomorphism into a smooth manifold induces a smooth atlas on
its original source topology. The existing covering-atlas construction only
assumes a local homeomorphism, not a covering, surjection, or global injection.
This is the local-homeomorphism atlas step in Lashof's Lemma 1, not a producer
of the local homeomorphism required for puncture smoothing. -/

noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff

namespace PunctureSmoothing.LocalHomeomorphSmoothing

open DifferentialGeometry.Topology.Manifold

/-- Pull back the smooth structure along a local homeomorphism, preserving
the given topology on P and making the original map a local diffeomorphism.
No chart compatibility assumptions on P or global injectivity of f are inputs. -/
theorem exists_smooth_structure
    {E H N P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace N] [TopologicalSpace P]
    [ChartedSpace H N] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ N]
    (f : P → N) (hf : IsLocalHomeomorph f) :
    ∃ c : ChartedSpace H P,
      letI : ChartedSpace H P := c
      IsManifold I ∞ P ∧ IsLocalDiffeomorph I I ∞ f := by
  refine ⟨coveringChartedSpace (H := H) hf, ?_⟩
  exact ⟨covering_isManifold hf I, covering_projection_isLocalDiffeomorph hf I⟩

/-- The Euclidean-target form needed after producing an actual local
homeomorphism of the puncture. P is the same type with the same topology. -/
theorem exists_euclidean_smooth_structure
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]
    (f : P → E) (hf : IsLocalHomeomorph f) :
    ∃ c : ChartedSpace E P,
      letI : ChartedSpace E P := c
      IsManifold 𝓘(ℝ, E) ∞ P ∧ IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f :=
  exists_smooth_structure 𝓘(ℝ, E) f hf

end PunctureSmoothing.LocalHomeomorphSmoothing
