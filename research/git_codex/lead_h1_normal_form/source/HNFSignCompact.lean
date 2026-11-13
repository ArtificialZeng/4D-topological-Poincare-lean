import HNFSiteFacts
import HA1Mixed
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle

/-- Uniform relative neighbourhood of a compact set; no ambient smooth extension is used. -/
theorem HNFcompact_tube {E Y : Type*} [PseudoMetricSpace E] [TopologicalSpace Y]
    {D K : Set E} {f : E → Y} {B : Set Y} (hK : IsCompact K)
    (hKD : K ⊆ D) (hf : ContinuousOn f D) (hB : IsOpen B) (hKB : MapsTo f K B) :
    ∃ d > 0, ∀ w ∈ D, ∀ v ∈ K, dist w v < d → f w ∈ B := by
  obtain ⟨V, hV, heq⟩ := continuousOn_iff'.1 hf B hB
  have hKV : K ⊆ V := by
    intro v hv
    have hh : v ∈ f ⁻¹' B ∩ D := ⟨hKB hv, hKD hv⟩
    rw [heq] at hh
    exact hh.1
  obtain ⟨d, hd, hsub⟩ := hK.exists_thickening_subset_open hV hKV
  refine ⟨d, hd, ?_⟩
  intro w hw v hv hdist
  have hh : w ∈ V ∩ D := ⟨hsub (Metric.mem_thickening_iff.2 ⟨v,hv,hdist⟩),hw⟩
  rw [← heq] at hh
  exact hh.1

/-- The scalar analytic argument uses a free first coordinate and a fixed transverse domain. -/
def HNFsignRegion {E F : Type*} [Norm E] [Norm F] (Z : Set F) : Set (E × F) :=
  {w | ‖w.1‖ ≤ 40 ∧ w.2 ∈ Z ∧ ‖w.2‖ ≤ 40}

theorem HNFball_uniqueDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) : UniqueDiffOn ℝ (closedBall (0 : E) r) := by
  apply uniqueDiffOn_convex (convex_closedBall 0 r)
  rw [interior_closedBall 0 hr.ne']
  exact ⟨0, by simpa using hr⟩

end Poincare4D.H1.Handle
