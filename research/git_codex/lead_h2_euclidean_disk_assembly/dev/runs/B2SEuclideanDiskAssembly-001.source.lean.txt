import B2SBoundaryRank
import B2SDiskCurveAvoidance
import B2SInteriorRank
import B2SDiskSelfFinite
import B2SFiniteSourceShift

open Set Function Metric
open scoped ContDiff Manifold

namespace Poincare4D.B2S

/-- The normal filling for the original Euclidean disk input. -/
theorem euclidean_normal_filling : EuclideanNormalFillingInput := by
  intro D
  obtain ⟨_, G, U, _, _, hG, hGboundary, _, hGtrack, hU, hUcircle, hGrank, _⟩ :=
    exists_euclidean_boundary_rank_disk D 1 (by norm_num)
  obtain ⟨F, O, hF, hO, hOcircle, hEq, hDerivative, _, hFtrack⟩ :=
    euclidean_disk_curve_avoidance D G hG hGtrack hGboundary (ε := 1) (by norm_num)
  have hFboundary (z : Circle) : F z.val = D.F z.val :=
    (hEq (hOcircle z.property)).trans (hGboundary z)
  have hCircle : sphere (0 : ℂ) 1 ⊆ U ∩ O :=
    fun _ hz => ⟨hUcircle hz, hOcircle hz⟩
  have hRank : ∀ z ∈ U ∩ O, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) F z) := by
    intro z hz
    rw [hDerivative z hz.2]
    exact hGrank z hz.1
  obtain ⟨g, _, r, hg, hgtrack, hgrank, _, _, _, hgboundary, hr, hr1, _, _, hprotected⟩ :=
    exists_euclidean_rank_disk_with_protected_annulus D F hF hFboundary hFtrack
      (U ∩ O) (hU.inter hO) hCircle hRank
  have hAnnulus : InjOn g {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    apply hprotected.mono
    intro z hz
    exact ⟨mem_closedBall_zero_iff.mpr hz.2,
      fun hzball => (not_lt_of_ge hz.1) (mem_ball_zero_iff.mp hzball)⟩
  obtain ⟨N, _, _, _, _⟩ :=
    euclidean_normal_disk_of_protected_annulus D g hg hgboundary hgtrack hgrank hr hr1 hAnnulus
  exact ⟨N⟩

/-- The frozen radial-disk output for every original Euclidean disk input. -/
theorem euclidean_radial_disk (D : DiskInput E4) : Nonempty (RadialDisk D) :=
  euclidean_radial_of_normal_filling euclidean_normal_filling D

end Poincare4D.B2S
