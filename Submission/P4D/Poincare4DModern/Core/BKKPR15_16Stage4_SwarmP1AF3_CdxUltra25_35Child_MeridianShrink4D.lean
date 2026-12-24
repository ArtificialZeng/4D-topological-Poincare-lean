import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_SelectedMeridian4D

set_option maxSynthPendingDepth 3

noncomputable section

/-! Exact compact shrinking of an actual wide framed meridian exit,
preserving the fixed attaching region and excluding any additional
closed obstacle already missing that boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical


section Shrink
variable {M : Type} [MetricSpace M]

theorem cdxUltra25_wide_framed_exit_shrink_closed
    (F : Euc4 → M) (hFcont : ContinuousOn F swarmParTorusOpenDom)
    (Z : Set M) (hZ : IsClosed Z)
    (hBoundary : Disjoint (Set.range (F ∘ torusBasisBMap)) Z) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/16 ∧
      ∀ p : unitInterval × attachingRegion, F (cdxUltra25_wideExitRawFramed d p) ∉ Z := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  let H := F ∘ cdxUltra25_wideExitRawFramed (1/16)
  have hH : Continuous H := hFcont.comp_continuous
    (cdxUltra25_wideExitRawFramed_continuous _) (fun p =>
      (cdxUltra25_wideExitRawFramed_radial_project (by norm_num) (by norm_num) p).1)
  let S := H ⁻¹' Z
  have hS : IsCompact S := (hZ.preimage hH).isCompact
  have hS0 (p : unitInterval × attachingRegion) (hp : p ∈ S) : 0 < (p.1 : ℝ) := by
    by_contra h
    have h0 : p.1 = 0 := Subtype.ext (le_antisymm (le_of_not_gt h) p.1.2.1)
    have hp' : F (cdxUltra25_wideExitRawFramed (1/16) (0,p.2)) ∈ Z := by
      have he : (0,p.2) = p := Prod.ext h0.symm rfl
      rw [he]; exact hp
    rw [cdxUltra25_wideExitRawFramed_source] at hp'
    exact Set.disjoint_left.mp hBoundary ⟨p.2,rfl⟩ hp'
  by_cases hne : S.Nonempty
  · obtain ⟨p₀,hp₀,hmin⟩ := hS.exists_isMinOn hne
      (continuous_subtype_val.comp continuous_fst :
        Continuous (fun p : unitInterval × attachingRegion => (p.1 : ℝ))).continuousOn
    let a : ℝ := p₀.1.1 / 2
    have ha0 : 0 < a := half_pos (hS0 p₀ hp₀)
    have ha1 : a ≤ 1 := by dsimp [a]; linarith [p₀.1.2.2]
    let d : ℝ := a / 16
    refine ⟨d,by dsimp [d]; positivity,by dsimp [d]; linarith,?_⟩
    intro p hp
    let q : unitInterval × attachingRegion :=
      (⟨p.1.1*a, mul_nonneg p.1.2.1 ha0.le,
        (mul_le_of_le_one_left ha0.le p.1.2.2).trans ha1⟩, p.2)
    have he : cdxUltra25_wideExitRawFramed d p = cdxUltra25_wideExitRawFramed (1/16) q := by
      unfold cdxUltra25_wideExitRawFramed
      change torusThickMap _ _ ((1+p.1.1*d) • _) = torusThickMap _ _ ((1+p.1.1*a*(1/16:ℝ)) • _)
      rw [show 1+p.1.1*d = 1+p.1.1*a*(1/16) by dsimp [d]; ring]
    have hq : q ∈ S := by change F (cdxUltra25_wideExitRawFramed (1/16) q) ∈ Z; rwa [← he]
    have hle : (p₀.1 : ℝ) ≤ (q.1 : ℝ) := hmin hq
    have hqa : (q.1 : ℝ) ≤ a := by
      change p.1.1*a ≤ a
      exact mul_le_of_le_one_left ha0.le p.1.2.2
    dsimp [a] at hqa
    linarith [hS0 p₀ hp₀]
  · refine ⟨1/16,by norm_num,le_rfl,fun p hp => ?_⟩
    exact hne ⟨p,hp⟩

end Shrink

#print axioms cdxUltra25_wide_framed_exit_shrink_closed
end Poincare4DModern.Core
