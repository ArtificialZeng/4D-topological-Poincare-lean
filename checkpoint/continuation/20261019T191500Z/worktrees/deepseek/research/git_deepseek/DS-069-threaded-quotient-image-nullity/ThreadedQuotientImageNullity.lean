import ThreadedQuotientImageNullityContract

noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace Poincare4D.BingShrinking.Whitehead.ThreadedQuotientImageNullityContract

open Poincare4D.BingShrinking.Whitehead.PrototypeLimitQuotientContract
open Poincare4D.BingShrinking.Whitehead.PrototypeQuotientNullityContract
open Poincare4D.BingShrinking.Whitehead.CantorExit
open DS045CantorGapIntervals

/-- Every placed disk lies in its own original spatial stage. -/
theorem placedDisk_spatial_subset {v : List Bool} {θ : ℝ × ℝ → ℝ} :
    placedDisk v θ ⊆ {x : Ambient | (x.1, x.2.2) ∈ rotStage v.length} := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  exact placedDisk_spatial_mem hp

/-- Checkpoint 1: for every original family with the existing tagged output and
tolerances, deep placed-disk images have uniformly small quotient diameter. -/
theorem uniform_threaded_image_nullity_checkpoint : UniformThreadedImageNullityCheckpoint := by
  intro W θ ε κ hfam η hη
  obtain ⟨N₁, hN₁⟩ := uniform_infDist_eventually (η / 4) (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k ≥ K, 3 * (1 / 3 : ℝ) ^ (k + 1) < η / 2 := by
    have h0 : Tendsto (fun k : ℕ => (1 / 3 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h1 : Tendsto (fun k : ℕ => (1 / 3 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      h0.comp (tendsto_add_atTop_nat 1)
    have ht : Tendsto (fun k : ℕ => 3 * (1 / 3 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
      simpa using h1.const_mul 3
    exact Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds (show (0 : ℝ) < η / 2 by linarith)))
  refine ⟨max N₁ K, ?_⟩
  intro v hv x hx y hy
  have hv₁ : N₁ ≤ v.length := le_trans (le_max_left _ _) hv
  have hvK : K ≤ v.length := le_trans (le_max_right _ _) hv
  obtain ⟨hεv, hκv, hsum, htag⟩ := hfam v
  unfold TaggedOutput at htag
  rcases htag with ⟨hW1, hW2, -, -, hper, -⟩
  have hd : SubinductionDisk v (κ v) (W v) (θ v) := hper ()
  have hW0 : 0 ≤ W v := le_of_lt (lt_trans (CantorExit.gapHalfWidth_pos v) hW1)
  -- spatial part: both spatial coordinates sit deep in the common stage
  have hxsp : (x.1, x.2.2) ∈ rotStage v.length := placedDisk_spatial_subset hx
  have hysp : (y.1, y.2.2) ∈ rotStage v.length := placedDisk_spatial_subset hy
  have hsp : dist (collapseMap whSpatial (x.1, x.2.2)) (collapseMap whSpatial (y.1, y.2.2)) < η / 2 := by
    rw [dist_collapseMap]
    have h1 : infDist (x.1, x.2.2) whSpatial < η / 4 := hN₁ v.length hv₁ _ hxsp
    have h2 : infDist (y.1, y.2.2) whSpatial < η / 4 := hN₁ v.length hv₁ _ hysp
    calc collapseDist whSpatial (x.1, x.2.2) (y.1, y.2.2)
        ≤ infDist (x.1, x.2.2) whSpatial + infDist (y.1, y.2.2) whSpatial := min_le_right _ _
      _ < η / 4 + η / 4 := by linarith
      _ = η / 2 := by ring
  -- radial part: the heights of both points lie in the original window
  have hxw := placedDisk_height_mem_window (v := v) (κ := κ v) (W := W v) (ε := ε v) (θ := θ v)
    hd hW0 hW2 hx
  have hyw := placedDisk_height_mem_window (v := v) (κ := κ v) (W := W v) (ε := ε v) (θ := θ v)
    hd hW0 hW2 hy
  have hrad : dist x.2.1 y.2.1 < η / 2 := by
    have hG := gap_width v
    have h3 : 3 * (1 / 3 : ℝ) ^ (v.length + 1) < η / 2 := hK v.length hvK
    rw [Real.dist_eq]
    have hle : |x.2.1 - y.2.1| ≤
        (rightEndpoint v + (ε v + κ v)) - (leftEndpoint v - (ε v + κ v)) := by
      rw [abs_sub_le_iff]
      exact ⟨by linarith [hxw.2, hyw.1], by linarith [hxw.1, hyw.2]⟩
    have hval : (rightEndpoint v + (ε v + κ v)) - (leftEndpoint v - (ε v + κ v))
        = (rightEndpoint v - leftEndpoint v) + 2 * (ε v + κ v) := by ring
    rw [hval, hG] at hle
    linarith
  -- the product metric is the maximum of the two coordinates
  have hpair : dist (levelCollapse x) (levelCollapse y)
      = max (dist (collapseMap whSpatial (x.1, x.2.2)) (collapseMap whSpatial (y.1, y.2.2)))
          (dist x.2.1 y.2.1) := by
    simp only [levelCollapse]
    exact Prod.dist_eq
  rw [hpair]
  exact max_lt (by linarith) (by linarith)

/-- Checkpoint 2: only finitely many original placed-disk images have diameter at
least any fixed positive threshold. -/
theorem finite_large_threaded_images_checkpoint : FiniteLargeThreadedImagesCheckpoint := by
  intro W θ ε κ hfam η hη
  obtain ⟨N, hN⟩ := uniform_threaded_image_nullity_checkpoint W θ ε κ hfam (η / 2) (by linarith)
  refine (finite_words_length_lt N).subset ?_
  intro v hv
  change η ≤ diam (levelCollapse '' placedDisk v (θ v)) at hv
  change v.length < N
  by_contra hlt
  push_neg at hlt
  have hdiam : diam (levelCollapse '' placedDisk v (θ v)) ≤ η / 2 := by
    refine diam_le_of_forall_dist_le (by linarith) ?_
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact le_of_lt (hN v hlt x hx y hy)
  linarith

end Poincare4D.BingShrinking.Whitehead.ThreadedQuotientImageNullityContract

#print axioms Poincare4D.BingShrinking.Whitehead.ThreadedQuotientImageNullityContract.uniform_threaded_image_nullity_checkpoint
#print axioms Poincare4D.BingShrinking.Whitehead.ThreadedQuotientImageNullityContract.finite_large_threaded_images_checkpoint
