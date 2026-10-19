import PrototypeQuotientNullityContract

noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace Poincare4D.BingShrinking.Whitehead.PrototypeQuotientNullityContract

open Poincare4D.BingShrinking.Whitehead.PrototypeLimitQuotientContract
open Poincare4D.BingShrinking.Whitehead.CantorExit
open DS045CantorGapIntervals

/-- The original nested stages are decreasing in depth. -/
theorem rotStage_anti {n m : ℕ} (h : n ≤ m) : rotStage m ⊆ rotStage n := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact (rotStage_succ_subset _).trans ih

/-- The literal nested compact stages converge uniformly (in `infDist`) to their
common nonempty intersection `whSpatial`: no rate is claimed. -/
theorem uniform_infDist_eventually (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ rotStage n, infDist p whSpatial < η := by
  by_contra h
  push_neg at h
  choose n hn rest using h
  choose p hp hpd using rest
  -- compactness of the first stage produces a limit of a deep subsequence
  have hp0 : ∀ N, p N ∈ rotStage 0 := fun N =>
    rotStage_anti (Nat.zero_le (n N)) (hp N)
  obtain ⟨a, -, φ, hφ, htend⟩ := IsCompact.tendsto_subseq (isCompact_rotStage 0) hp0
  -- the limit lies in every stage, hence in the intersection
  have haSpatial : a ∈ whSpatial := by
    simp only [whSpatial, mem_iInter]
    intro m
    refine (isCompact_rotStage m).isClosed.mem_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop m] with k hk
    exact rotStage_anti (le_trans hk (le_trans (hφ.le_apply) (hn (φ k)))) (hp (φ k))
  -- positivity of the inf-distance survives the limit
  have hcl : IsClosed {q : Real.Angle × ℂ | η ≤ infDist q whSpatial} :=
    isClosed_le continuous_const (continuous_infDist_pt _)
  have hge : η ≤ infDist a whSpatial :=
    hcl.mem_of_tendsto htend (Eventually.of_forall fun k => hpd (φ k))
  have hzero : infDist a whSpatial = 0 := infDist_zero_of_mem haSpatial
  rw [hzero] at hge
  linarith

/-- Checkpoint 1: every original upper box which is deep enough has quotient image
diameter uniformly below `ε`. -/
theorem uniform_upper_box_nullity_checkpoint : UniformUpperBoxNullityCheckpoint := by
  intro ε hε
  have hε8 : 0 < ε / 8 := by linarith
  obtain ⟨N₁, hN₁⟩ := uniform_infDist_eventually (ε / 8) hε8
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k ≥ K, (1 / 3 : ℝ) ^ k < ε / 4 := by
    have ht : Tendsto (fun k : ℕ => (1 / 3 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hev : ∀ᶠ k in atTop, (1 / 3 : ℝ) ^ k < ε / 4 :=
      ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by linarith))
    exact Filter.eventually_atTop.mp hev
  refine ⟨max N₁ K, ?_⟩
  intro v hv x hx y hy
  have hv₁ : N₁ ≤ v.length := le_trans (le_max_left _ _) hv
  have hvK : K ≤ v.length := le_trans (le_max_right _ _) hv
  -- spatial part: both points are close to the common intersection
  have hsp : dist (collapseMap whSpatial (x.1, x.2.2)) (collapseMap whSpatial (y.1, y.2.2))
      ≤ ε / 4 := by
    rw [dist_collapseMap]
    have h1 : infDist (x.1, x.2.2) whSpatial < ε / 8 := hN₁ v.length hv₁ _ hx.1
    have h2 : infDist (y.1, y.2.2) whSpatial < ε / 8 := hN₁ v.length hv₁ _ hy.1
    calc collapseDist whSpatial (x.1, x.2.2) (y.1, y.2.2)
        = min (dist (x.1, x.2.2) (y.1, y.2.2))
            (infDist (x.1, x.2.2) whSpatial + infDist (y.1, y.2.2) whSpatial) := rfl
      _ ≤ infDist (x.1, x.2.2) whSpatial + infDist (y.1, y.2.2) whSpatial := min_le_right _ _
      _ ≤ ε / 8 + ε / 8 := by linarith
      _ = ε / 4 := by ring
  -- radial part: both heights lie in the same original closed gap
  have hr : dist x.2.1 y.2.1 ≤ (1 / 3 : ℝ) ^ (v.length + 1) := by
    rw [Real.dist_eq]
    have hx2 : x.2.1 ∈ Icc (leftEndpoint v) (rightEndpoint v) := hx.2
    have hy2 : y.2.1 ∈ Icc (leftEndpoint v) (rightEndpoint v) := hy.2
    rw [abs_sub_le_iff, ← gap_width v]
    exact ⟨by linarith [hx2.2, hy2.1], by linarith [hx2.1, hy2.2]⟩
  have hrad : (1 / 3 : ℝ) ^ (v.length + 1) < ε / 4 :=
    hK (v.length + 1) (le_trans hvK (Nat.le_succ _))
  -- the product metric is the maximum of the two coordinates
  have hpair : dist (levelCollapse x) (levelCollapse y)
      = max (dist (collapseMap whSpatial (x.1, x.2.2))
          (collapseMap whSpatial (y.1, y.2.2))) (dist x.2.1 y.2.1) := by
    simp only [levelCollapse]
    exact Prod.dist_eq
  rw [hpair]
  exact max_lt (by linarith) (by linarith)

/-- Checkpoint 2: only finitely many original upper-box images have diameter at
least any fixed positive threshold. -/
theorem finite_large_upper_boxes_checkpoint : FiniteLargeUpperBoxesCheckpoint := by
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_upper_box_nullity_checkpoint (ε / 2) (by linarith)
  refine (finite_words_length_lt N).subset ?_
  intro v hv
  change ε ≤ diam (levelCollapse '' upperBox v) at hv
  change v.length < N
  by_contra hlt
  push_neg at hlt
  have hdiam : diam (levelCollapse '' upperBox v) ≤ ε / 2 := by
    refine diam_le_of_forall_dist_le (by linarith) ?_
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact le_of_lt (hN v hlt x hx y hy)
  linarith

end Poincare4D.BingShrinking.Whitehead.PrototypeQuotientNullityContract

#print axioms Poincare4D.BingShrinking.Whitehead.PrototypeQuotientNullityContract.uniform_upper_box_nullity_checkpoint
#print axioms Poincare4D.BingShrinking.Whitehead.PrototypeQuotientNullityContract.finite_large_upper_boxes_checkpoint
