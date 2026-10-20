import RelativeNormalHeightCalibration
import EndpointCalibrationSplice

/-!
A scalar-normal version of the compact-bump displacement argument in
`SameTubeEndpointSplice.exists_local_endpoint_correction`. The original
`contDiff_supported_mul` proof is imported directly. Both genuine local
calibrations are produced by the scalar inverse-function theorem module.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Poincare4D.GlobalScalarNormalSplice
open RelativeNormalHeightCalibration

/-- A local same-normal coordinate correction supported near one endpoint.
Its scalar part is globally smooth even though the original calibration is
only a partial diffeomorphism. -/
theorem exists_local_scalar_normal_correction
    (c : ℝ)
    (Ψ : PartialDiffeomorph NormalPlaneModel NormalPlaneModel (ℝ × ℝ) (ℝ × ℝ) ∞)
    (ε : ℝ) (hε : 0 < ε)
    (hrect : ∀ t v, |t-c| < ε → |v| ≤ ε → (t,v) ∈ Ψ.source)
    (haxis : ∀ t, |t-c| < ε → Ψ (t,0) = (t,0)) :
    ∃ b : (ℝ × ℝ) → ℝ,
      ContDiff ℝ ∞ b ∧
      ContDiff ℝ ∞ (fun z => b z * ((Ψ z).1-z.1)) ∧
      (∀ t, b (t,0) * ((Ψ (t,0)).1-t) = 0) ∧
      (∀ z, (1:ℝ)/4 ≤ |z.1-c| → b z = 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < (1:ℝ)/4 ∧
        ∀ t v, |t-c| < δ → |v| ≤ δ → b (t,v) = 1 ∧ (t,v) ∈ Ψ.source := by
  let d : ℝ := min (ε/2) ((1:ℝ)/8)
  have hd : 0 < d := lt_min (half_pos hε) (by norm_num)
  have hdε : d < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hdc : d ≤ (1:ℝ)/8 := min_le_right _ _
  let B : ContDiffBump (c, (0 : ℝ)) :=
    { rIn := d/2, rOut := d, rIn_pos := half_pos hd,
      rIn_lt_rOut := half_lt_self hd }
  have hsrc : tsupport B ⊆ Ψ.source := by
    rw [B.tsupport_eq]
    intro z hz
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hz
    exact hrect z.1 z.2 ((le_max_left _ _).trans hz |>.trans_lt hdε)
      ((le_max_right _ _).trans hz |>.trans_lt hdε).le
  have hΨ : ContDiffOn ℝ ∞ Ψ Ψ.source :=
    contMDiffOn_iff_contDiffOn.mp Ψ.contMDiffOn
  have hscalar : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) => (Ψ z).1-z.1) Ψ.source :=
    (contDiffOn_fst.comp hΨ (fun _ _ => mem_univ _)).sub contDiffOn_fst
  refine ⟨B, B.contDiff, SameTubeEndpointSplice.contDiff_supported_mul Ψ.open_source B.contDiff hscalar hsrc,
    ?_, ?_, d/4, by positivity, ?_, ?_⟩
  · intro t
    by_cases hb : B (t,0) = 0
    · simp [hb]
    · have hm : (t,(0 : ℝ)) ∈ Function.support B := hb
      rw [B.support_eq, Metric.mem_ball, Prod.dist_eq, Real.dist_eq,
        dist_self, max_eq_left (abs_nonneg _)] at hm
      have ht := haxis t (hm.trans hdε)
      simp [ht]
  · intro z hz
    apply B.zero_of_le_dist
    change d ≤ dist z (c, (0 : ℝ))
    rw [Prod.dist_eq, Real.dist_eq]
    exact hdc.trans ((by norm_num : (1:ℝ)/8 ≤ (1:ℝ)/4).trans (hz.trans (le_max_left _ _)))
  · linarith
  · intro t v ht hv
    have hdist : dist (t,v) (c,(0 : ℝ)) ≤ d/2 := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_le (ht.le.trans (by linarith)) (hv.trans (by linarith))
    have hs : (t,v) ∈ Ψ.source := hrect t v (ht.trans (by linarith))
      (hv.trans ((by linarith : d/4 ≤ d).trans hdε.le))
    exact ⟨B.one_of_mem_closedBall hdist, hs⟩

/-- A single global smooth scalar retiming joins the two internally produced
endpoint calibrations, fixes the whole zero-normal axis, and is the identity
on the entire middle band. -/
theorem exists_global_scalar_normal_splice
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd₀ : deriv h 0 ≠ 0) (hd₁ : deriv h 1 ≠ 0) :
    ∃ k : (ℝ × ℝ) → ℝ,
      ContDiff ℝ ∞ k ∧
      (∀ t, k (t, 0) = t) ∧
      (∀ t ν, (1 : ℝ) / 4 ≤ t → t ≤ (3 : ℝ) / 4 → k (t, ν) = t) ∧
      (∀ t ν, (1 : ℝ) / 4 ≤ |t| → (1 : ℝ) / 4 ≤ |t - 1| → k (t, ν) = t) ∧
      ∃ η : ℝ, 0 < η ∧ η < (1 : ℝ) / 4 ∧
        ∀ t ν, |ν| ≤ η →
          (|t| < η → h (k (t, ν)) + ν = h t) ∧
          (|t - 1| < η → h (k (t, ν)) + ν = h t) := by
  obtain ⟨Ψ₀, _, hread₀, ε₀, hε₀, hrect₀, haxis₀⟩ :=
    exists_relative_normal_height_calibration hh 0 hd₀
  obtain ⟨Ψ₁, _, hread₁, ε₁, hε₁, hrect₁, haxis₁⟩ :=
    exists_relative_normal_height_calibration hh 1 hd₁
  obtain ⟨b₀, _, hc₀, ha₀, hz₀, δ₀, hδ₀, _, hn₀⟩ :=
    exists_local_scalar_normal_correction 0 Ψ₀ ε₀ hε₀ hrect₀ haxis₀
  obtain ⟨b₁, _, hc₁, ha₁, hz₁, δ₁, hδ₁, _, hn₁⟩ :=
    exists_local_scalar_normal_correction 1 Ψ₁ ε₁ hε₁ hrect₁ haxis₁
  let k : (ℝ × ℝ) → ℝ := fun z =>
    z.1 + b₀ z * ((Ψ₀ z).1 - z.1) + b₁ z * ((Ψ₁ z).1 - z.1)
  have hk : ContDiff ℝ ∞ k := (contDiff_fst.add hc₀).add hc₁
  have hoff (t ν : ℝ) (ht₀ : (1 : ℝ) / 4 ≤ |t|)
      (ht₁ : (1 : ℝ) / 4 ≤ |t - 1|) : k (t, ν) = t := by
    have hb₀ : b₀ (t, ν) = 0 := hz₀ (t, ν) (by simpa using ht₀)
    have hb₁ : b₁ (t, ν) = 0 := hz₁ (t, ν) ht₁
    simp only [k, hb₀, hb₁, zero_mul, add_zero]
  let η : ℝ := min δ₀ (min δ₁ ((1 : ℝ) / 8))
  have hη : 0 < η := lt_min hδ₀ (lt_min hδ₁ (by norm_num))
  have hη₀ : η ≤ δ₀ := min_le_left _ _
  have hη₁ : η ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hηsmall : η ≤ (1 : ℝ) / 8 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨k, hk, ?_, ?_, hoff, η, hη, by linarith, ?_⟩
  · intro t
    change t + b₀ (t, 0) * ((Ψ₀ (t, 0)).1 - t) +
      b₁ (t, 0) * ((Ψ₁ (t, 0)).1 - t) = t
    rw [ha₀ t, ha₁ t]
    ring
  · intro t ν hleft hright
    apply hoff
    · exact hleft.trans (le_abs_self t)
    · rw [abs_of_nonpos (by linarith : t - 1 ≤ 0)]
      linarith
  · intro t ν hν
    constructor
    · intro ht
      obtain ⟨hb₀, hsrc₀⟩ := hn₀ t ν (by simpa using ht.trans_le hη₀) (hν.trans hη₀)
      have hb₁ : b₁ (t, ν) = 0 := hz₁ (t, ν) (by
        have ht' : t < (1 : ℝ) / 8 := (le_abs_self t).trans_lt (ht.trans_le hηsmall)
        rw [abs_of_nonpos (by linarith : t - 1 ≤ 0)]
        linarith)
      have he : k (t, ν) = (Ψ₀ (t, ν)).1 := by
        change t + b₀ (t, ν) * ((Ψ₀ (t, ν)).1 - t) +
          b₁ (t, ν) * ((Ψ₁ (t, ν)).1 - t) = _
        rw [hb₀, hb₁]
        ring
      rw [he]
      have hlocal := (hread₀ _ hsrc₀).2
      rw [(hread₀ _ hsrc₀).1] at hlocal
      exact hlocal
    · intro ht
      obtain ⟨hb₁, hsrc₁⟩ := hn₁ t ν (ht.trans_le hη₁) (hν.trans hη₁)
      have hb₀ : b₀ (t, ν) = 0 := hz₀ (t, ν) (by
        have ht' : -(1 : ℝ) / 8 < t - 1 := by
          have hu := ht.trans_le hηsmall
          linarith [neg_abs_le (t - 1)]
        simp only [sub_zero]
        exact (by linarith : (1 : ℝ) / 4 ≤ t).trans (le_abs_self t))
      have he : k (t, ν) = (Ψ₁ (t, ν)).1 := by
        change t + b₀ (t, ν) * ((Ψ₀ (t, ν)).1 - t) +
          b₁ (t, ν) * ((Ψ₁ (t, ν)).1 - t) = _
        rw [hb₀, hb₁]
        ring
      rw [he]
      have hlocal := (hread₁ _ hsrc₁).2
      rw [(hread₁ _ hsrc₁).1] at hlocal
      exact hlocal

end Poincare4D.GlobalScalarNormalSplice
