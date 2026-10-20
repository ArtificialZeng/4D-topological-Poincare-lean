import GlobalScalarNormalMonotonicity
import ActualCollaredRetainedHalfspace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.GlobalScalarNormalIntervalControl
open GlobalScalarNormalSplice

/-- The actual closed time-normal square. -/
abbrev ScalarNormalSquare (η : ℝ) := unitInterval × Icc (0 : ℝ) η

/-- The coordinate map uses the same scalar retiming and unchanged normal label. -/
def squareRetiming {k : (ℝ × ℝ) → ℝ} {η : ℝ}
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (0 : ℝ) η,
      k (t, ν) ∈ Icc (0 : ℝ) 1) :
    ScalarNormalSquare η → ScalarNormalSquare η := fun z =>
  (⟨k ((z.1 : ℝ), (z.2 : ℝ)), hbound _ z.1.property _ z.2.property⟩, z.2)

/-- Fiber order makes the actual compact square map a closed embedding. -/
theorem squareRetiming_isClosedEmbedding
    {k : (ℝ × ℝ) → ℝ} {η : ℝ} (hk : Continuous k)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (0 : ℝ) η,
      k (t, ν) ∈ Icc (0 : ℝ) 1)
    (hmono : ∀ ν ∈ Icc (0 : ℝ) η,
      StrictMonoOn (fun t : ℝ => k (t, ν)) (Icc 0 1)) :
    IsClosedEmbedding (squareRetiming hbound) := by
  have hc : Continuous (squareRetiming hbound) := by
    apply Continuous.prodMk _ continuous_snd
    apply Continuous.subtype_mk
    exact hk.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  apply hc.isClosedEmbedding
  intro z w he
  have hν := congrArg (fun x : ScalarNormalSquare η => x.2) he
  change z.2 = w.2 at hν
  have ht : (z.1 : ℝ) = (w.1 : ℝ) := by
    apply (hmono (z.2 : ℝ) z.2.property).injOn z.1.property w.1.property
    have hh := congrArg (fun x : ScalarNormalSquare η => (x.1 : ℝ)) he
    change k ((z.1 : ℝ), (z.2 : ℝ)) = k ((w.1 : ℝ), (w.2 : ℝ)) at hh
    simpa only [hν] using hh
  exact Prod.ext (Subtype.ext ht) hν

/-- The signed endpoint derivatives keep the SAME produced scalar splice in
the old closed time interval for inward normal parameters. Strict inward
parameters enter its interior, including both endpoint fibers. -/
theorem exists_global_scalar_normal_interval_control
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd₀ : deriv h 0 < 0) (hd₁ : 0 < deriv h 1) :
    ∃ k : (ℝ × ℝ) → ℝ,
      ContDiff ℝ ∞ k ∧
      (∀ t, k (t, 0) = t) ∧
      (∀ t ν, (1 : ℝ) / 4 ≤ t → t ≤ (3 : ℝ) / 4 → k (t, ν) = t) ∧
      (∀ t ν, (1 : ℝ) / 4 ≤ |t| → (1 : ℝ) / 4 ≤ |t - 1| → k (t, ν) = t) ∧
      ∃ η : ℝ, 0 < η ∧ η < (1 : ℝ) / 4 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ ν, |ν| ≤ η →
          0 < fderiv ℝ k (t, ν) (1, 0)) ∧
        (∀ ν, |ν| ≤ η → StrictMonoOn (fun t : ℝ => k (t, ν)) (Icc 0 1)) ∧
        (∀ t ν, |ν| ≤ η →
          (|t| < η → h (k (t, ν)) + ν = h t) ∧
          (|t - 1| < η → h (k (t, ν)) + ν = h t)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (0 : ℝ) η,
          k (t, ν) ∈ Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Ioc (0 : ℝ) η,
          k (t, ν) ∈ Ioo (0 : ℝ) 1) ∧
        ∃ F : ScalarNormalSquare η → ScalarNormalSquare η,
          IsClosedEmbedding F ∧
          (∀ z, ((F z).1 : ℝ) = k ((z.1 : ℝ), (z.2 : ℝ))) ∧
          (∀ z, (F z).2 = z.2) ∧
          (∀ z, (z.2 : ℝ) = 0 → F z = z) := by
  obtain ⟨k, hk, haxis, hmiddle, hoff, ε, hε, hεsmall, hpositive, hmono, hlocal⟩ :=
    exists_global_scalar_normal_monotone_splice hh (ne_of_lt hd₀) (ne_of_gt hd₁)
  obtain ⟨d₀, d₁, hd₀pos, hd₁pos, hanti₀, hmono₁⟩ :=
    ActualCollaredRetainedHalfspace.exists_endpoint_monotone_widths
      (hh.of_le (by simp)) hd₀ hd₁
  have hc₀ : (0 : ℝ) ∈ Ioo (-d₀) d₀ := ⟨by linarith, hd₀pos⟩
  have hc₁ : (1 : ℝ) ∈ Ioo (1 - d₁) (1 + d₁) := ⟨by linarith, by linarith⟩
  have hk₀ : Continuous (fun ν : ℝ => k (0, ν)) :=
    hk.continuous.comp (continuous_const.prodMk continuous_id)
  have hk₁ : Continuous (fun ν : ℝ => k (1, ν)) :=
    hk.continuous.comp (continuous_const.prodMk continuous_id)
  have hn₀ : (fun ν : ℝ => k (0, ν)) ⁻¹' Ioo (-d₀) d₀ ∈ 𝓝 (0 : ℝ) :=
    hk₀.continuousAt.preimage_mem_nhds (by simpa only [haxis] using isOpen_Ioo.mem_nhds hc₀)
  have hn₁ : (fun ν : ℝ => k (1, ν)) ⁻¹' Ioo (1 - d₁) (1 + d₁) ∈ 𝓝 (0 : ℝ) :=
    hk₁.continuousAt.preimage_mem_nhds (by simpa only [haxis] using isOpen_Ioo.mem_nhds hc₁)
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp hn₀
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hn₁
  let η : ℝ := min ε (min (r₀ / 2) (r₁ / 2))
  have hη : 0 < η := lt_min hε (lt_min (half_pos hr₀) (half_pos hr₁))
  have hηε : η ≤ ε := min_le_left _ _
  have hη₀ : η < r₀ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₀)
  have hη₁ : η < r₁ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₁)
  have hnear₀ (ν : ℝ) (hν : |ν| ≤ η) : k (0, ν) ∈ Ioo (-d₀) d₀ := by
    apply hball₀
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hν.trans_lt hη₀
  have hnear₁ (ν : ℝ) (hν : |ν| ≤ η) : k (1, ν) ∈ Ioo (1 - d₁) (1 + d₁) := by
    apply hball₁
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hν.trans_lt hη₁
  have hheight₀ (ν : ℝ) (hν : |ν| ≤ η) : h (k (0, ν)) + ν = h 0 :=
    (hlocal 0 ν (hν.trans hηε)).1 (by simpa using hε)
  have hheight₁ (ν : ℝ) (hν : |ν| ≤ η) : h (k (1, ν)) + ν = h 1 :=
    (hlocal 1 ν (hν.trans hηε)).2 (by simpa using hε)
  have hend₀ (ν : ℝ) (hν : ν ∈ Icc (0 : ℝ) η) : 0 ≤ k (0, ν) := by
    have habs : |ν| ≤ η := by simpa only [abs_of_nonneg hν.1] using hν.2
    exact (hanti₀.le_iff_ge (hnear₀ ν habs) hc₀).mp (by linarith [hheight₀ ν habs, hν.1])
  have hend₁ (ν : ℝ) (hν : ν ∈ Icc (0 : ℝ) η) : k (1, ν) ≤ 1 := by
    have habs : |ν| ≤ η := by simpa only [abs_of_nonneg hν.1] using hν.2
    exact (hmono₁.le_iff_le (hnear₁ ν habs) hc₁).mp (by linarith [hheight₁ ν habs, hν.1])
  have hend₀strict (ν : ℝ) (hν : ν ∈ Ioc (0 : ℝ) η) : 0 < k (0, ν) := by
    have habs : |ν| ≤ η := by simpa only [abs_of_pos hν.1] using hν.2
    exact (hanti₀.lt_iff_gt (hnear₀ ν habs) hc₀).mp (by linarith [hheight₀ ν habs, hν.1])
  have hend₁strict (ν : ℝ) (hν : ν ∈ Ioc (0 : ℝ) η) : k (1, ν) < 1 := by
    have habs : |ν| ≤ η := by simpa only [abs_of_pos hν.1] using hν.2
    exact (hmono₁.lt_iff_lt (hnear₁ ν habs) hc₁).mp (by linarith [hheight₁ ν habs, hν.1])
  have hfiber (ν : ℝ) (hν : ν ∈ Icc (0 : ℝ) η) :
      StrictMonoOn (fun t : ℝ => k (t, ν)) (Icc 0 1) := by
    have habs : |ν| ≤ η := by simpa only [abs_of_nonneg hν.1] using hν.2
    exact hmono ν (habs.trans hηε)
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (ν : ℝ) (hν : ν ∈ Icc (0 : ℝ) η) :
      k (t, ν) ∈ Icc (0 : ℝ) 1 := by
    exact ⟨(hend₀ ν hν).trans ((hfiber ν hν).monotoneOn (by constructor <;> norm_num) ht ht.1),
      ((hfiber ν hν).monotoneOn ht (by constructor <;> norm_num) ht.2).trans (hend₁ ν hν)⟩
  have hinterior (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (ν : ℝ) (hν : ν ∈ Ioc (0 : ℝ) η) :
      k (t, ν) ∈ Ioo (0 : ℝ) 1 := by
    have hν' : ν ∈ Icc (0 : ℝ) η := ⟨hν.1.le, hν.2⟩
    exact ⟨(hend₀strict ν hν).trans_le ((hfiber ν hν').monotoneOn (by constructor <;> norm_num) ht ht.1),
      ((hfiber ν hν').monotoneOn ht (by constructor <;> norm_num) ht.2).trans_lt (hend₁strict ν hν)⟩
  refine ⟨k, hk, haxis, hmiddle, hoff, η, hη, hηε.trans_lt hεsmall,
    ?_, ?_, ?_, hbound, hinterior, squareRetiming hbound,
    squareRetiming_isClosedEmbedding hk.continuous hbound hfiber, fun _ => rfl,
    fun _ => rfl, ?_⟩
  · intro t ht ν hν
    exact hpositive t ht ν (hν.trans hηε)
  · intro ν hν
    exact hmono ν (hν.trans hηε)
  · intro t ν hν
    exact ⟨fun ht => (hlocal t ν (hν.trans hηε)).1 (ht.trans_le hηε),
      fun ht => (hlocal t ν (hν.trans hηε)).2 (ht.trans_le hηε)⟩
  · intro z hz
    apply Prod.ext
    · apply Subtype.ext
      change k ((z.1 : ℝ), (z.2 : ℝ)) = (z.1 : ℝ)
      rw [hz, haxis]
    · rfl

end Poincare4D.GlobalScalarNormalIntervalControl
