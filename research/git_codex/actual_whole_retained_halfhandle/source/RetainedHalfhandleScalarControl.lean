import WholeHalfHandleParameters

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualWholeRetainedHalfhandle
open ActualWholeCalibratedHalfhandle

/-- Endpoint and middle control of the same scalar already chosen by the
whole-halfhandle producer. The inward interval is uniform on all three pieces. -/
structure RetainedHalfhandleScalarControl {h : ℝ → ℝ} {w d r : ℝ}
    (Q : WholeHalfHandleParameters h w d r) where
  end_width : ℝ
  end_width_pos : 0 < end_width
  end_width_small : end_width < 1 / 4
  end_width_lt_control : end_width < Q.control_width
  end_width_lt_readout : end_width < d
  normal_width : ℝ
  normal_width_pos : 0 < normal_width
  normal_width_le : normal_width ≤ Q.width
  normal_width_lt_control : normal_width < Q.control_width
  initial_window : ∀ t ∈ Icc (0 : ℝ) end_width,
    ∀ ν ∈ Icc (0 : ℝ) normal_width, |Q.scalar (t, ν)| < d
  initial_height : ∀ t ∈ Icc (0 : ℝ) end_width,
    ∀ ν ∈ Icc (0 : ℝ) normal_width, h (Q.scalar (t, ν)) + ν = h t
  terminal_window : ∀ t ∈ Icc (1 - end_width) (1 : ℝ),
    ∀ ν ∈ Icc (0 : ℝ) normal_width, |Q.scalar (t, ν) - 1| < d
  terminal_height : ∀ t ∈ Icc (1 - end_width) (1 : ℝ),
    ∀ ν ∈ Icc (0 : ℝ) normal_width, h (Q.scalar (t, ν)) + ν = h t
  middle_interval : ∀ t ∈ Icc end_width (1 - end_width),
    ∀ ν ∈ Icc (0 : ℝ) normal_width,
      Q.scalar (t, ν) ∈ Icc (end_width / 2) (1 - end_width / 2)
  initial_antitone : StrictAntiOn h (Icc (0 : ℝ) end_width)
  terminal_monotone : StrictMonoOn h (Icc (1 - end_width) (1 : ℝ))

/-- Original signed endpoint derivatives and continuity of the actual scalar
give the uniform endpoint windows and separated middle interval. -/
theorem exists_retained_halfhandle_scalar_control
    {h : ℝ → ℝ} {w d r : ℝ} (Q : WholeHalfHandleParameters h w d r)
    (hh : ContDiff ℝ ∞ h) (hd0 : deriv h 0 < 0) (hd1 : 0 < deriv h 1)
    (hd : 0 < d) : Nonempty (RetainedHalfhandleScalarControl Q) := by
  obtain ⟨d0, d1, hd0pos, hd1pos, hanti, hmono⟩ :=
    ActualCollaredRetainedHalfspace.exists_endpoint_monotone_widths
      (hh.of_le (by norm_num)) hd0 hd1
  let D : ℝ := min d (min Q.control_width (min d0 d1))
  have hD : 0 < D := lt_min hd (lt_min Q.control_width_pos (lt_min hd0pos hd1pos))
  have hDd : D ≤ d := min_le_left _ _
  have hDη : D ≤ Q.control_width := (min_le_right _ _).trans (min_le_left _ _)
  have hDd0 : D ≤ d0 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hDd1 : D ≤ d1 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  let δ : ℝ := min (1 / 8) (D / 8)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδsmall : δ < 1 / 4 := by
    have h := (min_le_left (1 / 8 : ℝ) (D / 8))
    change δ ≤ 1 / 8 at h
    linarith
  have hδD : δ < D := by
    have h := (min_le_right (1 / 8 : ℝ) (D / 8))
    change δ ≤ D / 8 at h
    linarith
  have hδd : δ < d := hδD.trans_le hDd
  have hδη : δ < Q.control_width := hδD.trans_le hDη
  have hδd0 : δ < d0 := hδD.trans_le hDd0
  have hδd1 : δ < d1 := hδD.trans_le hDd1
  have hδ01 : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.le, by linarith⟩
  have h1δ01 : 1 - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hcont0 : Continuous (fun ν : ℝ => Q.scalar (δ, ν)) :=
    Q.scalar_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hcont1 : Continuous (fun ν : ℝ => Q.scalar (1 - δ, ν)) :=
    Q.scalar_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hn0 : (fun ν : ℝ => Q.scalar (δ, ν)) ⁻¹' Ioo (δ / 2) d ∈ 𝓝 (0 : ℝ) :=
    hcont0.continuousAt.preimage_mem_nhds (by
      simpa only [Q.scalar_axis] using isOpen_Ioo.mem_nhds
        (show δ ∈ Ioo (δ / 2) d from ⟨by linarith, hδd⟩))
  have hn1 : (fun ν : ℝ => Q.scalar (1 - δ, ν)) ⁻¹'
      Ioo (1 - d) (1 - δ / 2) ∈ 𝓝 (0 : ℝ) :=
    hcont1.continuousAt.preimage_mem_nhds (by
      simpa only [Q.scalar_axis] using isOpen_Ioo.mem_nhds
        (show 1 - δ ∈ Ioo (1 - d) (1 - δ / 2) from
          ⟨by linarith, by linarith⟩))
  obtain ⟨b0, hb0, hball0⟩ := Metric.mem_nhds_iff.mp hn0
  obtain ⟨b1, hb1, hball1⟩ := Metric.mem_nhds_iff.mp hn1
  let b : ℝ := min Q.width (min (Q.control_width / 2) (min (b0 / 2) (b1 / 2)))
  have hb : 0 < b := lt_min Q.width_pos
    (lt_min (half_pos Q.control_width_pos) (lt_min (half_pos hb0) (half_pos hb1)))
  have hbQ : b ≤ Q.width := min_le_left _ _
  have hbη : b < Q.control_width :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
      (half_lt_self Q.control_width_pos)
  have hbb0 : b < b0 :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans_lt
      (half_lt_self hb0)
  have hbb1 : b < b1 :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
      (half_lt_self hb1)
  have hνwhole {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) b) : ν ∈ Icc (0 : ℝ) Q.control_width :=
    ⟨hν.1, hν.2.trans hbη.le⟩
  have hνabs {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) b) : |ν| ≤ Q.control_width := by
    rw [abs_of_nonneg hν.1]
    exact (hνwhole hν).2
  have hnear0 {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) b) :
      Q.scalar (δ, ν) ∈ Ioo (δ / 2) d := by
    apply hball0
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hν.1] using
      hν.2.trans_lt hbb0
  have hnear1 {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) b) :
      Q.scalar (1 - δ, ν) ∈ Ioo (1 - d) (1 - δ / 2) := by
    apply hball1
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hν.1] using
      hν.2.trans_lt hbb1
  have hanti' : StrictAntiOn h (Icc (0 : ℝ) δ) := by
    apply hanti.mono
    intro t ht
    exact ⟨by linarith [ht.1], ht.2.trans_lt hδd0⟩
  have hmono' : StrictMonoOn h (Icc (1 - δ) (1 : ℝ)) := by
    apply hmono.mono
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨{
    end_width := δ
    end_width_pos := hδ
    end_width_small := hδsmall
    end_width_lt_control := hδη
    end_width_lt_readout := hδd
    normal_width := b
    normal_width_pos := hb
    normal_width_le := hbQ
    normal_width_lt_control := hbη
    initial_window := ?_
    initial_height := ?_
    terminal_window := ?_
    terminal_height := ?_
    middle_interval := ?_
    initial_antitone := hanti'
    terminal_monotone := hmono' }⟩
  · intro t ht ν hν
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have hnonneg := (Q.scalar_interval t ht01 ν (hνwhole hν)).1
    have hle := (Q.scalar_monotone ν (hνabs hν)).monotoneOn ht01 hδ01 ht.2
    rw [abs_of_nonneg hnonneg]
    exact hle.trans_lt (hnear0 hν).2
  · intro t ht ν hν
    apply (Q.scalar_local t ν (hνabs hν)).1
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans_lt hδη
  · intro t ht ν hν
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have hleone := (Q.scalar_interval t ht01 ν (hνwhole hν)).2
    have hge := (Q.scalar_monotone ν (hνabs hν)).monotoneOn h1δ01 ht01 ht.1
    rw [abs_of_nonpos (sub_nonpos.mpr hleone)]
    linarith [(hnear1 hν).1]
  · intro t ht ν hν
    apply (Q.scalar_local t ν (hνabs hν)).2
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith [ht.1]
  · intro t ht ν hν
    have ht01 : t ∈ Icc (0 : ℝ) 1 :=
      ⟨hδ.le.trans ht.1, ht.2.trans (by linarith)⟩
    exact ⟨(hnear0 hν).1.le.trans
      ((Q.scalar_monotone ν (hνabs hν)).monotoneOn hδ01 ht01 ht.1),
      ((Q.scalar_monotone ν (hνabs hν)).monotoneOn ht01 h1δ01 ht.2).trans
        (hnear1 hν).2.le⟩

end Poincare4D.ActualWholeRetainedHalfhandle
