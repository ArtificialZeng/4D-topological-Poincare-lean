import GlobalScalarNormalIntervalControl
import ActualHeightCompensatedFoot

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualWholeCalibratedHalfhandle
open RegularEmbeddedArcTube ActualHeightCompensatedFoot
  GlobalScalarNormalIntervalControl

/-- The original complete closed normal tube, with a separate inward clock. -/
abbrev WholeHalfHandleDomain (r : ℝ) := ClosedArcTubeDomain r × unitInterval

/-- Parameters produced from the actual global scalar splice and a positive
native collar width. The old transverse label is unchanged. -/
structure WholeHalfHandleParameters (h : ℝ → ℝ) (w d r : ℝ) where
  width : ℝ
  width_pos : 0 < width
  width_le_collar : width ≤ w / 2
  width_small : width < 1 / 2
  control_width : ℝ
  control_width_pos : 0 < control_width
  width_le_control_half : width ≤ control_width / 2
  scalar : (ℝ × ℝ) → ℝ
  scalar_smooth : ContDiff ℝ ∞ scalar
  scalar_axis : ∀ t, scalar (t, 0) = t
  scalar_middle : ∀ t ν, (1 : ℝ) / 4 ≤ t → t ≤ (3 : ℝ) / 4 → scalar (t, ν) = t
  scalar_off : ∀ t ν, (1 : ℝ) / 4 ≤ |t| → (1 : ℝ) / 4 ≤ |t - 1| → scalar (t, ν) = t
  scalar_positive : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ν, |ν| ≤ control_width →
    0 < fderiv ℝ scalar (t, ν) (1, 0)
  scalar_monotone : ∀ ν, |ν| ≤ control_width →
    StrictMonoOn (fun t : ℝ => scalar (t, ν)) (Icc 0 1)
  scalar_local : ∀ t ν, |ν| ≤ control_width →
    (|t| < control_width → h (scalar (t, ν)) + ν = h t) ∧
    (|t - 1| < control_width → h (scalar (t, ν)) + ν = h t)
  scalar_interval : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (0 : ℝ) control_width,
    scalar (t, ν) ∈ Icc (0 : ℝ) 1
  scalar_interior : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Ioc (0 : ℝ) control_width,
    scalar (t, ν) ∈ Ioo (0 : ℝ) 1
  map : WholeHalfHandleDomain r → ClosedArcTubeDomain r × unitInterval
  closed_embedding : IsClosedEmbedding map
  scalar_formula : ∀ q, ((map q).1.1 : ℝ) =
    scalar ((q.1.1 : ℝ), width * (q.2 : ℝ))
  normal : ∀ q, (map q).1.2 = q.1.2
  native_normal : ∀ q, ((map q).2 : ℝ) = (width / w) * (q.2 : ℝ)
  axis : ∀ z : ClosedArcTubeDomain r, map (z, 0) = (z, 0)
  endpoint_height : ∀ c : ℝ, c = 0 ∨ c = 1 → ∀ s : unitInterval,
    h (scalar (c, width * (s : ℝ))) + width * (s : ℝ) = h c
  endpoint_window : ∀ c : ℝ, c = 0 ∨ c = 1 → ∀ s : unitInterval,
    |scalar (c, width * (s : ℝ)) - c| < d

/-- Produce the entire closed five-dimensional parameter map from the original
signed endpoint derivatives, with one common positive inward width. -/
theorem exists_whole_halfhandle_parameters {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hd0 : deriv h 0 < 0) (hd1 : 0 < deriv h 1)
    (w : ℝ) (hw : 0 < w) (d : ℝ) (hd : 0 < d) (r : ℝ) :
    Nonempty (WholeHalfHandleParameters h w d r) := by
  obtain ⟨k, hk, haxis, hmiddle, hoff, η, hη, _hηsmall,
    hpositive, hmono, hlocal, hbound, hinterior, _hsquare⟩ :=
    exists_global_scalar_normal_interval_control hh hd0 hd1
  have hk0 : Continuous (fun ν : ℝ => k (0, ν)) :=
    hk.continuous.comp (continuous_const.prodMk continuous_id)
  have hk1 : Continuous (fun ν : ℝ => k (1, ν)) :=
    hk.continuous.comp (continuous_const.prodMk continuous_id)
  have hn0 : (fun ν : ℝ => k (0, ν)) ⁻¹' Ioo (-d) d ∈ 𝓝 (0 : ℝ) :=
    hk0.continuousAt.preimage_mem_nhds
      (by simpa only [haxis] using isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-d) d by
        constructor <;> linarith))
  have hn1 : (fun ν : ℝ => k (1, ν)) ⁻¹' Ioo (1 - d) (1 + d) ∈ 𝓝 (0 : ℝ) :=
    hk1.continuousAt.preimage_mem_nhds
      (by simpa only [haxis] using isOpen_Ioo.mem_nhds (show (1 : ℝ) ∈ Ioo (1 - d) (1 + d) by
        constructor <;> linarith))
  obtain ⟨r0, hr0, hball0⟩ := Metric.mem_nhds_iff.mp hn0
  obtain ⟨r1, hr1, hball1⟩ := Metric.mem_nhds_iff.mp hn1
  let δ : ℝ := min η (min r0 r1)
  have hδ : 0 < δ := lt_min hη (lt_min hr0 hr1)
  have hδη : δ ≤ η := min_le_left _ _
  have hδ0 : δ ≤ r0 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ r1 := (min_le_right _ _).trans (min_le_right _ _)
  let ε : ℝ := min (w / 2) (min (1 / 4) (δ / 2))
  have hε : 0 < ε := lt_min (half_pos hw) (lt_min (by norm_num) (half_pos hδ))
  have hεw : ε ≤ w / 2 := min_le_left _ _
  have hεquarter : ε ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεδhalf : ε ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hεδ : ε < δ := hεδhalf.trans_lt (half_lt_self hδ)
  have hεηhalf : ε ≤ η / 2 := by linarith
  have hνε (s : unitInterval) : ε * (s : ℝ) ∈ Icc (0 : ℝ) η := by
    constructor
    · exact mul_nonneg hε.le s.property.1
    · have hs : ε * (s : ℝ) ≤ ε := by nlinarith [s.property.2]
      exact hs.trans (hεδ.le.trans hδη)
  have hνabs (s : unitInterval) : |ε * (s : ℝ)| ≤ η := by
    rw [abs_of_nonneg (hνε s).1]
    exact (hνε s).2
  have hν0 (s : unitInterval) : |ε * (s : ℝ)| < r0 := by
    rw [abs_of_nonneg (hνε s).1]
    have hs : ε * (s : ℝ) ≤ ε := by nlinarith [s.property.2]
    exact hs.trans_lt (hεδ.trans_le hδ0)
  have hν1 (s : unitInterval) : |ε * (s : ℝ)| < r1 := by
    rw [abs_of_nonneg (hνε s).1]
    have hs : ε * (s : ℝ) ≤ ε := by nlinarith [s.property.2]
    exact hs.trans_lt (hεδ.trans_le hδ1)
  have hclock : 0 < ε / w := div_pos hε hw
  have hclockle : ε / w ≤ 1 := (div_le_one hw).mpr (by linarith)
  let L : WholeHalfHandleDomain r → ClosedArcTubeDomain r × unitInterval := fun q =>
    ((⟨k ((q.1.1 : ℝ), ε * (q.2 : ℝ)),
        hbound _ q.1.1.property _ (hνε q.2)⟩, q.1.2),
      ⟨(ε / w) * (q.2 : ℝ), mul_nonneg hclock.le q.2.property.1,
        (mul_le_mul_of_nonneg_left q.2.property.2 hclock.le).trans
          (by simpa only [mul_one] using hclockle)⟩)
  have hargs : Continuous (fun q : WholeHalfHandleDomain r =>
      ((q.1.1 : ℝ), ε * (q.2 : ℝ))) := by fun_prop
  have hL : Continuous L :=
    (((hk.continuous.comp hargs).subtype_mk _).prodMk
      (continuous_snd.comp continuous_fst)).prodMk
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hiL : Injective L := by
    intro q q' heq
    have hs0 : (ε / w) * (q.2 : ℝ) = (ε / w) * (q'.2 : ℝ) :=
      congrArg (fun z : ClosedArcTubeDomain r × unitInterval => (z.2 : ℝ)) heq
    have hs : q.2 = q'.2 := Subtype.ext (mul_left_cancel₀ hclock.ne' hs0)
    have ht : (q.1.1 : ℝ) = (q'.1.1 : ℝ) := by
      apply (hmono (ε * (q.2 : ℝ)) (hνabs q.2)).injOn q.1.1.property q'.1.1.property
      have he := congrArg (fun z : ClosedArcTubeDomain r × unitInterval => (z.1.1 : ℝ)) heq
      change k ((q.1.1 : ℝ), ε * (q.2 : ℝ)) =
        k ((q'.1.1 : ℝ), ε * (q'.2 : ℝ)) at he
      simpa only [hs] using he
    have hv : q.1.2 = q'.1.2 := by
      have he := congrArg (fun z : ClosedArcTubeDomain r × unitInterval => z.1.2) heq
      change q.1.2 = q'.1.2 at he
      exact he
    exact Prod.ext (Prod.ext (Subtype.ext ht) hv) hs
  refine ⟨{
    width := ε
    width_pos := hε
    width_le_collar := hεw
    width_small := by linarith
    control_width := η
    control_width_pos := hη
    width_le_control_half := hεηhalf
    scalar := k
    scalar_smooth := hk
    scalar_axis := haxis
    scalar_middle := hmiddle
    scalar_off := hoff
    scalar_positive := hpositive
    scalar_monotone := hmono
    scalar_local := hlocal
    scalar_interval := hbound
    scalar_interior := hinterior
    map := L
    closed_embedding := hL.isClosedEmbedding hiL
    scalar_formula := fun _ => rfl
    normal := fun _ => rfl
    native_normal := fun _ => rfl
    axis := ?_
    endpoint_height := ?_
    endpoint_window := ?_ }⟩
  · intro z
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        change k ((z.1 : ℝ), ε * 0) = (z.1 : ℝ)
        rw [mul_zero, haxis]
      · rfl
    · apply Subtype.ext
      exact mul_zero _
  · intro c hc s
    rcases hc with rfl | rfl
    · exact (hlocal 0 (ε * (s : ℝ)) (hνabs s)).1 (by simpa using hη)
    · exact (hlocal 1 (ε * (s : ℝ)) (hνabs s)).2 (by simpa using hη)
  · intro c hc s
    rcases hc with rfl | rfl
    · have hp : k (0, ε * (s : ℝ)) ∈ Ioo (-d) d :=
        hball0 (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hν0 s)
      simpa only [sub_zero] using abs_lt.mpr hp
    · have hp : k (1, ε * (s : ℝ)) ∈ Ioo (1 - d) (1 + d) :=
        hball1 (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hν1 s)
      exact abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩

end Poincare4D.ActualWholeCalibratedHalfhandle
