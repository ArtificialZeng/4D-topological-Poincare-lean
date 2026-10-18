import SuspensionTimeTracking

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric
open scoped Topology
namespace Poincare4D.NativeSuspensionFlow

/-- A scalar path with zero velocity in a genuine neighborhood of zero
cannot enter or leave zero during a closed time interval. This supplies the
comparison-family sign argument, including the interval endpoints. -/
theorem scalar_zero_of_band_derivative
    {f:ℝ→ℝ} (hf:Differentiable ℝ f) {L a b:ℝ} (hL:0<L)
    (hd:∀t∈Icc a b,|f t|≤L→deriv f t=0)
    {t₀:ℝ} (ht₀:t₀∈Icc a b) (hz:f t₀=0) : ∀t∈Icc a b,f t=0 := by
  let A : Set (Icc a b) := {t|f t.val=0}
  have hclosed : IsClosed A := isClosed_eq (hf.continuous.comp continuous_subtype_val) continuous_const
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hft : f t.val=0 := ht
    have hn : ∀ᶠu in 𝓝 t.val,|f u|<L := (hf.continuous.abs.continuousAt).eventually
      (isOpen_Iio.mem_nhds (by change |f t.val|<L; rw [hft,abs_zero]; exact hL))
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hn
    have hnear : ∀ᶠu:Icc a b in 𝓝 t,u.val∈ball t.val r :=
      continuous_subtype_val.continuousAt.eventually (ball_mem_nhds t.val hr)
    filter_upwards [hnear] with u hu
    let K : Set ℝ := Icc a b ∩ ball t.val r
    have hK : Convex ℝ K := (convex_Icc a b).inter (convex_ball t.val r)
    have hD : ∀v∈K,HasFDerivWithinAt f (0:ℝ→L[ℝ]ℝ) K v := by
      intro v hv
      have hvd := (hf v).hasDerivAt.congr_deriv (hd v hv.1 (hball hv.2).le)
      simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hvd.hasFDerivAt.hasFDerivWithinAt (s:=K)
    have he := hK.norm_image_sub_le_of_norm_hasFDerivWithin_le hD
      (fun v _=>by simp : ∀v∈K,‖(0:ℝ→L[ℝ]ℝ)‖≤(0:ℝ))
      ⟨t.property,mem_ball_self hr⟩ ⟨u.property,hu⟩
    have he' : f u.val=f t.val := by simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using he
    exact he'.trans hft
  let : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have he : A=univ := (show IsClopen A from ⟨hclosed,hopen⟩).eq_univ ⟨⟨t₀,ht₀⟩,hz⟩
  intro t ht
  have hm : (⟨t,ht⟩:Icc a b)∈A := he.symm ▸ mem_univ _
  exact hm

/-- The sign at the endpoints is preserved by the actual zero-rate band;
no confinement of the scalar path to that band is required. -/
theorem scalar_sublevel_iff_of_band_derivative
    {f:ℝ→ℝ} (hf:Differentiable ℝ f) {L:ℝ} (hL:0<L)
    (hd:∀t∈Icc (0:ℝ) 1,|f t|≤L→deriv f t=0) : f 0≤0 ↔ f 1≤0 := by
  have hzero (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (hz:f t=0) := scalar_zero_of_band_derivative hf hL hd ht hz
  constructor
  · intro h0
    by_contra hn
    have h1:0<f 1 := lt_of_not_ge hn
    obtain ⟨t,ht,hz⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1)
      hf.continuous.continuousOn ⟨h0,h1.le⟩
    exact (ne_of_gt h1) (hzero t ht hz 1 (by norm_num))
  · intro h1
    by_contra hn
    have h0:0<f 0 := lt_of_not_ge hn
    obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1)
      hf.continuous.continuousOn ⟨h1,h0.le⟩
    exact (ne_of_gt h0) (hzero t ht hz 0 (by norm_num))
end Poincare4D.NativeSuspensionFlow
