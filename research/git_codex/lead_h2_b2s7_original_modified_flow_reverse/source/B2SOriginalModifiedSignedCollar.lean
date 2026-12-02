import B2SOriginalModifiedReverseDeparture

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeFlow

private theorem right_below_of_deriv_neg {g : ℝ → ℝ} {c t : ℝ}
    (hc : c < 0) (hd : HasDerivAt g c t) : ∀ᶠ u in 𝓝[>] t, g u < g t := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hd
  have hneg : ∀ᶠ y in 𝓝[>] t, slope g t y < 0 :=
    (tendsto_order.1 (hs.mono_left (nhdsWithin_mono _ (fun y (hy : t < y) => hy.ne')))).2 0 hc
  filter_upwards [hneg,self_mem_nhdsWithin] with y hy hyt
  change t < y at hyt
  rw [slope_def_field] at hy
  by_contra! h
  exact hy.not_ge (div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hyt.le))

private theorem left_above_of_deriv_neg {g : ℝ → ℝ} {c t : ℝ}
    (hc : c < 0) (hd : HasDerivAt g c t) : ∀ᶠ u in 𝓝[<] t, g t < g u := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hd
  have hneg : ∀ᶠ y in 𝓝[<] t, slope g t y < 0 :=
    (tendsto_order.1 (hs.mono_left (nhdsWithin_mono _ (fun y (hy : y < t) => hy.ne)))).2 0 hc
  filter_upwards [hneg,self_mem_nhdsWithin] with y hy hyt
  change y < t at hyt
  rw [slope_def_field] at hy
  by_contra! h
  exact hy.not_ge (div_nonneg_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr hyt.le))

/-- A negative derivative exactly at the level prevents upward crossings
and later contacts once a curve starts at or below it. -/
theorem signed_level_barrier {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ}
    (hder : ∀ t, g t = a → HasDerivAt g (-1) t) (hzero : g 0 ≤ a) :
    (∀ t : ℝ, 0 ≤ t → g t ≤ a) ∧ (∀ t : ℝ, 0 < t → g t < a) := by
  let H : Set ℝ := {t | g t ≤ a}
  have hc : IsClosed H := isClosed_le hg continuous_const
  have hle (t : ℝ) (ht : 0 ≤ t) : g t ≤ a := by
    suffices h : Icc 0 t ⊆ H from h (right_mem_Icc.2 ht)
    refine Icc_subset_of_isClosed_of_step hc hzero (fun u hu hprev => ?_)
    have huA : g u ≤ a := hprev (right_mem_Icc.2 hu.1)
    rcases huA.lt_or_eq with hlt | he
    · have hn : ∀ᶠ v in 𝓝[>] u, g v < a :=
        nhdsWithin_le_nhds (hg.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt))
      filter_upwards [hn] with y hy
      exact hy.le
    · filter_upwards [right_below_of_deriv_neg (by norm_num) (hder u he)] with v hv
      exact hv.le.trans he.le
  refine ⟨hle,?_⟩
  intro t ht
  rcases (hle t ht.le).lt_or_eq with h | h
  · exact h
  · exfalso
    have hn : ∀ᶠ v in 𝓝[<] t, g t < g v := left_above_of_deriv_neg (by norm_num) (hder t h)
    have hi : Ioo 0 t ∈ 𝓝[<] t := Ioo_mem_nhdsLT ht
    obtain ⟨v,hv,hv0⟩ := Filter.nonempty_of_mem (inter_mem hn hi)
    exact (hle v hv0.1.le).not_gt (h ▸ hv)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
variable {K O : Set (W U)} {L : W U → ℝ}

namespace OriginalSupportedAscentField

variable (A : OriginalSupportedAscentField C K O L)

omit [T2Space P] in
theorem modified_height_derivative (A : OriginalSupportedAscentField C K O L)
    {γ : ℝ → W U} (hγ : IsMIntegralCurve γ (toNativeField A.field)) (t : ℝ) :
    HasDerivAt (fun u => S.f (γ u)) (dfV fiveModel S.f A.field (γ t)) t :=
  original_integral_curve_rate (integralCurve_five_of_native A.field γ hγ)
    ((original_height_smooth_five S).mdifferentiableAt (by simp))

omit [T2Space P] in
theorem modified_height_derivative_at_end (hOs : O ⊆ S.f ⁻¹' Ioo C.a C.b)
    {γ : ℝ → W U} (hγ : IsMIntegralCurve γ (toNativeField A.field))
    {c t : ℝ} (hc : c = C.a ∨ c = C.b) (ht : S.f (γ t) = c) :
    HasDerivAt (fun u => S.f (γ u)) (-1) t := by
  obtain ⟨w,hw,_,hunit⟩ := A.modified_unit_height_collars hOs
  have hmem : S.f (γ t) ∈ Icc C.a (C.a+w) ∪ Icc (C.b-w) C.b := by
    rw [ht]
    rcases hc with h | h
    · exact Or.inl ⟨h.ge,by rw [h]; linarith⟩
    · exact Or.inr ⟨by rw [h]; linarith,h.le⟩
  have hd := A.modified_height_derivative hγ t
  rwa [(hunit _ hmem).2] at hd

omit [T2Space P] in
theorem modified_strict_forward_below_level (hOs : O ⊆ S.f ⁻¹' Ioo C.a C.b)
    {γ : ℝ → W U} (hγ : IsMIntegralCurve γ (toNativeField A.field))
    {c : ℝ} (hc : c = C.a ∨ c = C.b) (h0 : S.f (γ 0) ≤ c) :
    (∀ t : ℝ, 0 ≤ t → S.f (γ t) ≤ c) ∧ (∀ t : ℝ, 0 < t → S.f (γ t) < c) :=
  signed_level_barrier (S.smooth.continuous.comp hγ.continuous)
    (fun _ => A.modified_height_derivative_at_end hOs hγ hc) h0

omit [T2Space P] in
theorem modified_strict_backward_above_level (hOs : O ⊆ S.f ⁻¹' Ioo C.a C.b)
    {γ : ℝ → W U} (hγ : IsMIntegralCurve γ (toNativeField A.field))
    {c : ℝ} (hc : c = C.a ∨ c = C.b) (h0 : c ≤ S.f (γ 0)) :
    (∀ t : ℝ, 0 ≤ t → c ≤ S.f (γ (-t))) ∧ (∀ t : ℝ, 0 < t → c < S.f (γ (-t))) := by
  let g : ℝ → ℝ := fun u => -S.f (γ (-u))
  have hg : Continuous g := (S.smooth.continuous.comp (hγ.continuous.comp continuous_neg)).neg
  have hder (u : ℝ) (hu : g u = -c) : HasDerivAt g (-1) u := by
    have h := (A.modified_height_derivative_at_end hOs hγ hc
      (show S.f (γ (-u)) = c from neg_injective hu)).comp u (hasDerivAt_neg' (x:=u))
    have h' := h.neg
    change HasDerivAt g (-((-1 : ℝ) * (-1))) u at h'
    simpa only [neg_mul_neg,mul_one] using h'
  have hg0 : g 0 ≤ -c := by simpa only [g,neg_zero] using neg_le_neg h0
  obtain ⟨ha,hb⟩ := signed_level_barrier hg hder hg0
  exact ⟨fun t ht => neg_le_neg_iff.mp (ha t ht),fun t ht => neg_lt_neg_iff.mp (hb t ht)⟩

omit [T2Space P] in
/-- Exact affine old height on any time interval staying in either
literal unit collar of the same modified field. -/
theorem modified_height_affine_on_collar (hOs : O ⊆ S.f ⁻¹' Ioo C.a C.b) :
    ∃ w : ℝ, 0 < w ∧ 2*w < C.b-C.a ∧
      ∀ {γ : ℝ → W U}, IsMIntegralCurve γ (toNativeField A.field) →
      ∀ {s t : ℝ}, s ≤ t →
        (∀ u ∈ Icc s t, S.f (γ u) ∈ Icc C.a (C.a+w) ∪ Icc (C.b-w) C.b) →
        S.f (γ t) = S.f (γ s) - (t-s) := by
  obtain ⟨w,hw,hw2,hunit⟩ := A.modified_unit_height_collars hOs
  refine ⟨w,hw,hw2,?_⟩
  intro γ hγ s t hst hstay
  rcases hst.eq_or_lt with h | h
  · rw [h,sub_self,sub_zero]
  let g : ℝ → ℝ := fun u => S.f (γ u) + u
  have hD (u : ℝ) (hu : u ∈ Icc s t) : HasDerivAt g 0 u := by
    have hd := A.modified_height_derivative hγ u
    rw [(hunit _ (hstay _ hu)).2] at hd
    have h' := hd.add (hasDerivAt_id u)
    change HasDerivAt g ((-1 : ℝ)+1) u at h'
    simpa only [neg_add_cancel] using h'
  have hdiff : DifferentiableOn ℝ g (Icc s t) := fun u hu =>
    (hD u hu).differentiableAt.differentiableWithinAt
  have hzero (u : ℝ) (hu : u ∈ Icc s t) : fderivWithin ℝ g (Icc s t) u = 0 := by
    have hd := (hD u hu).hasFDerivAt.hasFDerivWithinAt (s := Icc s t)
    rw [hd.fderivWithin (uniqueDiffOn_Icc h u hu)]
    simp
  have he := (convex_Icc s t).is_const_of_fderivWithin_eq_zero hdiff hzero
    (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le)
  change S.f (γ s) + s = S.f (γ t) + t at he
  linarith

end OriginalSupportedAscentField
end Poincare4D.B2S
