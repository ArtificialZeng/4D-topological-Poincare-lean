import B2SOriginalModifiedFlowDeparture

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeFlow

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
/-- Both actual old height collars have one uniform positive width and the
modified field agrees with the exact old unit-speed field on them. -/
theorem modified_unit_height_collars (hOs : O ⊆ S.f ⁻¹' Ioo C.a C.b) :
    ∃ w : ℝ, 0 < w ∧ 2 * w < C.b - C.a ∧
      ∀ x, S.f x ∈ Icc C.a (C.a+w) ∪ Icc (C.b-w) C.b →
        x ∉ A.changeSupport ∧ dfV fiveModel S.f A.field x = -1 := by
  let J := A.changeSupport ∪ C.strip.closedSmallBalls
  have hJc : IsCompact J := A.relative_support.1.union
    (isCompact_iUnion fun z => C.strip.isCompact_closedSmallBall z.1 z.2)
  have hJs : J ⊆ S.f ⁻¹' Ioo C.a C.b := by
    refine union_subset (A.support_in.trans hOs) (iUnion_subset fun z => ?_)
    exact (C.strip.closedSmallBall_subset_image_ball z.1 z.2).trans (C.strip.inStrip z.1 z.2)
  let gap : W U → ℝ := fun x => min (S.f x - C.a) (C.b - S.f x)
  have hgap : Continuous gap := (S.smooth.continuous.sub continuous_const).min
    (continuous_const.sub S.smooth.continuous)
  obtain ⟨δ,hδ,hJ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ J, δ ≤ gap x := by
    by_cases he : J.Nonempty
    · obtain ⟨x,hx,hmin⟩ := hJc.exists_isMinOn he hgap.continuousOn
      have hx' := hJs hx
      exact ⟨gap x, lt_min (sub_pos.2 hx'.1) (sub_pos.2 hx'.2),fun y hy => hmin hy⟩
    · exact ⟨1,one_pos, fun x hx => False.elim (he ⟨x,hx⟩)⟩
  let w := min (δ/2) ((C.b-C.a)/4)
  have hab : C.a < C.b := C.window.2.1.trans (C.window.2.2.1.trans C.window.2.2.2.1)
  have hw : 0 < w := lt_min (by positivity) (by linarith)
  have hwδ : w ≤ δ/2 := min_le_left _ _
  have hwB : w ≤ (C.b-C.a)/4 := min_le_right _ _
  refine ⟨w,hw,by linarith,?_⟩
  intro x hx
  have hxJ : x ∉ J := by
    intro hj
    have ha := (hJ x hj).trans (min_le_left (S.f x-C.a) (C.b-S.f x))
    have hb := (hJ x hj).trans (min_le_right (S.f x-C.a) (C.b-S.f x))
    rcases hx with h | h
    · linarith [h.2]
    · linarith [h.1]
  have hxS : x ∉ A.changeSupport := fun h => hxJ (Or.inl h)
  have hxBall : x ∉ C.strip.closedSmallBalls := fun h => hxJ (Or.inr h)
  have hlevel : S.f x ∈ Icc C.a C.b := by
    rcases hx with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨h₁,h₂.trans (by linarith)⟩
    · exact ⟨(show C.a ≤ C.b-w by linarith).trans h₁,h₂⟩
  refine ⟨hxS,?_⟩
  have he : dfV fiveModel S.f A.field x = dfV fiveModel S.f C.strip.V x := by
    simp only [dfV,A.agreement x hxS]
  rw [he]
  exact C.strip.unit x hlevel (fun p hp hm =>
    C.strip.notMem_closedSmallBalls_iff.mp hxBall p hp
      (C.strip.smallBall_subset_closedSmallBall p hp hm))

omit [T2Space P] in
/-- A forward original modified trajectory starting below the upper old
height cannot cross that height. The exact upper collar points inward. -/
theorem modified_height_upper_barrier (hOs : O ⊆ S.f ⁻¹' Ioo C.a C.b)
    {γ : ℝ → W U} (hγ : IsMIntegralCurve γ (toNativeField A.field))
    (hzero : S.f (γ 0) ≤ C.b) :
    ∀ t : ℝ, 0 ≤ t → S.f (γ t) ≤ C.b := by
  obtain ⟨w,hw,_,hunit⟩ := A.modified_unit_height_collars hOs
  let g : ℝ → ℝ := S.f ∘ γ
  let H : Set ℝ := {u | g u ≤ C.b}
  have hg : Continuous g := S.smooth.continuous.comp hγ.continuous
  have hH : IsClosed H := isClosed_le hg continuous_const
  have hγ5 := integralCurve_five_of_native A.field γ hγ
  have hD (u : ℝ) (hu : g u = C.b) : HasDerivAt g (-1) u := by
    have hder := original_integral_curve_rate hγ5
      ((original_height_smooth_five S).mdifferentiableAt (by simp) (x := γ u))
    have hmem : S.f (γ u) ∈ Icc C.a (C.a+w) ∪ Icc (C.b-w) C.b :=
      Or.inr ⟨by change C.b-w ≤ g u; rw [hu]; linarith, by change g u ≤ C.b; rw [hu]⟩
    rw [(hunit (γ u) hmem).2] at hder
    exact hder
  intro t ht
  suffices h : Icc 0 t ⊆ H from h (right_mem_Icc.2 ht)
  refine Icc_subset_of_isClosed_of_step hH hzero (fun u hu hprev => ?_)
  have hub : g u ≤ C.b := hprev (right_mem_Icc.2 hu.1)
  rcases hub.lt_or_eq with hlt | he
  · have hn : ∀ᶠ v in 𝓝[>] u, g v < C.b :=
      nhdsWithin_le_nhds (hg.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt))
    filter_upwards [hn] with y hy
    exact hy.le
  · have hslope := hasDerivAt_iff_tendsto_slope.1 (hD u he)
    have hneg : ∀ᶠ y in 𝓝[>] u, slope g u y < 0 :=
      (tendsto_order.1 (hslope.mono_left (nhdsWithin_mono _ (fun y (hy : u < y) => hy.ne')))).2
        0 (by norm_num)
    filter_upwards [hneg,self_mem_nhdsWithin] with y hy hyu
    change u < y at hyu
    rw [slope_def_field] at hy
    change g y ≤ C.b
    rw [← he]
    by_contra! h
    exact hy.not_ge (div_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hyu.le))

end OriginalSupportedAscentField
end Poincare4D.B2S
