import B2SOriginalModifiedReverseComparison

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

/-- A support visit at negative time is followed by permanent backward
departure, uniformly bounded by the original compact residence bound. -/
theorem modified_reverse_departure_after_support_hit (hK : IsCompact K) (hO : IsOpen O) (hOK : O ⊆ K)
    (hnr : OriginalNoReturn C K O) (hL : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {γ : ℝ → W U}, IsMIntegralCurve γ (toNativeField A.field) →
      ∀ t₀, γ (-t₀) ∈ A.changeSupport →
      ∃ s ∈ Ioc t₀ (t₀+B), γ (-s) ∈ O ∧ ∀ t, s ≤ t → γ (-t) ∉ A.changeSupport := by
  obtain ⟨B,hB,hExit⟩ := A.modified_reverse_compact_exit_bound hK hL
  refine ⟨B,hB,?_⟩
  intro γ hγ t₀ ht₀
  let δ : ℝ → W U := fun t => γ (-t)
  have hδ : Continuous δ := hγ.continuous.comp continuous_neg
  obtain ⟨t₁,ht₁,ht₁K⟩ := hExit hγ t₀ (hOK (A.support_in ht₀))
  have ht₁J : δ t₁ ∉ A.changeSupport := fun h => ht₁K (hOK (A.support_in h))
  have hJ : IsClosed A.changeSupport := A.relative_support.1.isClosed
  let I := Icc t₀ t₁ ∩ δ ⁻¹' A.changeSupport
  have hI : IsClosed I := isClosed_Icc.inter (hJ.preimage hδ)
  have hIne : I.Nonempty := ⟨t₀,⟨le_rfl,ht₁.1.le⟩,ht₀⟩
  have hIbd : BddAbove I := ⟨t₁,fun t ht => ht.1.2⟩
  let u := sSup I
  have huI : u ∈ I := hI.csSup_mem hIne hIbd
  have hut : u < t₁ := lt_of_le_of_ne huI.1.2 (fun h => ht₁J (h ▸ huI.2))
  have havoid₁ (t : ℝ) (ht : u < t) (ht' : t ≤ t₁) : δ t ∉ A.changeSupport := by
    intro hj
    exact ht.not_ge (le_csSup hIbd ⟨⟨huI.1.1.trans ht.le,ht'⟩,hj⟩)
  have hpre : δ ⁻¹' O ∈ 𝓝[>] u :=
    nhdsWithin_le_nhds ((hO.preimage hδ).mem_nhds (A.support_in huI.2))
  obtain ⟨s,hsO,hsI⟩ := Filter.nonempty_of_mem (inter_mem hpre (Ioo_mem_nhdsGT hut))
  have hs : s ∈ Ioc t₀ (t₀+B) := ⟨huI.1.1.trans_lt hsI.1,hsI.2.le.trans ht₁.2⟩
  refine ⟨s,hs,hsO,?_⟩
  intro t hst htJ
  have ht₁t : t₁ < t := lt_of_not_ge (fun h => havoid₁ _ (hsI.1.trans_le hst) h htJ)
  let J := Icc t₁ t ∩ δ ⁻¹' A.changeSupport
  have hJc : IsClosed J := isClosed_Icc.inter (hJ.preimage hδ)
  have hJne : J.Nonempty := ⟨t,⟨ht₁t.le,le_rfl⟩,htJ⟩
  have hJbd : BddBelow J := ⟨t₁,fun v hv => hv.1.1⟩
  let v := sInf J
  have hvJ : v ∈ J := hJc.csInf_mem hJne hJbd
  have hav : ∀ r ∈ Ico s v, δ r ∉ A.changeSupport := by
    intro r hr hrJ
    rcases le_or_gt r t₁ with hr₁ | hr₁
    · exact havoid₁ r (hsI.1.trans_le hr.1) hr₁ hrJ
    · have hrv : v ≤ r := csInf_le hJbd ⟨⟨hr₁.le,hr.2.le.trans hvJ.1.2⟩,hrJ⟩
      exact hr.2.not_ge hrv
  have he := A.modified_reverse_eq_old_through_avoidance hγ hav
  have he₁ := he t₁ ⟨hsI.2.le,hvJ.1.1⟩
  have hev := he v ⟨hsI.2.le.trans hvJ.1.1,le_rfl⟩
  have hnr' := original_noReturn_negative_time hnr (x:=δ s) hsO
    (sub_nonneg.2 hsI.2.le) (sub_le_sub_right hvJ.1.1 s)
    (by
      change C.flow.flow (-(t₁-s)) (γ (-s)) ∉ K
      rwa [← he₁])
  exact hnr' (hev ▸ A.support_in hvJ.2)

end OriginalSupportedAscentField

private theorem growth_on_Icc {f r : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t, HasDerivAt f (r t) t) (hlower : ∀ t ∈ Icc a b, d ≤ r t) :
    d * (b-a) ≤ f b-f a := by
  have hcont : ContinuousOn f (Icc a b) := fun t _ => (hderiv t).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) :=
    fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
  have hrate : ∀ t ∈ interior (Icc a b), d ≤ deriv f t := by
    intro t ht
    rw [(hderiv t).deriv]
    exact hlower t (interior_subset ht)
  exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont hdiff hrate a
    (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab

omit [T2Space P] in
/-- The original field carries any backwards segment that avoids the
critical support to the upper height within one uniform duration. -/
theorem old_flow_passes_upper_of_avoids (C : NativePair S)
    {J : Set (W U)} (hcrit : ∀ p ∈ ({C.p,C.q} : Finset (W U)), p ∈ interior J) :
    ∃ B : ℝ, 0 < B ∧ ∀ {x : W U}, S.f x ∈ Icc C.a C.b →
      (∀ t ∈ Icc 0 B, C.flow.flow (-t) x ∉ J) →
      ∃ t ∈ Icc 0 B, C.b ≤ S.f (C.flow.flow (-t) x) := by
  let Q := S.f ⁻¹' Icc C.a C.b \ interior J
  have hQ : IsCompact Q := (originalBand_compact C).diff isOpen_interior
  have hf := original_height_smooth_five S
  let r := fun y => -dfV fiveModel S.f C.strip.V y
  have hr : ContinuousOn r Q := (original_rate_continuousOn hf C.strip.smooth.continuous.continuousOn).neg
  have hpos (y : W U) (hy : y ∈ Q) : 0 < r y :=
    neg_pos.mpr (C.strip.neg y hy.1 (fun hm => hy.2 (hcrit y hm)))
  obtain ⟨d,hd,hdr⟩ : ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Q, d ≤ r y := by
    by_cases h : Q.Nonempty
    · obtain ⟨y,hy,hmin⟩ := hQ.exists_isMinOn h hr
      exact ⟨r y,hpos y hy,fun x hx => hmin hx⟩
    · exact ⟨1,one_pos, fun y hy => False.elim (h ⟨y,hy⟩)⟩
  let T := (C.b - C.a + 1)/d
  have hT : 0 < T := by
    apply div_pos _ hd
    linarith [C.window.2.1,C.window.2.2.1,C.window.2.2.2.1]
  refine ⟨T,hT,?_⟩
  intro x hx hav
  by_contra! hn
  have hγ (t : ℝ) (ht : t ∈ Icc 0 T) : C.flow.flow (-t) x ∈ Q := by
    have htA := C.flow.f_flow_antitone hf x (neg_nonpos.2 ht.1)
    change S.f (C.flow.flow 0 x) ≤ S.f (C.flow.flow (-t) x) at htA
    rw [C.flow.flow_zero] at htA
    exact ⟨⟨hx.1.trans htA,(hn _ ht).le⟩,fun hy => hav _ ht (interior_subset hy)⟩
  have hdγ (t : ℝ) : HasDerivAt (fun u => S.f (C.flow.flow (-u) x)) (r (C.flow.flow (-t) x)) t := by
    have h := (C.flow.hasDerivAt_f_flow hf x (-t)).comp t (hasDerivAt_neg' (x:=t))
    simpa only [Function.comp_def,mul_neg_one,r] using h
  have hbound := growth_on_Icc hT.le hdγ (fun t ht => hdr _ (hγ t ht))
  have hTval : d*T = C.b - C.a + 1 := by dsimp [T]; field_simp
  change d * (T - 0) ≤ S.f (C.flow.flow (-T) x) - S.f (C.flow.flow (-0) x) at hbound
  rw [sub_zero,hTval,neg_zero,C.flow.flow_zero] at hbound
  linarith [hn T (right_mem_Icc.2 hT.le),hx.1]

end Poincare4D.B2S
