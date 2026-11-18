import B2SOriginalModifiedFlowComparison

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeFlow

private theorem growth_on_Icc {f r : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t, HasDerivAt f (r t) t) (hlower : ∀ t ∈ Icc a b, d ≤ r t) :
    d * (b - a) ≤ f b - f a := by
  have hcont : ContinuousOn f (Icc a b) := fun t _ => (hderiv t).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) :=
    fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
  have hrate : ∀ t ∈ interior (Icc a b), d ≤ deriv f t := by
    intro t ht
    rw [(hderiv t).deriv]
    exact hlower t (interior_subset ht)
  exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont hdiff hrate a
    (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
variable {K O : Set (W U)} {L : W U → ℝ}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem original_integral_curve_rate
    {V : (x : W U) → TangentSpace fiveModel x} {γ : ℝ → W U}
    (hγ : IsMIntegralCurve γ V) {f : W U → ℝ} {t : ℝ}
    (hf : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) f (γ t)) :
    HasDerivAt (fun u => f (γ u)) (dfV fiveModel f V (γ t)) t := by
  have h := hasMFDerivAt_iff_hasFDerivAt.mp (hf.hasMFDerivAt.comp t (hγ t))
  rw [hasDerivAt_iff_hasFDerivAt]
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro r
  change ℝ at r
  change mfderiv fiveModel 𝓘(ℝ,ℝ) f (γ t) ((r : ℝ) • V (γ t)) =
    r • dfV fiveModel f V (γ t)
  rw [map_smul]
  rfl

namespace OriginalSupportedAscentField

variable (A : OriginalSupportedAscentField C K O L)

omit [T2Space P] in
/-- One quantitative residence-time bound for the actual modified field on
the compact Lyapunov domain, uniform in the curve and its entering time. -/
theorem modified_compact_exit_bound (hK : IsCompact K)
    (hL : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L) :
    ∃ B : ℝ, 0 < B ∧ ∀ {γ : ℝ → W U}, IsMIntegralCurve γ (toNativeField A.field) →
      ∀ s : ℝ, γ s ∈ K → ∃ t ∈ Ioc s (s + B), γ t ∉ K := by
  obtain ⟨m,hm⟩ := hK.exists_bound_of_continuousOn hL.continuous.continuousOn
  obtain ⟨d,hd,hdl⟩ := A.uniform_rate
  let M := max m 0
  let T := (2 * M + 1) / d
  have hT : 0 < T := by dsimp [T,M]; positivity
  refine ⟨T,hT, ?_⟩
  intro γ hγ s hs
  by_contra! hn
  have hn' (t : ℝ) (ht : t ∈ Icc s (s + T)) : γ t ∈ K := by
    rcases ht.1.eq_or_lt with he | he
    · exact he ▸ hs
    · exact hn t ⟨he,ht.2⟩
  have hL5 := (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
    (I := nativeModel) fiveCoordinates).mpr hL
  have hγ5 := integralCurve_five_of_native A.field γ hγ
  have hdγ (t : ℝ) : HasDerivAt (fun u => L (γ u)) (dfV fiveModel L A.field (γ t)) t :=
    original_integral_curve_rate hγ5 (hL5.mdifferentiableAt (by simp))
  have hbound := growth_on_Icc (show s ≤ s + T by linarith)
    hdγ (fun t ht => hdl _ (hn' t ht))
  have hStart : -M ≤ L (γ s) := by
    have hb := hm _ hs
    rw [Real.norm_eq_abs] at hb
    linarith [(abs_le.mp hb).1, le_max_left m (0 : ℝ)]
  have hEnd : L (γ (s+T)) ≤ M := by
    have hb := hm _ (hn' _ (right_mem_Icc.2 (by linarith)))
    rw [Real.norm_eq_abs] at hb
    exact (abs_le.mp hb).2.trans (le_max_left _ _)
  have hTval : d * T = 2 * M + 1 := by dsimp [T]; field_simp
  rw [add_sub_cancel_left,hTval] at hbound
  linarith

end OriginalSupportedAscentField

omit [T2Space P] in
/-- The exact old flow has a uniform finite-time lower-level bound on
trajectories that avoid a closed set containing the two critical points
in its interior. -/
theorem old_flow_passes_lower_of_avoids (C : NativePair S)
    {J : Set (W U)} (hcrit : ∀ p ∈ ({C.p,C.q} : Finset (W U)), p ∈ interior J) :
    ∃ B : ℝ, 0 < B ∧ ∀ {x : W U}, S.f x ∈ Icc C.a C.b →
      (∀ t ∈ Icc 0 B, C.flow.flow t x ∉ J) →
      ∃ t ∈ Icc 0 B, S.f (C.flow.flow t x) ≤ C.a := by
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
  have hγ (t : ℝ) (ht : t ∈ Icc 0 T) : C.flow.flow t x ∈ Q := by
    have htB := C.flow.f_flow_antitone hf x ht.1
    change S.f (C.flow.flow t x) ≤ S.f (C.flow.flow 0 x) at htB
    rw [C.flow.flow_zero] at htB
    exact ⟨⟨(hn _ ht).le,htB.trans hx.2⟩,fun hy => hav _ ht (interior_subset hy)⟩
  have hdγ (t : ℝ) : HasDerivAt (fun u => -S.f (C.flow.flow u x)) (r (C.flow.flow t x)) t :=
    (C.flow.hasDerivAt_f_flow hf x t).neg
  have hbound := growth_on_Icc hT.le hdγ (fun t ht => hdr _ (hγ t ht))
  have hTval : d*T = C.b - C.a + 1 := by dsimp [T]; field_simp
  change d * (T - 0) ≤ -S.f (C.flow.flow T x) - (-S.f (C.flow.flow 0 x)) at hbound
  rw [sub_zero,hTval,C.flow.flow_zero] at hbound
  linarith [hn T (right_mem_Icc.2 hT.le),hx.2]

end Poincare4D.B2S
