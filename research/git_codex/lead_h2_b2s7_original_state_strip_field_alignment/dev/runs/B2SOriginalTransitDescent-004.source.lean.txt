import B2SOriginalStripAlignment

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap NativeCancelTimeCalculus NativeRelativeCancelScalar
open NativeRelativeCancelTransit DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Topology.GradientLikeStrip

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {c : SourceData fiveModel S.f C.a C.b} (tr : Transit c)

theorem original_calibrated_eq_of_low {x : W U} (hx : S.f x ≤ C.a + c.η₀ / 2) :
    calibrated tr x = S.f x := by
  unfold calibrated
  rw [tr.g_eq_f_of_le hx]
  let e := profileIso C.a C.b c.η₀ c.η₀_pos c.two_η₀_lt
  have h : e (S.f x) = S.f x :=
    (profileIso_apply C.a C.b c.η₀ c.η₀_pos c.two_η₀_lt (S.f x)).trans
      (profile_eq_of_le C.a C.b c.η₀ c.η₀_pos c.two_η₀_lt hx)
  exact (congrArg e.symm h.symm).trans (e.symm_apply_apply _)

theorem original_calibrated_eq_of_high {x : W U} (hx : C.b - c.η₀ / 2 ≤ S.f x) :
    calibrated tr x = S.f x := by
  unfold calibrated
  rw [tr.g_eq_f_of_ge hx]
  let e := profileIso C.a C.b c.η₀ c.η₀_pos c.two_η₀_lt
  have h : e (S.f x) = S.f x :=
    (profileIso_apply C.a C.b c.η₀ c.η₀_pos c.two_η₀_lt (S.f x)).trans
      (profile_eq_of_ge C.a C.b c.η₀ c.η₀_pos c.two_η₀_lt hx)
  exact (congrArg e.symm h.symm).trans (e.symm_apply_apply _)

theorem original_calibrated_germ_of_off_band {x : W U} (hx : S.f x ∉ Ioo C.a C.b) :
    calibrated tr =ᶠ[𝓝 x] S.f := by
  by_cases h : S.f x ≤ C.a
  · have hx' : S.f x < C.a + c.η₀ / 2 := by linarith [c.η₀_pos]
    filter_upwards [(isOpen_Iio.preimage S.smooth.continuous).mem_nhds hx'] with y hy
    exact original_calibrated_eq_of_low tr (le_of_lt hy)
  · have hx' : C.b - c.η₀ / 2 < S.f x := by
      have hb : C.b ≤ S.f x := le_of_not_gt fun h' => hx ⟨lt_of_not_ge h,h'⟩
      linarith [c.η₀_pos]
    filter_upwards [(isOpen_Ioi.preimage S.smooth.continuous).mem_nhds hx'] with y hy
    exact original_calibrated_eq_of_high tr (le_of_lt hy)

theorem original_calibrated_range (x : W U) (hx : x ∈ Z.carrier) :
    calibrated tr x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : S.f x ∈ Ioo C.a C.b
  · obtain ⟨ha,hb⟩ := calibrated_mem_Ioo tr h
    exact ⟨(C.window.1.trans ha).le,(hb.trans C.window.2.2.2.2).le⟩
  · rw [calibrated_of_notMem tr h]
    exact S.range x hx

theorem original_calibrated_critical_set (X : OneCrossing C) :
    {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel (calibrated tr) x} =
      Crit S \ {C.p,C.q} := by
  ext x
  by_cases h : S.f x ∈ Ioo C.a C.b
  · constructor
    · rintro ⟨_,hc⟩
      have hnf := calibrated_not_critical tr (calibrated_mem_Ioo tr h)
      exact False.elim (hnf ((DifferentialGeometry.Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff
        nativeModel fiveCoordinates (calibrated tr) x).mpr hc))
    · rintro ⟨⟨_,hc⟩,hd⟩
      exact False.elim (hd ((X.critical_exact x h).mp hc))
  · have hpq : x ∉ ({C.p,C.q} : Set (W U)) := by
      simp only [mem_insert_iff,mem_singleton_iff]
      rintro (rfl | rfl)
      · exact h ⟨C.window.2.1,C.window.2.2.1.trans C.window.2.2.2.1⟩
      · exact h ⟨C.window.2.1.trans C.window.2.2.1,C.window.2.2.2.1⟩
    have he := MonotoneShift.isCriticalPointAt_congr_nhds (I := nativeModel)
      (original_calibrated_germ_of_off_band tr h)
    exact ⟨fun hx => ⟨⟨hx.1,he.mp hx.2⟩,hpq⟩,fun hx => ⟨hx.1.1,he.mpr hx.1.2⟩⟩

/-- The actual tangent field of this transit strictly descends its actual
calibrated height in the open original band. -/
theorem original_calibrated_transit_negative {x : W U} (hx : S.f x ∈ Ioo C.a C.b) :
    dfV fiveModel (calibrated tr) tr.cancellationField x < 0 := by
  let e := profileIso C.a C.b c.η₀ c.η₀_pos c.two_η₀_lt
  let a := NativeCancelInterpolation.Interp.interpolationLineDeriv (C.b - C.a) c.η₀
    (tr.τ₁ x) (tr.τ₀ x)
  have ha : a < 0 := tr.interpolationLineDeriv_g_neg hx
  have hg : HasDerivAt (fun r => tr.g (tr.cancellationFlow r x)) a 0 :=
    tr.hasDerivAt_g_cancellationFlow hx
  have he : HasDerivAt (e.symm : ℝ → ℝ) (deriv (e.symm : ℝ → ℝ) (tr.g x)) (tr.g x) :=
    ((inverse_contDiff C.a C.b c.η₀ c.η₀_pos c.two_η₀_lt).differentiable
      (by simp) (tr.g x)).hasDerivAt
  have he' : HasDerivAt (e.symm : ℝ → ℝ) (deriv (e.symm : ℝ → ℝ) (tr.g x))
      (tr.g (tr.cancellationFlow 0 x)) := by rwa [tr.cancellationFlow_zero]
  have hpath : HasDerivAt (fun r => calibrated tr (tr.cancellationFlow r x))
      (deriv (e.symm : ℝ → ℝ) (tr.g x) * a) 0 := he'.comp 0 hg
  have hfield := hasDerivAt_df_comp_integralCurve (calibrated tr) (calibrated_contMDiff tr)
    tr.cancellationField (tr.isMIntegralCurve_cancellationFlow x) 0
  have hd : HasDerivAt (fun r => calibrated tr (tr.cancellationFlow r x))
      (dfV fiveModel (calibrated tr) tr.cancellationField x) 0 := by
    unfold dfV
    rw [tr.cancellationFlow_zero] at hfield
    exact hfield
  rw [hd.unique hpath]
  exact mul_neg_of_pos_of_neg
    (inverse_deriv_pos C.a C.b c.η₀ c.η₀_pos c.two_η₀_lt (tr.g x)) ha

end Poincare4D.B2S
