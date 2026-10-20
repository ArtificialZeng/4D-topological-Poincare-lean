import WholeFootInnerHeight

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualWholeHalfhandleAmbientFeet

/-- An ordinary derivative is forced by equality on the inner one-sided germ. -/
theorem deriv_eq_of_inner_germ {f h : ℝ → ℝ} {c : ℝ}
    (hf : DifferentiableAt ℝ f c) (hh : DifferentiableAt ℝ h c)
    (hc : c = 0 ∨ c = 1)
    (hinner : ∃ e : ℝ, 0 < e ∧ ∀ t ∈ Icc (0 : ℝ) 1, |t-c| < e → f t = h t) :
    deriv f c = deriv h c := by
  obtain ⟨e, he, hlocal⟩ := hinner
  let ρ := min e (1 / 2 : ℝ)
  have hρ : 0 < ρ := lt_min he (by norm_num)
  have hρe : ρ ≤ e := min_le_left _ _
  have hρhalf : ρ ≤ (1 / 2 : ℝ) := min_le_right _ _
  have hball : {t : ℝ | |t-c| < ρ} ∈ 𝓝 c :=
    (isOpen_lt (continuous_id.sub continuous_const |>.abs) continuous_const).mem_nhds
      (by simpa using hρ)
  rcases hc with rfl | rfl
  · have heq : f =ᶠ[𝓝[Ici (0 : ℝ)] 0] h := by
      filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with t ht hge
      apply hlocal t ⟨hge, by linarith [(abs_lt.mp ht).2]⟩
      exact ht.trans_le hρe
    have hwithin := hh.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq_of_mem heq
      (by simp)
    exact (hf.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hwithin.derivWithin (uniqueDiffWithinAt_Ici 0))
  · have heq : f =ᶠ[𝓝[Iic (1 : ℝ)] 1] h := by
      filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with t ht hle
      apply hlocal t ⟨by linarith [(abs_lt.mp ht).1], hle⟩
      exact ht.trans_le hρe
    have hwithin := hh.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq_of_mem heq
      (by simp)
    exact (hf.derivWithin (uniqueDiffWithinAt_Iic 1)).symm.trans
      (hwithin.derivWithin (uniqueDiffWithinAt_Iic 1))

open ActualSmoothRetainedHalfhandle ActualWholeCalibratedHalfhandle ActualCompactEndCollar
  ActualWholeHalfhandleNativeExtension NativeArcNormalLift NativeSmoothEndCollar
  ProperCobordism OriginalCountableMorseDecomposition ManifoldArcRealization
  RegularEmbeddedArcTube CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart
  ActualClosedTailCompactRegion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {m : ℕ}

namespace Bottom
variable {D : Set P} {p q : P} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
    {x | bottom (U:Set P) x ∈ retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}

/-- The derivative on EVERY old foot point of ANY selected native extension
is exactly the original scalar derivative, including roof and lateral labels. -/
theorem foot_time_derivative (S : BottomSmoothRetainedHalfhandle R m C H)
    (c : ℝ) (hc : c = 0 ∨ c = 1) (y : FootParameters S.calibrated.base.radius) :
    timeDerivative (fun z => R.function (S.chart z)) (footAmbient c y) =
      deriv (fun t => R.bottom_function (T.center t)) c := by
  have hcI : c ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> constructor <;> norm_num
  have hz : footAmbient c y ∈ S.chart.source :=
    S.whole_source ((⟨c, hcI⟩, y.1), y.2)
  have hg : ContMDiffOn arcEndModel 𝓘(ℝ,ℝ) ∞
      (fun z => R.function (S.chart z)) S.chart.source :=
    R.data.smooth.comp_contMDiffOn S.chart.contMDiffOn
  have hdiff : DifferentiableAt ℝ (fun t => R.function (S.chart (footAmbient t y))) c :=
    (realTimeSlice_contDiffAt S.chart.open_source hg hz).differentiableAt (by simp)
  have hh : ContDiff ℝ ∞ (fun t => R.bottom_function (T.center t)) :=
    (R.data.bottom_smooth.comp T.smooth).contDiff
  exact deriv_eq_of_inner_germ hdiff (hh.differentiable (by simp) c) hc
    (exists_inner_foot_height_germ S c hc y)

end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.top_function (R.inputs.level m)
    {x | top (U:Set P) x ∈ retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

/-- The derivative on EVERY old foot point of ANY selected native extension
is exactly the original scalar derivative, including roof and lateral labels. -/
theorem foot_time_derivative (S : TopSmoothRetainedHalfhandle R m C H)
    (c : ℝ) (hc : c = 0 ∨ c = 1) (y : FootParameters S.calibrated.base.radius) :
    timeDerivative (fun z => R.function (S.chart z)) (footAmbient c y) =
      deriv (fun t => R.top_function (T.center t)) c := by
  have hcI : c ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> constructor <;> norm_num
  have hz : footAmbient c y ∈ S.chart.source :=
    S.whole_source ((⟨c, hcI⟩, y.1), y.2)
  have hg : ContMDiffOn arcEndModel 𝓘(ℝ,ℝ) ∞
      (fun z => R.function (S.chart z)) S.chart.source :=
    R.data.smooth.comp_contMDiffOn S.chart.contMDiffOn
  have hdiff : DifferentiableAt ℝ (fun t => R.function (S.chart (footAmbient t y))) c :=
    (realTimeSlice_contDiffAt S.chart.open_source hg hz).differentiableAt (by simp)
  have hh : ContDiff ℝ ∞ (fun t => R.top_function (T.center t)) :=
    (R.data.top_smooth.comp T.smooth).contDiff
  exact deriv_eq_of_inner_germ hdiff (hh.differentiable (by simp) c) hc
    (exists_inner_foot_height_germ S c hc y)

end Top

end Poincare4D.ActualWholeHalfhandleAmbientFeet
