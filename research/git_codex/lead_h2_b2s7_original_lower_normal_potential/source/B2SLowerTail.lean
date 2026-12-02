import B2SLowerPotentialTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

omit [T2Space P] in
/-- On the exact image of the original lower model ball, the original
trajectory satisfies the pulled-back Euclidean ODE. -/
theorem lowerTail_modelODE (X : OneCrossing C) {t : ℝ}
    (ht : X.gamma t ∈ (lowerChart C).χ '' {y | morseNorm 5 y < C.strip.rm C.p (lower_mem C)}) :
    HasDerivAt (lowerCoordinates X)
      (ModelField.modelField (lowerChart C).k (lowerChart C).r₀ (lowerCoordinates X t)) t := by
  have h := crossing_gamma_eq_flow X
  have ht' : C.flow.flow t (X.gamma 0) ∈
      (lowerChart C).χ '' {y | morseNorm 5 y < C.strip.rm C.p (lower_mem C)} :=
    congrFun h t ▸ ht
  unfold lowerCoordinates
  rw [show X.gamma = (fun u => C.flow.flow u (X.gamma 0)) from h]
  exact C.flow.hasDerivAt_symm_flow (lower_mem C) ht'

omit [T2Space P] in
private theorem lowerCoordinates_tendsto (X : OneCrossing C) :
    Tendsto (lowerCoordinates X) atTop (𝓝 (0 : Fin 5 → ℝ)) := by
  let dp := lowerChart C
  have h0 : dp.χ.symm C.p = 0 := by
    calc dp.χ.symm C.p = dp.χ.symm (dp.χ 0) := congrArg dp.χ.symm dp.hχ0.symm
         _ = 0 := dp.χ.left_inv (dp.hball dp.zero_mem_ball)
  have hc := (dp.contMDiffAt_symm dp.p_mem_image_ball).continuousAt.tendsto.comp X.lower_limit
  rw [h0] at hc
  exact hc

omit [T2Space P] in
private theorem lower_tail_neg_zero (X : OneCrossing C) {T : ℝ}
    (hode : ∀ t ≥ T, HasDerivAt (lowerCoordinates X)
      (ModelField.modelField (lowerChart C).k (lowerChart C).r₀ (lowerCoordinates X t)) t)
    {t : ℝ} (ht : T ≤ t) :
    negPart (lowerChart C).hk (lowerCoordinates X t) = 0 := by
  let dp := lowerChart C
  have hlim : Tendsto (fun u => ‖negPart dp.hk (lowerCoordinates X u)‖ ^ 2) atTop (𝓝 0) := by
    have hc := ((dp.continuous_negPart.norm.pow 2).continuousAt.tendsto.comp
      (lowerCoordinates_tendsto X))
    change Tendsto (fun u => ‖negPart dp.hk (lowerCoordinates X u)‖ ^ 2) atTop
      (𝓝 (‖negPart dp.hk (0 : Fin 5 → ℝ)‖ ^ 2)) at hc
    have hz : negPart dp.hk (0 : Fin 5 → ℝ) = 0 := (ModelField.negPartL dp.hk).map_zero
    simpa only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hc
  have hb := ge_of_tendsto hlim ((eventually_ge_atTop t).mono (fun u hu => by
    have hm := ModelField.normSq_negPart_monotoneOn dp.hk dp.hr₀
      (t₀ := t) (t₁ := u) (fun v hv => hode v (ht.trans hv.1))
    exact hm (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu))
  have he : ‖negPart dp.hk (lowerCoordinates X t)‖ ^ 2 = 0 :=
    le_antisymm hb (sq_nonneg _)
  simpa using he

omit [T2Space P] in
/-- The actual positive block solves its scalar-rate linear ODE on the
retained interval. Integrating the true rate gives the exact multiplier. -/
private theorem lower_tail_positive_exp (X : OneCrossing C) {T : ℝ}
    (hball : ∀ t ≥ T, X.gamma t ∈ (lowerChart C).χ '' Metric.ball 0 (lowerChart C).R')
    (hode : ∀ t ≥ T, HasDerivAt (lowerCoordinates X)
      (ModelField.modelField (lowerChart C).k (lowerChart C).r₀ (lowerCoordinates X t)) t)
    {t : ℝ} (ht : T ≤ t) :
    posPart (lowerChart C).hk (lowerCoordinates X t) =
      Real.exp (-lowerClock X T t) • posPart (lowerChart C).hk (lowerCoordinates X T) := by
  let dp := lowerChart C
  let y := lowerCoordinates X
  let θ := fun u => ModelField.theta dp.r₀ (y u)
  let v := fun u => posPart dp.hk (y u)
  let J := lowerClock X T
  let B := X.gamma ⁻¹' (dp.χ '' Metric.ball 0 dp.R')
  have hB : IsOpen B := dp.isOpen_image_ball.preimage (crossing_gamma_continuous X)
  have hcB (u : ℝ) (hu : u ∈ B) : ContinuousAt θ u :=
    (ModelField.continuous_theta dp.hr₀).continuousAt.comp
      ((dp.contMDiffAt_symm hu).continuousAt.comp (crossing_gamma_continuous X).continuousAt)
  have hJ (u : ℝ) (hu : T ≤ u) : HasDerivAt J (θ u) u := by
    have hi : ContinuousOn θ (Icc T u) := fun z hz => (hcB z (hball z hz.1)).continuousWithinAt
    exact intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable_of_Icc hu)
      (ContinuousAt.stronglyMeasurableAtFilter hB hcB u (hball u hu)) (hcB u (hball u hu))
  have hv (u : ℝ) (hu : T ≤ u) : HasDerivAt v (-(θ u • v u)) u := by
    exact ModelField.hasDerivAt_posPart_curve dp.hk
      (fun z hz => hode z hz.1) (right_mem_Icc.mpr hu)
  have hzero (u : ℝ) (hu : T ≤ u) :
      HasDerivAt (fun z => Real.exp (J z) • v z) 0 u := by
    convert (hJ u hu).exp.smul (hv u hu) using 1
    simp only [smul_neg, smul_smul, neg_add_cancel]
  have he := constant_of_has_deriv_right_zero (a := T) (b := t)
    (HasDerivAt.continuousOn (fun u hu => hzero u hu.1))
    (fun u hu => (hzero u hu.1).hasDerivWithinAt) t (right_mem_Icc.mpr ht)
  have hJT : J T = 0 := intervalIntegral.integral_same
  rw [hJT, Real.exp_zero, one_smul] at he
  have h := congrArg (fun z : EuclideanSpace ℝ (Fin (5 - dp.k)) => Real.exp (-J t) • z) he
  simpa only [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] using h

/-- Extract the late ray from the actual lower-tail limit and chart ODE. -/
theorem exists_originalLowerTail (X : OneCrossing C) : Nonempty (OriginalLowerTail X) := by
  let dp := lowerChart C
  let V := dp.χ '' {y | morseNorm 5 y < dp.r₀ / 2}
  have hr : 0 < dp.r₀ / 2 := half_pos dp.hr₀
  have hrm : dp.r₀ / 2 < C.strip.rm C.p (lower_mem C) := half_r₀_lt_rm
  have hR : dp.r₀ / 2 ≤ dp.R' := (hrm.trans (C.strip.rm_lt_R' C.p (lower_mem C))).le
  have hV : IsOpen V := dp.isOpen_image_of_lt hR
  have hp : C.p ∈ V := dp.p_mem_image_lt hr
  obtain ⟨L, hL⟩ := eventually_atTop.mp (X.lower_limit (hV.mem_nhds hp))
  let T := max L 1
  have hT : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
  have hcore (t : ℝ) (ht : T ≤ t) : X.gamma t ∈ V := hL t ((le_max_left _ _).trans ht)
  have hode (t : ℝ) (ht : T ≤ t) : HasDerivAt (lowerCoordinates X)
      (ModelField.modelField dp.k dp.r₀ (lowerCoordinates X t)) t :=
    lowerTail_modelODE X (image_mono
      (fun y hy => show morseNorm 5 y < C.strip.rm C.p (lower_mem C) from lt_trans hy hrm)
      (hcore t ht))
  have hball (t : ℝ) (ht : T ≤ t) : X.gamma t ∈ dp.χ '' Metric.ball 0 dp.R' :=
    image_mono (fun y hy => mem_ball_of_morseNorm_lt (lt_of_lt_of_le hy hR)) (hcore t ht)
  have hchart (t : ℝ) (ht : T ≤ t) :
      dp.χ (lowerCoordinates X t) = X.gamma t := dp.symm_image_eq (hball t ht)
  have hn (t : ℝ) (ht : T ≤ t) : negPart dp.hk (lowerCoordinates X t) = 0 :=
    lower_tail_neg_zero X hode ht
  have hv : posPart dp.hk (lowerCoordinates X T) ≠ 0 := by
    intro hz
    have hs := recombine_decompose dp.hk (lowerCoordinates X T)
    have h00 : recombine dp.hk 0 0 = (0 : Fin 5 → ℝ) := by
      have hn₀ : negPart dp.hk (0 : Fin 5 → ℝ) = 0 := (ModelField.negPartL dp.hk).map_zero
      have hp₀ : posPart dp.hk (0 : Fin 5 → ℝ) = 0 := (ModelField.posPartL dp.hk).map_zero
      simpa only [hn₀, hp₀] using recombine_decompose dp.hk (0 : Fin 5 → ℝ)
    rw [hz, hn T le_rfl, h00] at hs
    have he := hchart T le_rfl
    rw [← hs, dp.hχ0] at he
    exact (crossing_gamma_ne_endpoints X T).1 he.symm
  have hu : ‖lowerDirection X T‖ = 1 := norm_smul_inv_norm hv
  refine ⟨⟨T, hT, hv, hu, hcore, hode, hn, fun t ht => ?_⟩⟩
  have hs : lowerRadius X T t • lowerDirection X T =
      posPart dp.hk (lowerCoordinates X t) := by
    rw [lower_tail_positive_exp X hball hode ht]
    unfold lowerRadius lowerDirection
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), mul_one]
  have hcoord : lowerCoordinates X t =
      recombine dp.hk 0 (lowerRadius X T t • lowerDirection X T) := by
    rw [hs, ← hn t ht, recombine_decompose]
  exact ⟨mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hv), hcoord, hcoord ▸ (hchart t ht).symm⟩

end Poincare4D.B2S
