import B2SOriginalLowerStableAxis
import B2SOriginalUpperModelGlue

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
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

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

omit [T2Space P] in
private theorem upper_mem (C : NativePair S) : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp

omit [T2Space P] in
private theorem upperAxis_flowODE (C : NativePair S) {z : W U} {t : ℝ}
    (hz : C.flow.flow t z ∈ upperNativeModelBall C) :
    HasDerivAt (fun u => (upperNativeChart C).χ.symm (C.flow.flow u z))
      (ModelField.modelField (upperNativeChart C).k (upperNativeChart C).r₀
        ((upperNativeChart C).χ.symm (C.flow.flow t z))) t :=
  C.flow.hasDerivAt_symm_flow (upper_mem C) hz

omit [T2Space P] in
private theorem radius_monotone_below_upper (C : NativePair S) {z : W U} {t : ℝ}
    (hmodel : ∀ s ∈ Icc t 0, C.flow.flow s z ∈ upperNativeModelBall C)
    (hheight : ∀ s ∈ Icc t 0, S.f (C.flow.flow s z) ≤ S.f C.q) :
    MonotoneOn (fun s => morseNorm 5 ((upperNativeChart C).χ.symm (C.flow.flow s z)) ^ 2)
      (Icc t 0) := by
  let d := upperNativeChart C
  let y := fun s => d.χ.symm (C.flow.flow s z)
  have hy (s : ℝ) (hs : s ∈ Icc t 0) : HasDerivAt y (ModelField.modelField d.k d.r₀ (y s)) s :=
    upperAxis_flowODE C (hmodel s hs)
  have hd (s : ℝ) (hs : s ∈ Icc t 0) :
      HasDerivAt (fun v => morseNorm 5 (y v) ^ 2)
        (2 * ModelField.theta d.r₀ (y s) * ‖negPart d.hk (y s)‖ ^ 2 +
          -(2 * ModelField.theta d.r₀ (y s) * ‖posPart d.hk (y s)‖ ^ 2)) s := by
    rw [show (fun v => morseNorm 5 (y v) ^ 2) =
        (fun v => ‖negPart d.hk (y v)‖ ^ 2 + ‖posPart d.hk (y v)‖ ^ 2) from
      funext fun v => morseNorm_sq_eq_negPart_add_posPart d.hk (y v)]
    exact (ModelField.hasDerivAt_normSq_negPart_curve d.hk hy hs).add
      (ModelField.hasDerivAt_normSq_posPart_curve d.hk hy hs)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t 0) (HasDerivAt.continuousOn hd)
    (fun s hs => by
      rw [interior_Icc] at hs
      exact (hd s (Ioo_subset_Icc_self hs)).hasDerivWithinAt) ?_
  intro s hs
  rw [interior_Icc] at hs
  have hnf := d.f_eq_nf_symm (C.strip.modelBall_subset_image_le C.q (upper_mem C)
    (hmodel s (Ioo_subset_Icc_self hs)))
  rw [morseNormalForm_split] at hnf
  have hle : ‖posPart d.hk (y s)‖ ^ 2 ≤ ‖negPart d.hk (y s)‖ ^ 2 := by
    have h := hheight s (Ioo_subset_Icc_self hs)
    change S.f (C.flow.flow s z) = S.f C.q + 1 / 2 *
      (‖posPart d.hk (y s)‖ ^ 2 - ‖negPart d.hk (y s)‖ ^ 2) at hnf
    linarith
  have hθ := ModelField.theta_pos d.hr₀ (y s)
  have h := mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hθ.le)
  linarith

/-- The original upper ball confines every backward segment whose heights
stay below the original upper critical value. -/
theorem upperChart_flow_stays_back_of_height (C : NativePair S) {z : W U} {t : ℝ}
    (hz : z ∈ upperNativeModelBall C)
    (hheight : ∀ s ∈ Icc t 0, S.f (C.flow.flow s z) ≤ S.f C.q) :
    ∀ s ∈ Icc t 0, C.flow.flow s z ∈ upperNativeModelBall C := by
  let d := upperNativeChart C
  let hq := upper_mem C
  let y := d.χ.symm z
  let r := morseNorm 5 y
  let K := d.χ '' {v | morseNorm 5 v ≤ r}
  let Q := (fun s => C.flow.flow s z) ⁻¹' K
  have hyball := C.strip.modelBall_subset_image_ball C.q hq hz
  have hr : r < C.strip.rm C.q hq := by
    obtain ⟨w,hw,he⟩ := hz
    have hw' : morseNorm 5 w < C.strip.rm C.q hq := hw
    dsimp [r,y]
    rw [← he, d.χ.left_inv (d.hsrc w (hw'.le.trans (C.strip.hrm C.q hq).2))]
    exact hw'
  have hK : K ⊆ upperNativeModelBall C := image_mono fun v hv =>
    show morseNorm 5 v < C.strip.rm C.q hq from lt_of_le_of_lt hv hr
  have hQ : IsClosed Q := (d.isCompact_image_le (hr.trans (C.strip.rm_lt_R' C.q hq))).isClosed.preimage
    (C.flow.integral z).continuous
  have h0 : (0 : ℝ) ∈ Q := by
    change C.flow.flow 0 z ∈ K
    rw [C.flow.flow_zero]
    exact d.mem_image_of_symm_mem hyball (le_rfl : morseNorm 5 y ≤ r)
  have hcover : Icc t 0 ⊆ Q := by
    have hmain := Icc_neg_subset_of_isClosed_of_step hQ (T := -t) h0
    rw [neg_neg] at hmain
    refine hmain fun u hu hknown => ?_
    have hum : C.flow.flow u z ∈ upperNativeModelBall C := hK (hknown (left_mem_Icc.mpr hu.2))
    obtain ⟨δ,hδ,hδroom⟩ := C.flow.exists_Icc_flow_mem_open (C.strip.isOpen_modelBall C.q hq) hum
    refine mem_nhdsLT_iff_exists_Ico_subset.mpr
      ⟨max (u - δ) t, max_lt (by linarith) hu.1, fun v hv => ?_⟩
    have hv0 : v ≤ 0 := hv.2.le.trans hu.2
    have ht_v : t ≤ v := (le_max_right _ _).trans hv.1
    have hmodel (w : ℝ) (hw : w ∈ Icc v 0) : C.flow.flow w z ∈ upperNativeModelBall C := by
      by_cases huw : u ≤ w
      · exact hK (hknown ⟨huw,hw.2⟩)
      · exact hδroom w ⟨(le_max_left _ _).trans (hv.1.trans hw.1), by linarith⟩
    have hm := radius_monotone_below_upper C hmodel
      (fun w hw => hheight w ⟨ht_v.trans hw.1,hw.2⟩)
      (left_mem_Icc.mpr hv0) (right_mem_Icc.mpr hv0) hv0
    have hmr : morseNorm 5 (d.χ.symm (C.flow.flow v z)) ^ 2 ≤ r ^ 2 := by
      simpa only [C.flow.flow_zero] using hm
    change C.flow.flow v z ∈ K
    refine d.mem_image_of_symm_mem (C.strip.modelBall_subset_image_ball C.q hq
      (hmodel v (left_mem_Icc.mpr hv0))) ?_
    exact (pow_le_pow_iff_left₀ (ModelField.morseNorm_nonneg _) (ModelField.morseNorm_nonneg y)
      two_ne_zero).mp hmr
  exact fun s hs => hK (hcover hs)

/-- The unstable set of the original upper critical point, read in the
original Morse chart by backward time, has zero positive coordinate. -/
theorem upperNative_posPart_zero_of_tendsto (C : NativePair S) {z : W U}
    (hz : z ∈ upperNativeModelBall C)
    (hlim : Tendsto (fun t => C.flow.flow t z) atBot (𝓝 C.q)) :
    posPart (upperNativeChart C).hk ((upperNativeChart C).χ.symm z) = 0 := by
  let d := upperNativeChart C
  let y := fun t => d.χ.symm (C.flow.flow t z)
  have h_y0 : y 0 = d.χ.symm z := by simp only [y, C.flow.flow_zero]
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  have hanti := C.flow.f_flow_antitone hf z
  have hlimf := S.smooth.continuous.continuousAt.tendsto.comp hlim
  have hheight (s : ℝ) : S.f (C.flow.flow s z) ≤ S.f C.q :=
    ge_of_tendsto hlimf ((eventually_le_atBot s).mono (fun t ht => hanti ht))
  have hode {t : ℝ} (s : ℝ) (hs : s ∈ Icc t 0) :
      HasDerivAt y (ModelField.modelField d.k d.r₀ (y s)) s :=
    upperAxis_flowODE C (upperChart_flow_stays_back_of_height C hz (fun v _ => hheight v) s hs)
  have hchart_q : d.χ.symm C.q = 0 :=
    (congrArg d.χ.symm d.hχ0.symm).trans (d.χ.left_inv (d.hball d.zero_mem_ball))
  have hy : Tendsto y atBot (𝓝 (0 : Fin 5 → ℝ)) := by
    have h := (d.contMDiffAt_symm d.p_mem_image_ball).continuousAt.tendsto.comp hlim
    rwa [hchart_q] at h
  have hplim : Tendsto (fun t => ‖posPart d.hk (y t)‖ ^ 2) atBot (𝓝 (0 : ℝ)) := by
    have h := ((continuous_posPart d.hk).norm.pow 2).continuousAt.tendsto.comp hy
    simpa [Function.comp_def, ← ModelField.posPartL_apply] using h
  have hlow (t : ℝ) (ht : t ≤ 0) :
      ‖posPart d.hk (y 0)‖ ^ 2 ≤ ‖posPart d.hk (y t)‖ ^ 2 :=
    ModelField.normSq_posPart_antitoneOn d.hk d.hr₀ hode
      (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hnonpos := ge_of_tendsto hplim ((eventually_le_atBot (0 : ℝ)).mono hlow)
  have hzero : ‖posPart d.hk (y 0)‖ ^ 2 = 0 := le_antisymm hnonpos (sq_nonneg _)
  simpa only [h_y0, pow_eq_zero_iff two_ne_zero, norm_eq_zero] using hzero

end Poincare4D.B2S
