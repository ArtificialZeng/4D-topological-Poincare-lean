import B2SOriginalLowerModelLift

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap LowerModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

/-- The entire open region where the original strip gives the lower model. -/
def lowerNativeModelBall (C : NativePair S) : Set (W U) :=
  (lowerChart C).χ '' {y | morseNorm 5 y < C.strip.rm C.p (lower_mem C)}

omit [T2Space P] in
theorem isOpen_lowerNativeModelBall (C : NativePair S) : IsOpen (lowerNativeModelBall C) :=
  C.strip.isOpen_modelBall C.p (lower_mem C)

omit [T2Space P] in
theorem lowerChart_flowODE (C : NativePair S) {x : W U} {t : ℝ}
    (ht : C.flow.flow t x ∈ lowerNativeModelBall C) :
    HasDerivAt (fun s => (lowerChart C).χ.symm (C.flow.flow s x))
      (ModelField.modelField (lowerChart C).k (lowerChart C).r₀
        ((lowerChart C).χ.symm (C.flow.flow t x))) t :=
  C.flow.hasDerivAt_symm_flow (lower_mem C) ht

omit [T2Space P] in
/-- Above the critical height, squared chart radius is nonincreasing in
forward time. The signed derivative follows from the original two blocks. -/
private theorem lowerRadius_antitone (C : NativePair S) {x : W U} {t : ℝ}
    (hmodel : ∀ s ∈ Icc 0 t, C.flow.flow s x ∈ lowerNativeModelBall C)
    (hheight : ∀ s ∈ Icc 0 t, S.f C.p ≤ S.f (C.flow.flow s x)) :
    AntitoneOn (fun s => morseNorm 5 ((lowerChart C).χ.symm (C.flow.flow s x)) ^ 2) (Icc 0 t) := by
  let d := lowerChart C
  let u := fun s => d.χ.symm (C.flow.flow s x)
  have hou (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt u (ModelField.modelField d.k d.r₀ (u s)) s :=
    lowerChart_flowODE C (hmodel s hs)
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun v => morseNorm 5 (u v) ^ 2)
        (2 * ModelField.theta d.r₀ (u s) * ‖negPart d.hk (u s)‖ ^ 2 +
          -(2 * ModelField.theta d.r₀ (u s) * ‖posPart d.hk (u s)‖ ^ 2)) s := by
    have he : (fun v => morseNorm 5 (u v) ^ 2) =
        (fun v => ‖negPart d.hk (u v)‖ ^ 2 + ‖posPart d.hk (u v)‖ ^ 2) :=
      funext fun v => morseNorm_sq_eq_negPart_add_posPart d.hk (u v)
    rw [he]
    exact (ModelField.hasDerivAt_normSq_negPart_curve d.hk hou hs).add
      (ModelField.hasDerivAt_normSq_posPart_curve d.hk hou hs)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) (HasDerivAt.continuousOn hd)
    (fun s hs => by
      rw [interior_Icc] at hs
      exact (hd s (Ioo_subset_Icc_self hs)).hasDerivWithinAt) ?_
  intro s hs
  rw [interior_Icc] at hs
  have hn := d.f_eq_nf_symm (C.strip.modelBall_subset_image_le C.p (lower_mem C)
    (hmodel s (Ioo_subset_Icc_self hs)))
  rw [morseNormalForm_split] at hn
  have hle : ‖negPart d.hk (u s)‖ ^ 2 ≤ ‖posPart d.hk (u s)‖ ^ 2 := by
    have := hheight s (Ioo_subset_Icc_self hs)
    change S.f (C.flow.flow s x) = S.f C.p + 1 / 2 *
      (‖posPart d.hk (u s)‖ ^ 2 - ‖negPart d.hk (u s)‖ ^ 2) at hn
    linarith
  have hθ := (ModelField.theta_pos d.hr₀ (u s)).le
  have hm := mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hθ)
  linarith

/-- An orbit starting in the full original model ball stays there throughout
a forward segment above the original lower critical height. -/
theorem lowerChart_flow_stays (C : NativePair S) {x : W U} {t : ℝ}
    (hx : x ∈ lowerNativeModelBall C) (_ht : 0 ≤ t)
    (hheight : ∀ s ∈ Icc 0 t, S.f C.p ≤ S.f (C.flow.flow s x)) :
    ∀ s ∈ Icc 0 t, C.flow.flow s x ∈ lowerNativeModelBall C := by
  let d := lowerChart C
  let y := d.χ.symm x
  let r := morseNorm 5 y
  let K := d.χ '' {z | morseNorm 5 z ≤ r}
  let Q := (fun s => C.flow.flow s x) ⁻¹' K
  have hyball := C.strip.modelBall_subset_image_ball C.p (lower_mem C) hx
  have hr : r < C.strip.rm C.p (lower_mem C) := by
    obtain ⟨z, hz, he⟩ := hx
    have hz' : morseNorm 5 z < C.strip.rm C.p (lower_mem C) := hz
    dsimp [r, y]
    rw [← he, d.χ.left_inv (d.hsrc z (hz'.le.trans (C.strip.hrm C.p (lower_mem C)).2))]
    exact hz'
  have hKM : K ⊆ lowerNativeModelBall C := image_mono fun z hz =>
    show morseNorm 5 z < C.strip.rm C.p (lower_mem C) from lt_of_le_of_lt hz hr
  have hQ : IsClosed Q := (d.isCompact_image_le (hr.trans (C.strip.rm_lt_R' C.p (lower_mem C)))).isClosed.preimage
    (C.flow.integral x).continuous
  have h0 : 0 ∈ Q := by
    change C.flow.flow 0 x ∈ K
    rw [C.flow.flow_zero]
    exact d.mem_image_of_symm_mem hyball (le_rfl : morseNorm 5 y ≤ r)
  have hcover : Icc 0 t ⊆ Q := by
    refine Icc_subset_of_isClosed_of_step hQ h0 ?_
    intro u hu hknown
    have huM : C.flow.flow u x ∈ lowerNativeModelBall C :=
      hKM (hknown (right_mem_Icc.mpr hu.1))
    obtain ⟨δ, hδ, hδM⟩ := C.flow.exists_Icc_flow_mem_open (isOpen_lowerNativeModelBall C) huM
    refine mem_nhdsGT_iff_exists_Ioc_subset.mpr
      ⟨min (u + δ) t, lt_min (by linarith) hu.2, fun v hv => ?_⟩
    have hv0 : 0 ≤ v := hu.1.trans hv.1.le
    have hmodel (s : ℝ) (hs : s ∈ Icc 0 v) :
        C.flow.flow s x ∈ lowerNativeModelBall C := by
      by_cases hsu : s ≤ u
      · exact hKM (hknown ⟨hs.1, hsu⟩)
      · exact hδM s ⟨by linarith, hs.2.trans (hv.2.trans (min_le_left _ _))⟩
    have hm := lowerRadius_antitone C hmodel
      (fun s hs => hheight s ⟨hs.1, hs.2.trans (hv.2.trans (min_le_right _ _))⟩)
      (left_mem_Icc.mpr hv0) (right_mem_Icc.mpr hv0) hv0
    have hm' : morseNorm 5 (d.χ.symm (C.flow.flow v x)) ^ 2 ≤ r ^ 2 := by
      simpa only [C.flow.flow_zero] using hm
    change C.flow.flow v x ∈ K
    refine d.mem_image_of_symm_mem
      (C.strip.modelBall_subset_image_ball C.p (lower_mem C) (hmodel v (right_mem_Icc.mpr hv0))) ?_
    exact (pow_le_pow_iff_left₀ (ModelField.morseNorm_nonneg _) (ModelField.morseNorm_nonneg y)
      two_ne_zero).mp hm'
  exact fun s hs => hKM (hcover hs)

omit [T2Space P] in
theorem lowerChart_flow_scaling (C : NativePair S) {x : W U} {t : ℝ}
    (ht : 0 ≤ t) (hstay : ∀ s ∈ Icc 0 t, C.flow.flow s x ∈ lowerNativeModelBall C) :
    ∃ l : ℝ, 0 < l ∧
      (lowerChart C).χ.symm (C.flow.flow t x) =
        recombine (lowerChart C).hk
          (l • negPart (lowerChart C).hk ((lowerChart C).χ.symm x))
          (l⁻¹ • posPart (lowerChart C).hk ((lowerChart C).χ.symm x)) := by
  let d := lowerChart C
  let γ : ℝ → Fin 5 → ℝ := fun s => d.χ.symm (C.flow.flow s x)
  have hγ : ∀ s ∈ Icc 0 t, HasDerivAt γ (ModelField.modelField d.k d.r₀ (γ s)) s :=
    fun s hs => lowerChart_flowODE C (hstay s hs)
  have hγ0 : γ 0 = d.χ.symm x := by dsimp [γ]; rw [C.flow.flow_zero]
  have hΘ : ContinuousOn (fun s => ModelField.theta d.r₀ (γ s)) (Icc 0 t) :=
    (ModelField.continuous_theta d.hr₀).comp_continuousOn (ModelField.continuousOn_curve hγ)
  let T : ℝ → ℝ := fun s => ModelField.theta d.r₀ (γ (projIcc 0 t ht s))
  have hT : Continuous T :=
    hΘ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s => Subtype.mem _
  have hTeq (s : ℝ) (hs : s ∈ Icc 0 t) : T s = ModelField.theta d.r₀ (γ s) := by
    simp only [T, projIcc_of_mem ht hs]
  let F : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, T u
  have hF (s : ℝ) : HasDerivAt F (T s) s := (hT.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hu (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun s => Real.exp (-F s) • negPart d.hk (γ s)) 0 s := by
    convert ((hF s).neg.exp).smul (ModelField.hasDerivAt_negPart_curve d.hk hγ hs) using 1
    rw [hTeq s hs]
    module
  have hv (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun s => Real.exp (F s) • posPart d.hk (γ s)) 0 s := by
    convert ((hF s).exp).smul (ModelField.hasDerivAt_posPart_curve d.hk hγ hs) using 1
    rw [hTeq s hs]
    module
  have hu_eq := constant_of_has_deriv_right_zero (HasDerivAt.continuousOn hu)
    (fun s hs => (hu s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t (right_mem_Icc.mpr ht)
  have hv_eq := constant_of_has_deriv_right_zero (HasDerivAt.continuousOn hv)
    (fun s hs => (hv s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t (right_mem_Icc.mpr ht)
  simp only [hF0, hγ0, neg_zero, Real.exp_zero, one_smul] at hu_eq hv_eq
  refine ⟨Real.exp (F t), Real.exp_pos _, ?_⟩
  have hn : negPart d.hk (γ t) = Real.exp (F t) • negPart d.hk (d.χ.symm x) := by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin d.k) => Real.exp (F t) • z) hu_eq
    simpa only [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] using h
  have hp : posPart d.hk (γ t) = (Real.exp (F t))⁻¹ • posPart d.hk (d.χ.symm x) := by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin (5 - d.k)) => Real.exp (-F t) • z) hv_eq
    rw [Real.exp_neg, smul_smul, inv_mul_cancel₀ (Real.exp_ne_zero _), one_smul] at h
    exact h
  change γ t = _
  rw [← recombine_decompose d.hk (γ t), hn, hp]

/-- The lift agrees with the old inverse chart everywhere on the overlap
of the tube with the original open model ball. -/
theorem lowerModelLift_eq_chart (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) (hc : cp ∈ Icc C.a C.b) (hcp : S.f C.p < cp)
    {x : W U} (hx : x ∈ lowerNativeModelBall C) (hxt : x ∈ lowerModelDomain C cp ρ) :
    lowerModelLift C cp x = (lowerChart C).χ.symm x := by
  let d := lowerChart C
  let y := d.χ.symm x
  let z := d.χ.symm (C.flow.π cp x)
  let t := S.f x - cp
  have ht : 0 ≤ t := sub_nonneg.mpr hxt.1.1.le
  have hlev (s : ℝ) (hs : s ∈ Icc 0 t) : S.f C.p ≤ S.f (C.flow.flow s x) := by
    have hv := C.flow.f_flow_eq_sub_of_mem_regularFlowDomain (original_height_smooth_five S)
      hc hxt.1.2 s (by rwa [uIcc_of_le ht])
    rw [hv]
    dsimp [t] at hs
    linarith [hs.2]
  obtain ⟨l, hl, he⟩ := lowerChart_flow_scaling C ht (lowerChart_flow_stays C hx ht hlev)
  change z = recombine d.hk (l • negPart d.hk y) (l⁻¹ • posPart d.hk y) at he
  have hn : negPart d.hk z = l • negPart d.hk y := by rw [he, ModelField.negPart_recombine]
  have hp : posPart d.hk z = l⁻¹ • posPart d.hk y := by rw [he, ModelField.posPart_recombine]
  have hz : posPart d.hk z ≠ 0 := (lowerModelProjection_mem C hρ hxt).2
  have hy : posPart d.hk y ≠ 0 := fun h => hz (by rw [hp, h, smul_zero])
  have hcong := modelLift_congr d.hk (c₀ := S.f C.p) (s := S.f x) hz hy
    (by rw [hp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl.le), mul_inv, inv_inv, smul_smul]
        congr 1; field_simp)
    (by rw [hn, hp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl.le), smul_smul]
        congr 1; field_simp)
  have hnf : S.f x = morseNormalForm d.hk (S.f C.p) y :=
    d.f_eq_nf_symm (C.strip.modelBall_subset_image_le C.p (lower_mem C) hx)
  change modelLift d.hk (S.f C.p) (S.f x) z = y
  rw [hcong]
  have hs := hcp.trans hxt.1.1
  have hself := (modelLift_spec d.hk hs hy).2.2.2
  rw [← hnf] at hself
  exact hself hs

end Poincare4D.B2S
