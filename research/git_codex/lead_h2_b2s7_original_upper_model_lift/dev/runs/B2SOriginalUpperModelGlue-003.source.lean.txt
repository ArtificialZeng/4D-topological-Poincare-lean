import B2SOriginalUpperModelLift

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

/-- The original strip's region of validity of the upper normal model. -/
def upperNativeModelBall (C : NativePair S) : Set (W U) :=
  (upperNativeChart C).χ '' {y | morseNorm 5 y < C.strip.rm C.q (by simp)}

omit [T2Space P] in
private theorem hasDerivAt_upperNativeChart_flow (C : NativePair S) {x : W U} {t : ℝ}
    (ht : C.flow.flow t x ∈ upperNativeModelBall C) :
    HasDerivAt (fun s => (upperNativeChart C).χ.symm (C.flow.flow s x))
      (ModelField.modelField (upperNativeChart C).k (upperNativeChart C).r₀
        ((upperNativeChart C).χ.symm (C.flow.flow t x))) t := by
  let hq : C.q ∈ ({C.p, C.q} : Finset (W U)) := by simp
  let d := upperNativeChart C
  obtain ⟨y, hy, he⟩ := ht
  have hyR : morseNorm 5 y ≤ d.R := hy.le.trans (C.strip.hrm C.q hq).2
  refine C.flow.hasDerivAt_symm_flow_of_pullback d ⟨y, d.mem_ball_of_le hyR, he⟩ ?_
  rw [← he, d.χ.left_inv (d.hsrc y hyR)]
  exact C.strip.model C.q hq y hy

omit [T2Space P] in
private theorem upperNativeChart_flow_scaling (C : NativePair S) {x : W U} {t : ℝ}
    (ht : t ≤ 0) (hstay : ∀ s ∈ Icc t 0, C.flow.flow s x ∈ upperNativeModelBall C) :
    ∃ l : ℝ, 0 < l ∧
      (upperNativeChart C).χ.symm (C.flow.flow t x) =
        recombine (upperNativeChart C).hk
          (l • negPart (upperNativeChart C).hk ((upperNativeChart C).χ.symm x))
          (l⁻¹ • posPart (upperNativeChart C).hk ((upperNativeChart C).χ.symm x)) := by
  let d := upperNativeChart C
  let γ : ℝ → Fin 5 → ℝ := fun s => d.χ.symm (C.flow.flow s x)
  have hγ : ∀ s ∈ Icc t 0, HasDerivAt γ (ModelField.modelField d.k d.r₀ (γ s)) s :=
    fun s hs => hasDerivAt_upperNativeChart_flow C (hstay s hs)
  have hγ0 : γ 0 = d.χ.symm x := by dsimp [γ]; rw [C.flow.flow_zero]
  have hΘ : ContinuousOn (fun s => ModelField.theta d.r₀ (γ s)) (Icc t 0) :=
    (ModelField.continuous_theta d.hr₀).comp_continuousOn (ModelField.continuousOn_curve hγ)
  let T : ℝ → ℝ := fun s => ModelField.theta d.r₀ (γ (projIcc t 0 ht s))
  have hT : Continuous T :=
    hΘ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s => Subtype.mem _
  have hTeq (s : ℝ) (hs : s ∈ Icc t 0) : T s = ModelField.theta d.r₀ (γ s) := by
    simp only [T, projIcc_of_mem ht hs]
  let F : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, T u
  have hF (s : ℝ) : HasDerivAt F (T s) s := (hT.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hu (s : ℝ) (hs : s ∈ Icc t 0) :
      HasDerivAt (fun s => Real.exp (-F s) • negPart d.hk (γ s)) 0 s := by
    convert ((hF s).neg.exp).smul (ModelField.hasDerivAt_negPart_curve d.hk hγ hs) using 1
    rw [hTeq s hs]
    module
  have hv (s : ℝ) (hs : s ∈ Icc t 0) :
      HasDerivAt (fun s => Real.exp (F s) • posPart d.hk (γ s)) 0 s := by
    convert ((hF s).exp).smul (ModelField.hasDerivAt_posPart_curve d.hk hγ hs) using 1
    rw [hTeq s hs]
    module
  have hu_eq := constant_of_has_deriv_right_zero (HasDerivAt.continuousOn hu)
    (fun s hs => (hu s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 0 (right_mem_Icc.mpr ht)
  have hv_eq := constant_of_has_deriv_right_zero (HasDerivAt.continuousOn hv)
    (fun s hs => (hv s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 0 (right_mem_Icc.mpr ht)
  simp only [hF0, hγ0, neg_zero, Real.exp_zero, one_smul] at hu_eq hv_eq
  refine ⟨Real.exp (F t), Real.exp_pos _, ?_⟩
  have hn : negPart d.hk (γ t) = Real.exp (F t) • negPart d.hk (d.χ.symm x) := by
    rw [hu_eq, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hp : posPart d.hk (γ t) = (Real.exp (F t))⁻¹ • posPart d.hk (d.χ.symm x) := by
    rw [hv_eq, smul_smul, ← Real.exp_neg, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  change γ t = _
  rw [← recombine_decompose d.hk (γ t), hn, hp]

omit [T2Space P] in
theorem upperModelLift_eq_chart_of_flow_stays (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) (hcq : cq < S.f C.q)
    {x : W U} (hx : x ∈ upperModelDomain C cq ρ)
    (hstay : ∀ s ∈ Icc (S.f x - cq) 0, C.flow.flow s x ∈ upperNativeModelBall C) :
    upperModelLift C cq x = (upperNativeChart C).χ.symm x := by
  let d := upperNativeChart C
  let hq : C.q ∈ ({C.p, C.q} : Finset (W U)) := by simp
  let y := d.χ.symm x
  let z := d.χ.symm (C.flow.π cq x)
  have hs : S.f x < cq := hx.1.1
  have ht : S.f x - cq ≤ 0 := sub_nonpos.mpr hs.le
  obtain ⟨l, hl, he⟩ := upperNativeChart_flow_scaling C ht hstay
  change z = recombine d.hk (l • negPart d.hk y) (l⁻¹ • posPart d.hk y) at he
  have hn : negPart d.hk z = l • negPart d.hk y := by rw [he, negPart_recombine]
  have hp : posPart d.hk z = l⁻¹ • posPart d.hk y := by rw [he, posPart_recombine]
  have hz : negPart d.hk z ≠ 0 := by
    obtain ⟨w, hw, hwe⟩ := hx.2
    change d.χ w = C.flow.π cq x at hwe
    change negPart d.hk (d.χ.symm (C.flow.π cq x)) ≠ 0
    rw [← hwe, d.χ.left_inv (d.hsrc w (hw.1.le.trans hρ))]
    exact hw.2
  have hy : negPart d.hk y ≠ 0 := by
    intro h
    exact hz (by rw [hn, h, smul_zero])
  have hcong := modelLift_congr d.hk (c₀ := S.f C.q) (s := S.f x) hz hy
    (by rw [hn, norm_smul, Real.norm_of_nonneg hl.le, mul_inv, smul_smul]
        congr 1; field_simp)
    (by rw [hn, hp, norm_smul, Real.norm_of_nonneg hl.le, smul_smul]
        congr 1; field_simp)
  have hxB := hstay 0 (right_mem_Icc.mpr ht)
  rw [C.flow.flow_zero] at hxB
  have hnf : S.f x = morseNormalForm d.hk (S.f C.q) y :=
    d.f_eq_nf_symm (C.strip.modelBall_subset_image_le C.q hq hxB)
  change modelLift d.hk (S.f C.q) (S.f x) z = y
  rw [hcong]
  have hself := (modelLift_spec d.hk (hs.trans hcq) hy).2.2.2
  rw [← hnf] at hself
  exact hself (hs.trans hcq)

/-- The core radius is half the original strip's model radius. -/
def upperNativeCore (C : NativePair S) : Set (W U) :=
  (upperNativeChart C).χ '' {y | morseNorm 5 y < C.strip.rm C.q (by simp) / 2}

omit [T2Space P] in
theorem isOpen_upperNativeCore (C : NativePair S) : IsOpen (upperNativeCore C) := by
  let hq : C.q ∈ ({C.p, C.q} : Finset (W U)) := by simp
  have hr : C.strip.rm C.q hq < (upperNativeChart C).R' := C.strip.rm_lt_R' C.q hq
  exact (upperNativeChart C).isOpen_image_of_lt
    (show C.strip.rm C.q hq / 2 ≤ (upperNativeChart C).R' by
      linarith [C.strip.rm_pos C.q hq])

omit [T2Space P] in
private theorem upperNativeCore_subset (C : NativePair S) :
    upperNativeCore C ⊆ (upperNativeChart C).χ '' {y | morseNorm 5 y ≤ (upperNativeChart C).R} := by
  let hq : C.q ∈ ({C.p, C.q} : Finset (W U)) := by simp
  apply image_mono
  intro y hy
  change morseNorm 5 y < C.strip.rm C.q hq / 2 at hy
  have hr : C.strip.rm C.q hq ≤ (upperNativeChart C).R := (C.strip.hrm C.q hq).2
  exact hy.le.trans (by linarith [C.strip.rm_pos C.q hq])

private theorem upperNativeCore_flow_stays (C : NativePair S) {cq : ℝ}
    (hc : cq ∈ Icc C.a C.b) (hcq : cq < S.f C.q) {x : W U}
    (hx : x ∈ upperNativeCore C) (hxc : S.f x < cq)
    (hreg : x ∈ C.flow.regularFlowDomain cq) :
    ∀ s ∈ Icc (S.f x - cq) 0, C.flow.flow s x ∈ upperNativeModelBall C := by
  let d := upperNativeChart C
  let hq : C.q ∈ ({C.p, C.q} : Finset (W U)) := by simp
  let R := C.strip.rm C.q hq
  let t := S.f x - cq
  let y := d.χ.symm x
  have ht : t ≤ 0 := sub_nonpos.mpr hxc.le
  have hR : 0 < R := C.strip.rm_pos C.q hq
  have hy : morseNorm 5 y < R / 2 := by
    obtain ⟨z, hz, hzχ⟩ := hx
    have hzR : morseNorm 5 z ≤ d.R := by
      change morseNorm 5 z < R / 2 at hz
      have hRR : R ≤ d.R := (C.strip.hrm C.q hq).2
      linarith
    change morseNorm 5 (d.χ.symm x) < R / 2
    rw [← hzχ, d.χ.left_inv (d.hsrc z hzR)]
    exact hz
  have hnf0 : S.f x = morseNormalForm d.hk (S.f C.q) y :=
    d.f_eq_nf_symm (upperNativeCore_subset C hx)
  let B := morseNorm 5 y ^ 2 - 2 * t
  have hyB : morseNorm 5 y ^ 2 ≤ B := by dsimp [B]; linarith
  have hB : B < R ^ 2 := by
    have hsq := pow_lt_pow_left₀ hy (ModelField.morseNorm_nonneg y) (n := 2) (by decide)
    rw [morseNormalForm_split] at hnf0
    have hsum := morseNorm_sq_eq_negPart_add_posPart d.hk y
    dsimp [B, t]
    nlinarith [sq_nonneg ‖posPart d.hk y‖]
  let K : Set (Fin 5 → ℝ) := {z | morseNorm 5 z ^ 2 ≤ B}
  have hK : K ⊆ {z | morseNorm 5 z < R} := fun z hz =>
    (pow_lt_pow_iff_left₀ (ModelField.morseNorm_nonneg z) hR.le two_ne_zero).mp
      ((show morseNorm 5 z ^ 2 ≤ B from hz).trans_lt hB)
  have hKle : K ⊆ {z | morseNorm 5 z ≤ R} := fun z hz =>
    (show morseNorm 5 z < R from hK hz).le
  have hKcompact : IsCompact (d.χ '' K) :=
    d.isCompact_image_of_subset
      ((isCompact_morseNorm_le R).of_isClosed_subset
        (isClosed_le (continuous_morseNorm.pow 2) continuous_const) hKle)
      (C.strip.rm_lt_R' C.q hq) hKle
  let Q : Set ℝ := (fun s => C.flow.flow s x) ⁻¹' (d.χ '' K)
  have hQ : IsClosed Q := hKcompact.isClosed.preimage (C.flow.integral x).continuous
  have hQ0 : (0 : ℝ) ∈ Q := by
    change C.flow.flow 0 x ∈ d.χ '' K
    rw [C.flow.flow_zero]
    exact d.mem_image_of_symm_mem
      (image_mono (fun z hz => d.mem_ball_of_le hz) (upperNativeCore_subset C hx)) hyB
  have hQmodel {u : ℝ} (hu : u ∈ Q) : C.flow.flow u x ∈ upperNativeModelBall C :=
    image_mono hK hu
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  have hlev {u : ℝ} (hu : u ∈ Icc t 0) : S.f (C.flow.flow u x) = S.f x - u := by
    apply C.flow.f_flow_eq_sub_of_mem_regularFlowDomain hf hc hreg u
    rwa [uIcc_of_ge ht]
  have hcover : Icc t 0 ⊆ Q := by
    have hmain := Icc_neg_subset_of_isClosed_of_step hQ (T := -t) hQ0
    rw [neg_neg] at hmain
    refine hmain fun s hs hknown => ?_
    have hsModel := hQmodel (hknown (left_mem_Icc.mpr hs.2))
    obtain ⟨δ, hδ, hδO⟩ := C.flow.exists_Icc_flow_mem_open (C.strip.isOpen_modelBall C.q hq) hsModel
    refine mem_nhdsLT_iff_exists_Ico_subset.mpr
      ⟨max (s - δ) t, max_lt (by linarith) hs.1, fun u hu => ?_⟩
    have htu : t ≤ u := (le_max_right _ _).trans hu.1
    have hu0 : u ≤ 0 := hu.2.le.trans hs.2
    have hODE (v : ℝ) (hv : v ∈ Icc u 0) : C.flow.flow v x ∈ upperNativeModelBall C := by
      by_cases hv' : s ≤ v
      · exact hQmodel (hknown ⟨hv', hv.2⟩)
      · exact hδO v ⟨(le_max_left _ _).trans (hu.1.trans hv.1), by linarith⟩
    let γ : ℝ → Fin 5 → ℝ := fun v => d.χ.symm (C.flow.flow v x)
    have hγ v hv : HasDerivAt γ (ModelField.modelField d.k d.r₀ (γ v)) v :=
      hasDerivAt_upperNativeChart_flow C (hODE v hv)
    have hγ0 : γ 0 = y := by dsimp [γ, y]; rw [C.flow.flow_zero]
    have hm := ModelField.normSq_negPart_monotoneOn d.hk d.hr₀ hγ
      (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0) hu0
    change ‖negPart d.hk (γ u)‖ ^ 2 ≤ ‖negPart d.hk (γ 0)‖ ^ 2 at hm
    rw [hγ0] at hm
    have huM := hODE u (left_mem_Icc.mpr hu0)
    have hn := d.f_eq_nf_symm (C.strip.modelBall_subset_image_le C.q hq huM)
    change S.f (C.flow.flow u x) = morseNormalForm d.hk (S.f C.q) (γ u) at hn
    rw [hlev ⟨htu, hu0⟩, morseNormalForm_split] at hn
    change C.flow.flow u x ∈ d.χ '' K
    refine d.mem_image_of_symm_mem (C.strip.modelBall_subset_image_ball C.q hq huM) ?_
    change morseNorm 5 (γ u) ^ 2 ≤ B
    rw [morseNorm_sq_eq_negPart_add_posPart d.hk]
    have hySplit := morseNorm_sq_eq_negPart_add_posPart d.hk y
    rw [morseNormalForm_split] at hnf0
    dsimp [B]
    linarith
  exact fun s hs => hQmodel (hcover hs)

theorem upperModelLift_eq_chart_on_core (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) (hc : cq ∈ Icc C.a C.b) (hcq : cq < S.f C.q)
    {x : W U} (hx : x ∈ upperNativeCore C) (hxt : x ∈ upperModelDomain C cq ρ) :
    upperModelLift C cq x = (upperNativeChart C).χ.symm x :=
  upperModelLift_eq_chart_of_flow_stays C hρ hcq hxt
    (upperNativeCore_flow_stays C hc hcq hx hxt.1.1 hxt.1.2)

def upperExtendedModelDomain (C : NativePair S) (cq ρ : ℝ) : Set (W U) :=
  upperNativeCore C ∪ upperModelDomain C cq ρ

def upperExtendedModelChart (C : NativePair S) (cq : ℝ) (x : W U) : Fin 5 → ℝ :=
  if x ∈ upperNativeCore C then (upperNativeChart C).χ.symm x else upperModelLift C cq x

theorem upperExtendedModelChart_on_tube (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) (hc : cq ∈ Icc C.a C.b) (hcq : cq < S.f C.q)
    {x : W U} (hx : x ∈ upperModelDomain C cq ρ) :
    upperExtendedModelChart C cq x = upperModelLift C cq x := by
  by_cases hy : x ∈ upperNativeCore C
  · rw [upperExtendedModelChart, ite_eq_left hy, upperModelLift_eq_chart_on_core C hρ hc hcq hy hx]
  · simp only [upperExtendedModelChart, ite_eq_right hy]

theorem isOpen_upperExtendedModelDomain (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) : IsOpen (upperExtendedModelDomain C cq ρ) :=
  (isOpen_upperNativeCore C).union (isOpen_upperModelDomain C hρ)

theorem contMDiffOn_upperExtendedModelChart (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) (hc : cq ∈ Icc C.a C.b) (hcq : cq < S.f C.q) :
    ContMDiffOn fiveModel 𝓘(ℝ, Fin 5 → ℝ) ∞
      (upperExtendedModelChart C cq) (upperExtendedModelDomain C cq ρ) := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  rcases hx with hx | hx
  · have h := (upperNativeChart C).contMDiffAt_symm
      (image_mono (fun _ hy => (upperNativeChart C).mem_ball_of_le hy) (upperNativeCore_subset C hx))
    apply h.congr_of_eventuallyEq
    filter_upwards [(isOpen_upperNativeCore C).mem_nhds hx] with z hz
    simp only [upperExtendedModelChart, ite_eq_left hz]
  · have h := (contMDiffOn_upperModelLift C hρ hcq).contMDiffAt
      ((isOpen_upperModelDomain C hρ).mem_nhds hx)
    apply h.congr_of_eventuallyEq
    filter_upwards [(isOpen_upperModelDomain C hρ).mem_nhds hx] with z hz
    exact upperExtendedModelChart_on_tube C hρ hc hcq hz

theorem upperExtendedModelChart_height (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) (hc : cq ∈ Icc C.a C.b) (hcq : cq < S.f C.q)
    {x : W U} (hx : x ∈ upperExtendedModelDomain C cq ρ) :
    morseNormalForm (upperNativeChart C).hk (S.f C.q) (upperExtendedModelChart C cq x) = S.f x := by
  rcases hx with hx | hx
  · rw [upperExtendedModelChart, ite_eq_left hx]
    exact ((upperNativeChart C).f_eq_nf_symm (upperNativeCore_subset C hx)).symm
  · rw [upperExtendedModelChart_on_tube C hρ hc hcq hx]
    exact upperModelLift_height C hρ hcq hx

end Poincare4D.B2S
