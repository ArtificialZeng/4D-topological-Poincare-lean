import B2SOriginalLowerModelSection
import B2SOriginalLowerModelCoordinates

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap LowerModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

def lowerExtendedModelDomain (C : NativePair S) (cp ρ : ℝ) : Set (W U) :=
  lowerNativeModelBall C ∪ lowerModelDomain C cp ρ

def lowerExtendedModelChart (C : NativePair S) (cp : ℝ) (x : W U) : Fin 5 → ℝ :=
  if x ∈ lowerNativeModelBall C then (lowerChart C).χ.symm x else lowerModelLift C cp x

theorem lowerExtendedModelChart_on_tube (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) (hc : cp ∈ Icc C.a C.b) (hcp : S.f C.p < cp)
    {x : W U} (hx : x ∈ lowerModelDomain C cp ρ) :
    lowerExtendedModelChart C cp x = lowerModelLift C cp x := by
  by_cases hy : x ∈ lowerNativeModelBall C
  · rw [lowerExtendedModelChart, ite_eq_left hy, lowerModelLift_eq_chart C hρ hc hcp hy hx]
  · simp only [lowerExtendedModelChart, ite_eq_right hy]

theorem isOpen_lowerExtendedModelDomain (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) : IsOpen (lowerExtendedModelDomain C cp ρ) :=
  (isOpen_lowerNativeModelBall C).union (isOpen_lowerModelDomain C hρ)

theorem contMDiffOn_lowerExtendedModelChart (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) (hc : cp ∈ Icc C.a C.b) (hcp : S.f C.p < cp) :
    ContMDiffOn fiveModel 𝓘(ℝ, Fin 5 → ℝ) ∞
      (lowerExtendedModelChart C cp) (lowerExtendedModelDomain C cp ρ) := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  rcases hx with hx | hx
  · have h := (lowerChart C).contMDiffAt_symm
      (image_mono (fun _ hy => (lowerChart C).mem_ball_of_le hy) (C.strip.modelBall_subset_image_le C.p (lower_mem C) hx))
    apply h.congr_of_eventuallyEq
    filter_upwards [(isOpen_lowerNativeModelBall C).mem_nhds hx] with z hz
    simp only [lowerExtendedModelChart, ite_eq_left hz]
  · have h := (contMDiffOn_lowerModelLift C hρ hcp).contMDiffAt
      ((isOpen_lowerModelDomain C hρ).mem_nhds hx)
    apply h.congr_of_eventuallyEq
    filter_upwards [(isOpen_lowerModelDomain C hρ).mem_nhds hx] with z hz
    exact lowerExtendedModelChart_on_tube C hρ hc hcp hz

theorem lowerExtendedModelChart_height (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) (hc : cp ∈ Icc C.a C.b) (hcp : S.f C.p < cp)
    {x : W U} (hx : x ∈ lowerExtendedModelDomain C cp ρ) :
    morseNormalForm (lowerChart C).hk (S.f C.p) (lowerExtendedModelChart C cp x) = S.f x := by
  rcases hx with hx | hx
  · rw [lowerExtendedModelChart, ite_eq_left hx]
    exact ((lowerChart C).f_eq_nf_symm (C.strip.modelBall_subset_image_le C.p (lower_mem C) hx)).symm
  · rw [lowerExtendedModelChart_on_tube C hρ hc hcp hx]
    exact lowerModelLift_height C hρ hcp hx

theorem lowerExtendedModelChart_field (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) (hc : cp ∈ Icc C.a C.b) (hcp : S.f C.p < cp)
    {x : W U} (hx : x ∈ lowerExtendedModelDomain C cp ρ)
    (hbig : x ∉ lowerNativeModelBall C →
      (lowerChart C).r₀ / 2 ≤ morseNorm 5 (lowerExtendedModelChart C cp x)) :
    mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) (lowerExtendedModelChart C cp) x (C.strip.V x) =
      ModelField.modelField (lowerChart C).k (lowerChart C).r₀
        (lowerExtendedModelChart C cp x) := by
  let d := lowerChart C
  let hp := lower_mem C
  by_cases hxB : x ∈ lowerNativeModelBall C
  · have hev : lowerExtendedModelChart C cp =ᶠ[𝓝 x] d.χ.symm := by
      filter_upwards [(isOpen_lowerNativeModelBall C).mem_nhds hxB] with z hz
      simp only [lowerExtendedModelChart, ite_eq_left hz, d]
    have hxV : lowerExtendedModelChart C cp x = d.χ.symm x := hev.eq_of_nhds
    obtain ⟨y, hy, hey⟩ := hxB
    have hr : morseNorm 5 y < C.strip.rm C.p hp := hy
    have hyR : morseNorm 5 y ≤ d.R := hr.le.trans (C.strip.hrm C.p hp).2
    have hs := (d.mdifferentiableAt_symm ⟨y, d.mem_ball_of_le hyR, hey⟩).hasMFDerivAt
    have hder := (hs.congr_of_eventuallyEq_abuse hev).mfderiv
    rw [hder, hxV, ← hey, d.χ.left_inv (d.hsrc y hyR)]
    exact C.strip.model C.p hp y hr
  · have hxT : x ∈ lowerModelDomain C cp ρ := hx.resolve_left hxB
    have hev : lowerExtendedModelChart C cp =ᶠ[𝓝 x] lowerModelLift C cp := by
      filter_upwards [(isOpen_lowerModelDomain C hρ).mem_nhds hxT] with z hz
      exact lowerExtendedModelChart_on_tube C hρ hc hcp hz
    have hQ := ((contMDiffOn_lowerModelLift C hρ hcp).contMDiffAt
      ((isOpen_lowerModelDomain C hρ).mem_nhds hxT)).mdifferentiableAt (by simp)
    have hder := (hQ.hasMFDerivAt.congr_of_eventuallyEq_abuse hev).mfderiv
    rw [hder, hev.eq_of_nhds]
    exact lowerModelLift_mfderiv C hρ hcp hxT (by simpa only [hev.eq_of_nhds] using hbig hxB)

/-- The section found in the original ring lies on the very ray obtained
from the actual late lower tail. -/
theorem lowerSection_on_tail_ray (X : OneCrossing C) (B : OriginalLowerModelSection X)
    (T : OriginalLowerTail X) :
    lowerCoordinates X B.τ = recombine (lowerChart C).hk 0 (B.r • lowerDirection X T.T) ∧
    B.cp = S.f C.p + B.r ^ 2 / 2 := by
  let d := lowerChart C
  let x := X.gamma B.τ
  let t := max (T.T - B.τ) 0
  let y := lowerCoordinates X B.τ
  have ht : 0 ≤ t := le_max_right _ _
  have htime : T.T ≤ t + B.τ := by linarith [le_max_left (T.T - B.τ) (0 : ℝ)]
  have hxR : B.ρ ≤ d.R := B.radius_le
  have hxB : x ∈ d.χ '' Metric.ball 0 d.R' := by
    obtain ⟨z, hz, he⟩ := B.section_in_chart
    exact ⟨z, d.mem_ball_of_le (hz.1.le.trans hxR), he⟩
  have hxy : d.χ y = x := d.symm_image_eq hxB
  have hyn : morseNorm 5 y = B.r := B.section_radius
  have hrp : 0 < B.r := d.hr₀.trans B.ring_lower
  have hylt : morseNorm 5 y < C.strip.rm C.p (lower_mem C) := by
    rw [hyn]
    linarith [B.ring_upper, C.strip.rm_pos C.p (lower_mem C)]
  have hxM : x ∈ lowerNativeModelBall C := ⟨y, hylt, hxy⟩
  have hheight (s : ℝ) (_ : s ∈ Icc 0 t) : S.f C.p ≤ S.f (C.flow.flow s x) := by
    rw [show C.flow.flow s x = X.gamma (s + B.τ) from (X.orbit s B.τ).symm]
    exact (originalOrbit_strict_heights X (s + B.τ)).1.le
  obtain ⟨l, hl, hscale⟩ := lowerChart_flow_scaling C ht (lowerChart_flow_stays C hxM ht hheight)
  have hscale' : lowerCoordinates X (t + B.τ) =
      recombine d.hk (l • negPart d.hk y) (l⁻¹ • posPart d.hk y) := by
    simpa only [lowerCoordinates, X.orbit, x, y] using hscale
  have hneg : negPart d.hk y = 0 := by
    have h := T.negative_zero (t + B.τ) htime
    rw [hscale', ModelField.negPart_recombine] at h
    exact (smul_eq_zero.mp h).resolve_left hl.ne'
  have hp1 : posPart d.hk (lowerCoordinates X (t + B.τ)) =
      lowerRadius X T.T (t + B.τ) • lowerDirection X T.T := by
    rw [(T.ray _ htime).2.1, ModelField.posPart_recombine]
  rw [hscale', ModelField.posPart_recombine] at hp1
  let a := l * lowerRadius X T.T (t + B.τ)
  have ha : 0 < a := mul_pos hl (T.ray _ htime).1
  have hpos : posPart d.hk y = a • lowerDirection X T.T := by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin (5 - d.k)) => l • z) hp1
    simpa only [smul_smul, mul_inv_cancel₀ hl.ne', one_smul, a] using h
  have hn : ‖posPart d.hk y‖ = a := by
    rw [hpos, norm_smul, Real.norm_eq_abs, abs_of_pos ha, T.direction_unit, mul_one]
  have hs := morseNorm_sq_eq_negPart_add_posPart d.hk y
  rw [hyn, hneg, norm_zero, hn] at hs
  have he : B.r = a := le_antisymm
    ((pow_le_pow_iff_left₀ hrp.le ha.le two_ne_zero).mp (by linarith))
    ((pow_le_pow_iff_left₀ ha.le hrp.le two_ne_zero).mp (by linarith))
  constructor
  · change y = _
    rw [he, ← hpos, ← hneg, recombine_decompose]
  · have hn := d.f_eq_nf_symm (C.strip.modelBall_subset_image_le C.p (lower_mem C) hxM)
    change S.f x = morseNormalForm d.hk (S.f C.p) y at hn
    rw [morseNormalForm_split, hneg, norm_zero, ‹‖posPart d.hk y‖ = a›, ← he] at hn
    have hh : S.f x = B.cp := B.section_height
    linarith

omit [T2Space P] in
theorem OriginalLowerModelSection.cut_regular (X : OneCrossing C) (B : OriginalLowerModelSection X)
    {x : W U} (hx : S.f x = B.cp) : ¬ IsCriticalPointAt nativeModel S.f x := by
  intro hc
  have hm : S.f x ∈ Ioo C.a C.b := hx ▸ B.cut_mem
  rcases (X.critical_exact x hm).mp hc with rfl | rfl
  · exact B.cut_lower.ne hx
  · exact B.cut_upper.ne hx.symm

private theorem lowerModelLift_ring_bound (X : OneCrossing C) (B : OriginalLowerModelSection X)
    (T : OriginalLowerTail X) {x : W U} (hx : x ∈ lowerModelDomain C B.cp B.ρ) :
    (lowerChart C).r₀ / 2 ≤ morseNorm 5 (lowerModelLift C B.cp x) := by
  let d := lowerChart C
  let z := lowerModelLift C B.cp x
  have hn := lowerModelLift_height C B.radius_le B.cut_lower hx
  have hs := morseNorm_sq_eq_negPart_add_posPart d.hk z
  have hc := (lowerSection_on_tail_ray X B T).2
  have hx' : B.cp < S.f x := hx.1.1
  rw [morseNormalForm_split] at hn
  have hpos : B.r ^ 2 < morseNorm 5 z ^ 2 :=
    by linarith [sq_nonneg ‖negPart d.hk z‖]
  have hr : 0 < B.r := d.hr₀.trans B.ring_lower
  have hlt := (pow_lt_pow_iff_left₀ hr.le (ModelField.morseNorm_nonneg z) two_ne_zero).mp hpos
  linarith [B.ring_lower, d.hr₀]

/-- The original lower potential continued with the same tail direction. -/
def lowerTubePotential (X : OneCrossing C) (B : OriginalLowerModelSection X)
    (T : OriginalLowerTail X) (η : ℝ) : W U → ℝ :=
  lowerQuad X T.T η ∘ lowerExtendedModelChart C B.cp

theorem lowerTubePotential_rate (X : OneCrossing C) (B : OriginalLowerModelSection X)
    (T : OriginalLowerTail X) (η : ℝ) {x : W U}
    (hx : x ∈ lowerExtendedModelDomain C B.cp B.ρ) :
    dfV fiveModel (lowerTubePotential X B T η) C.strip.V x =
      lowerQuadRate X T.T η (lowerExtendedModelChart C B.cp x) := by
  let G := lowerExtendedModelChart C B.cp
  let Q := lowerQuad X T.T η
  have hc : B.cp ∈ Icc C.a C.b := Ioo_subset_Icc_self B.cut_mem
  have hg : MDifferentiableAt fiveModel 𝓘(ℝ,Fin 5 → ℝ) G x :=
    ((contMDiffOn_lowerExtendedModelChart C B.radius_le hc B.cut_lower).contMDiffAt
      ((isOpen_lowerExtendedModelDomain C B.radius_le).mem_nhds hx)).mdifferentiableAt (by simp)
  have hq : MDifferentiableAt 𝓘(ℝ,Fin 5 → ℝ) 𝓘(ℝ,ℝ) Q (G x) :=
    ((lowerQuad_contDiff X T.T η).differentiable (by simp) (G x)).mdifferentiableAt
  have hf := lowerExtendedModelChart_field C B.radius_le hc B.cut_lower hx (fun hn => by
    have ht := hx.resolve_left hn
    rw [lowerExtendedModelChart_on_tube C B.radius_le hc B.cut_lower ht]
    exact lowerModelLift_ring_bound X B T ht)
  have h := mfderiv_comp x hq hg
  rw [mfderiv_eq_fderiv] at h
  have hv := DFunLike.congr_fun h (C.strip.V x)
  change (mfderiv fiveModel 𝓘(ℝ,ℝ) (Q ∘ G) x) (C.strip.V x) =
    (fderiv ℝ Q (G x)) (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) G x (C.strip.V x)) at hv
  rw [show mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) G x (C.strip.V x) = _ from hf] at hv
  exact hv.trans (lowerQuad_model_deriv X T.T η (G x))

/-- Certified lower continuation of the exact original crossing. -/
structure OriginalLowerModelTube (X : OneCrossing C) where
  sectionData : OriginalLowerModelSection X
  tail : OriginalLowerTail X
  index : (lowerChart C).k = Index S C.p
  cut_regular : ∀ x : W U, S.f x = sectionData.cp → ¬ IsCriticalPointAt nativeModel S.f x
  anchor_ray : lowerCoordinates X sectionData.τ =
    recombine (lowerChart C).hk 0 (sectionData.r • lowerDirection X tail.T)
  anchor_height : sectionData.cp = S.f C.p + sectionData.r ^ 2 / 2
  chart : OpenPartialHomeomorph (W U) (Fin 5 → ℝ)
  chart_source : chart.source = lowerModelDomain C sectionData.cp sectionData.ρ
  chart_target : chart.target = lowerModelTarget C sectionData.cp sectionData.ρ
  chart_forward : (chart : W U → Fin 5 → ℝ) = lowerModelLift C sectionData.cp
  chart_inverse : (chart.symm : (Fin 5 → ℝ) → W U) = lowerModelInverse C sectionData.cp
  smooth : ContMDiffOn fiveModel 𝓘(ℝ,Fin 5 → ℝ) ∞ chart chart.source
  inverse_smooth : ContMDiffOn 𝓘(ℝ,Fin 5 → ℝ) fiveModel ∞ chart.symm chart.target
  overlap : EqOn (lowerModelLift C sectionData.cp) (lowerChart C).χ.symm
    (lowerNativeModelBall C ∩ lowerModelDomain C sectionData.cp sectionData.ρ)
  flow_transport : ∀ x t,
    (∀ u ∈ uIcc 0 t, C.flow.flow u x ∈ lowerModelDomain C sectionData.cp sectionData.ρ) →
    S.f (C.flow.flow t x) = S.f x - t ∧
      C.flow.π sectionData.cp (C.flow.flow t x) = C.flow.π sectionData.cp x ∧
      lowerModelLift C sectionData.cp (C.flow.flow t x) =
        modelLift (lowerChart C).hk (S.f C.p) (S.f x - t)
          ((lowerChart C).χ.symm (C.flow.π sectionData.cp x))
  field : ∀ x ∈ lowerModelDomain C sectionData.cp sectionData.ρ,
    mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) (lowerModelLift C sectionData.cp) x (C.strip.V x) =
      ModelField.modelField (lowerChart C).k (lowerChart C).r₀ (lowerModelLift C sectionData.cp x)
  extension_smooth : ContMDiffOn fiveModel 𝓘(ℝ,Fin 5 → ℝ) ∞
    (lowerExtendedModelChart C sectionData.cp) (lowerExtendedModelDomain C sectionData.cp sectionData.ρ)
  extension_height : ∀ x ∈ lowerExtendedModelDomain C sectionData.cp sectionData.ρ,
    morseNormalForm (lowerChart C).hk (S.f C.p) (lowerExtendedModelChart C sectionData.cp x) = S.f x
  extension_field : ∀ x ∈ lowerExtendedModelDomain C sectionData.cp sectionData.ρ,
    mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) (lowerExtendedModelChart C sectionData.cp) x (C.strip.V x) =
      ModelField.modelField (lowerChart C).k (lowerChart C).r₀ (lowerExtendedModelChart C sectionData.cp x)
  potential_rate : ∀ η, ∀ x ∈ lowerExtendedModelDomain C sectionData.cp sectionData.ρ,
    dfV fiveModel (lowerTubePotential X sectionData tail η) C.strip.V x =
      lowerQuadRate X tail.T η (lowerExtendedModelChart C sectionData.cp x)

theorem exists_originalLowerModelTube (X : OneCrossing C) : Nonempty (OriginalLowerModelTube X) := by
  obtain ⟨B⟩ := exists_originalLowerModelSection X
  obtain ⟨T⟩ := exists_originalLowerTail X
  have hc : B.cp ∈ Icc C.a C.b := Ioo_subset_Icc_self B.cut_mem
  have hRay := lowerSection_on_tail_ray X B T
  exact ⟨{
    sectionData := B
    tail := T
    index := lowerChart_index C
    cut_regular := fun _ hx => B.cut_regular X hx
    anchor_ray := hRay.1
    anchor_height := hRay.2
    chart := lowerModelTubeChart C B.radius_le hc B.cut_lower
    chart_source := rfl
    chart_target := rfl
    chart_forward := rfl
    chart_inverse := rfl
    smooth := contMDiffOn_lowerModelLift C B.radius_le B.cut_lower
    inverse_smooth := contMDiffOn_lowerModelInverse C B.radius_le B.cut_lower
    overlap := fun _ hx => lowerModelLift_eq_chart C B.radius_le hc B.cut_lower hx.1 hx.2
    flow_transport := fun _ _ hs => lowerModelLift_flow C hs
    field := fun _ hx => lowerModelLift_mfderiv C B.radius_le B.cut_lower hx
      (lowerModelLift_ring_bound X B T hx)
    extension_smooth := contMDiffOn_lowerExtendedModelChart C B.radius_le hc B.cut_lower
    extension_height := fun _ hx => lowerExtendedModelChart_height C B.radius_le hc B.cut_lower hx
    extension_field := fun _ hx => lowerExtendedModelChart_field C B.radius_le hc B.cut_lower hx (fun hn => by
      have ht := hx.resolve_left hn
      rw [lowerExtendedModelChart_on_tube C B.radius_le hc B.cut_lower ht]
      exact lowerModelLift_ring_bound X B T ht)
    potential_rate := fun η _ hx => lowerTubePotential_rate X B T η hx }⟩

omit [T2Space P] in
theorem OriginalLowerModelTube.anchor_unit (X : OneCrossing C) (B : OriginalLowerModelTube X) :
    dfV fiveModel S.f C.strip.V (X.gamma B.sectionData.τ) = -1 := by
  apply C.strip.dfV_eq_neg_one_of_mem_unitRegion
  refine ⟨B.sectionData.section_height.symm ▸ Ioo_subset_Icc_self B.sectionData.cut_mem,
    fun p hp hsmall => ?_⟩
  have h := B.sectionData.section_regular.2 0 left_mem_uIcc p hp
  rw [C.flow.flow_zero] at h
  exact h (C.strip.smallBall_subset_closedSmallBall p hp hsmall)

/-- The literal field identity in the original native model of the carrier. -/
theorem OriginalLowerModelTube.native_field (X : OneCrossing C) (B : OriginalLowerModelTube X)
    {x : W U} (hx : x ∈ lowerExtendedModelDomain C B.sectionData.cp B.sectionData.ρ) :
    mfderiv nativeModel 𝓘(ℝ,Fin 5 → ℝ) (lowerExtendedModelChart C B.sectionData.cp) x
        (toNativeField C.strip.V x) =
      ModelField.modelField (lowerChart C).k (lowerChart C).r₀
        (lowerExtendedModelChart C B.sectionData.cp x) := by
  let G := lowerExtendedModelChart C B.sectionData.cp
  have hopen := isOpen_lowerExtendedModelDomain C (cp := B.sectionData.cp) B.sectionData.radius_le
  have h₅ : MDifferentiableAt fiveModel 𝓘(ℝ,Fin 5 → ℝ) G x :=
    (B.extension_smooth.contMDiffAt (hopen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt nativeModel fiveModel (modelChange U) x :=
    ((modelChange U).contMDiff x).mdifferentiableAt (by simp)
  have hn : MDifferentiableAt nativeModel 𝓘(ℝ,Fin 5 → ℝ) G x :=
    MDifferentiableAt.comp (g := G) x h₅ hc
  have h : mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) G x =
      (mfderiv nativeModel 𝓘(ℝ,Fin 5 → ℝ) G x).comp
        (mfderiv fiveModel nativeModel (modelChange U).symm x) :=
    mfderiv_comp x hn (((modelChange U).symm.contMDiff x).mdifferentiableAt (by simp))
  exact (DFunLike.congr_fun h (C.strip.V x)).symm.trans (B.extension_field x hx)

omit [T2Space P] in
theorem OriginalLowerModelTube.potential_strict (X : OneCrossing C) (B : OriginalLowerModelTube X)
    {x : W U} (hx : x ∈ lowerExtendedModelDomain C B.sectionData.cp B.sectionData.ρ)
    {η : ℝ} (hη : 0 < η)
    (hn : negPart (lowerChart C).hk (lowerExtendedModelChart C B.sectionData.cp x) ≠ 0 ∨
      lowerPerp X B.tail.T (lowerExtendedModelChart C B.sectionData.cp x) ≠ 0) :
    0 < dfV fiveModel (lowerTubePotential X B.sectionData B.tail η) C.strip.V x := by
  rw [B.potential_rate η x hx]
  exact lowerQuad_rate_pos X B.tail.T hη hn

/-- Bind the lower continuation and the original escape and no-return
certificates on the same literal crossing. -/
theorem exists_originalLowerModelTube_safe (X : OneCrossing C)
    (hclear : closure (range X.gamma) ⊆ interior Z.carrier \ closure D.N) :
    ∃ B : OriginalLowerModelTube X,
      dfV fiveModel S.f C.strip.V (X.gamma B.sectionData.τ) = -1 ∧
      OriginalCrossingEscape X ∧ OriginalCrossingNoReturn X (interior Z.carrier \ closure D.N) := by
  obtain ⟨B⟩ := exists_originalLowerModelTube X
  exact ⟨B, B.anchor_unit X, originalCrossingEscape_holds X, original_noReturn_safeRoom X hclear⟩

end Poincare4D.B2S
