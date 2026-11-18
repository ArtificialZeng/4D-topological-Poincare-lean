import B2SOriginalUpperModelSection
import B2SOriginalUpperModelGlue
import B2SOriginalUpperModelCoordinates

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

theorem upperExtendedModelChart_field (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) (hc : cq ∈ Icc C.a C.b) (hcq : cq < S.f C.q)
    {x : W U} (hx : x ∈ upperExtendedModelDomain C cq ρ)
    (hbig : x ∉ upperNativeCore C →
      (upperNativeChart C).r₀ / 2 ≤ morseNorm 5 (upperExtendedModelChart C cq x)) :
    mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) (upperExtendedModelChart C cq) x (C.strip.V x) =
      ModelField.modelField (upperNativeChart C).k (upperNativeChart C).r₀
        (upperExtendedModelChart C cq x) := by
  let d := upperNativeChart C
  let hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
  by_cases hxB : x ∈ upperNativeCore C
  · have hev : upperExtendedModelChart C cq =ᶠ[𝓝 x] d.χ.symm := by
      filter_upwards [(isOpen_upperNativeCore C).mem_nhds hxB] with z hz
      simp only [upperExtendedModelChart, ite_eq_left hz, d]
    have hxV : upperExtendedModelChart C cq x = d.χ.symm x := hev.eq_of_nhds
    obtain ⟨y, hy, hey⟩ := hxB
    have hr : morseNorm 5 y < C.strip.rm C.q hq := by
      have hy' : morseNorm 5 y < C.strip.rm C.q hq / 2 := hy
      linarith [C.strip.rm_pos C.q hq]
    have hyR : morseNorm 5 y ≤ d.R := hr.le.trans (C.strip.hrm C.q hq).2
    have hs := (d.mdifferentiableAt_symm ⟨y, d.mem_ball_of_le hyR, hey⟩).hasMFDerivAt
    have hder := (hs.congr_of_eventuallyEq_abuse hev).mfderiv
    rw [hder, hxV, ← hey, d.χ.left_inv (d.hsrc y hyR)]
    exact C.strip.model C.q hq y hr
  · have hxT : x ∈ upperModelDomain C cq ρ := hx.resolve_left hxB
    have hev : upperExtendedModelChart C cq =ᶠ[𝓝 x] upperModelLift C cq := by
      filter_upwards [(isOpen_upperModelDomain C hρ).mem_nhds hxT] with z hz
      exact upperExtendedModelChart_on_tube C hρ hc hcq hz
    have hQ := ((contMDiffOn_upperModelLift C hρ hcq).contMDiffAt
      ((isOpen_upperModelDomain C hρ).mem_nhds hxT)).mdifferentiableAt (by simp)
    have hder := (hQ.hasMFDerivAt.congr_of_eventuallyEq_abuse hev).mfderiv
    rw [hder, hev.eq_of_nhds]
    exact upperModelLift_mfderiv C hρ hcq hxT (by simpa only [hev.eq_of_nhds] using hbig hxB)

/-- An open upper chart along the original crossing, together with its literal lift,
actual inverse, original field law, and smooth extension across the original chart. -/
structure OriginalUpperModelTube (X : OneCrossing C) where
  cq : ℝ
  ρ : ℝ
  τ : ℝ
  δ : ℝ
  cut_mem : cq ∈ Ioo C.a C.b
  cut_lt : cq < S.f C.q
  radius_pos : 0 < ρ
  radius_le : ρ ≤ (upperNativeChart C).R
  time_pos : 0 < δ
  section_height : S.f (X.gamma τ) = cq
  section_regular : X.gamma τ ∈ C.flow.regularFlowDomain cq
  section_in_chart : X.gamma τ ∈ (upperNativeChart C).χ '' upperModelPatch C ρ
  orbit : ∀ t ∈ Ioo 0 δ,
    X.gamma (t + τ) ∈ upperModelDomain C cq ρ ∧
    X.gamma (t + τ) ∈ upperNativeCore C ∧
    C.flow.π cq (X.gamma (t + τ)) = X.gamma τ
  index : (upperNativeChart C).k = Index S C.q
  chart : OpenPartialHomeomorph (W U) (Fin 5 → ℝ)
  chart_source : chart.source = upperModelDomain C cq ρ
  chart_target : chart.target = upperModelTarget C cq ρ
  chart_forward : (chart : W U → Fin 5 → ℝ) = upperModelLift C cq
  chart_inverse : (chart.symm : (Fin 5 → ℝ) → W U) = upperModelInverse C cq
  smooth : ContMDiffOn fiveModel 𝓘(ℝ, Fin 5 → ℝ) ∞ chart chart.source
  inverse_smooth : ContMDiffOn 𝓘(ℝ, Fin 5 → ℝ) fiveModel ∞ chart.symm chart.target
  normal_height : ∀ x ∈ upperModelDomain C cq ρ,
    morseNormalForm (upperNativeChart C).hk (S.f C.q) (upperModelLift C cq x) = S.f x
  flow_transport : ∀ x t, (∀ u ∈ uIcc 0 t, C.flow.flow u x ∈ upperModelDomain C cq ρ) →
    S.f (C.flow.flow t x) = S.f x - t ∧ C.flow.π cq (C.flow.flow t x) = C.flow.π cq x ∧
    upperModelLift C cq (C.flow.flow t x) =
      modelLift (upperNativeChart C).hk (S.f C.q) (S.f x - t)
        ((upperNativeChart C).χ.symm (C.flow.π cq x))
  field : ∀ x ∈ upperModelDomain C cq ρ, (upperNativeChart C).r₀ / 2 ≤ morseNorm 5 (upperModelLift C cq x) →
    mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) (upperModelLift C cq) x (C.strip.V x) =
      ModelField.modelField (upperNativeChart C).k (upperNativeChart C).r₀ (upperModelLift C cq x)
  core_compatibility : EqOn (upperModelLift C cq) (upperNativeChart C).χ.symm
    (upperNativeCore C ∩ upperModelDomain C cq ρ)
  extension_smooth : ContMDiffOn fiveModel 𝓘(ℝ, Fin 5 → ℝ) ∞
    (upperExtendedModelChart C cq) (upperExtendedModelDomain C cq ρ)
  extension_height : ∀ x ∈ upperExtendedModelDomain C cq ρ,
    morseNormalForm (upperNativeChart C).hk (S.f C.q) (upperExtendedModelChart C cq x) = S.f x
  extension_field : ∀ x ∈ upperExtendedModelDomain C cq ρ,
    (x ∉ upperNativeCore C → (upperNativeChart C).r₀ / 2 ≤ morseNorm 5 (upperExtendedModelChart C cq x)) →
    mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) (upperExtendedModelChart C cq) x (C.strip.V x) =
      ModelField.modelField (upperNativeChart C).k (upperNativeChart C).r₀ (upperExtendedModelChart C cq x)

/-- The original adjacent-index crossing supplies the actual cut and chart. -/
theorem exists_originalUpperModelTube (X : OneCrossing C) : Nonempty (OriginalUpperModelTube X) := by
  obtain ⟨cq, ρ, τ, δ, hc, hcq, hρpos, hρ, hδ, hsec, hreg, hpatch, hgamma⟩ :=
    exists_originalUpperModelSection X
  have hc' : cq ∈ Icc C.a C.b := ⟨hc.1.le, hc.2.le⟩
  exact ⟨{
    cq := cq
    ρ := ρ
    τ := τ
    δ := δ
    cut_mem := hc
    cut_lt := hcq
    radius_pos := hρpos
    radius_le := hρ
    time_pos := hδ
    section_height := hsec
    section_regular := hreg
    section_in_chart := hpatch
    orbit := hgamma
    index := upperNativeChart_index C
    chart := upperModelTubeChart C hρ hc' hcq
    chart_source := rfl
    chart_target := rfl
    chart_forward := rfl
    chart_inverse := rfl
    smooth := contMDiffOn_upperModelLift C hρ hcq
    inverse_smooth := contMDiffOn_upperModelInverse C hρ hcq
    normal_height := fun _ hx => upperModelLift_height C hρ hcq hx
    flow_transport := fun _ _ hstay => upperModelLift_flow C hstay
    field := fun _ hx hbig => upperModelLift_mfderiv C hρ hcq hx hbig
    core_compatibility := fun _ hx => upperModelLift_eq_chart_on_core C hρ hc' hcq hx.1 hx.2
    extension_smooth := contMDiffOn_upperExtendedModelChart C hρ hc' hcq
    extension_height := fun _ hx => upperExtendedModelChart_height C hρ hc' hcq hx
    extension_field := fun _ hx hbig => upperExtendedModelChart_field C hρ hc' hcq hx hbig }⟩

end Poincare4D.B2S
