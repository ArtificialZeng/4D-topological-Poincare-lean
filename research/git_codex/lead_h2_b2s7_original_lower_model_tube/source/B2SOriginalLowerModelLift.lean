import B2SLowerPotentialConsumer
import B2SLowerModelLift
import NativeRegularFlowDomain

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

/-- The open Euclidean patch in the actual lower chart. -/
def lowerModelPatch (C : NativePair S) (ρ : ℝ) : Set (Fin 5 → ℝ) :=
  {y | morseNorm 5 y < ρ ∧ posPart (lowerChart C).hk y ≠ 0}

/-- The section projection of this native flow lands in the marked patch. -/
def lowerModelDomain (C : NativePair S) (cp ρ : ℝ) : Set (W U) :=
  {x | cp < S.f x} ∩ C.flow.regularFlowDomain cp ∩
    (C.flow.π cp) ⁻¹' ((lowerChart C).χ '' lowerModelPatch C ρ)

/-- The normal-height map uses the native projection and the actual lower inverse chart. -/
def lowerModelLift (C : NativePair S) (cp : ℝ) (x : W U) : Fin 5 → ℝ :=
  modelLift (lowerChart C).hk (S.f C.p) (S.f x)
    ((lowerChart C).χ.symm (C.flow.π cp x))

omit [T2Space P] in
private theorem lowerHeight_smooth : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
  fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth

omit [T2Space P] in
private theorem lowerModelPatch_subset_source (C : NativePair S) {ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) : lowerModelPatch C ρ ⊆ (lowerChart C).χ.source :=
  fun y hy => (lowerChart C).hsrc y (hy.1.le.trans hρ)

omit [T2Space P] in
private theorem lowerModelPatch_image_open (C : NativePair S) {ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) :
    IsOpen ((lowerChart C).χ '' lowerModelPatch C ρ) :=
  ((lowerChart C).χ.isOpen_image_iff_of_subset_source (lowerModelPatch_subset_source C hρ)).2
    ((isOpen_morseNorm_lt ρ).inter
      (isOpen_ne_fun (continuous_posPart (lowerChart C).hk) continuous_const))

theorem isOpen_lowerModelDomain (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) : IsOpen (lowerModelDomain C cp ρ) :=
  ((isOpen_lt continuous_const (lowerHeight_smooth (S := S)).continuous).inter
    (C.flow.isOpen_regularFlowDomain (lowerHeight_smooth (S := S)).continuous cp)).inter
      ((lowerModelPatch_image_open C hρ).preimage (C.flow.continuous_π lowerHeight_smooth cp))

omit [T2Space P] in
theorem lowerModelProjection_mem (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) {x : W U} (hx : x ∈ lowerModelDomain C cp ρ) :
    (lowerChart C).χ.symm (C.flow.π cp x) ∈ lowerModelPatch C ρ := by
  obtain ⟨y, hy, he⟩ := hx.2
  rw [← he, (lowerChart C).χ.left_inv (lowerModelPatch_subset_source C hρ hy)]
  exact hy

omit [T2Space P] in
theorem lowerModelProjection_height (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) (hc : cp ∈ Icc C.a C.b)
    {x : W U} (hx : x ∈ lowerModelDomain C cp ρ) :
    morseNormalForm (lowerChart C).hk (S.f C.p)
      ((lowerChart C).χ.symm (C.flow.π cp x)) = cp := by
  obtain ⟨y, hy, he⟩ := hx.2
  rw [← he, (lowerChart C).χ.left_inv (lowerModelPatch_subset_source C hρ hy),
    ← (lowerChart C).hnorm y (hy.1.le.trans hρ), he]
  exact C.flow.f_π lowerHeight_smooth hc hx.1.2

omit [T2Space P] in
theorem contMDiffOn_lowerModelLift (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) (hcp : S.f C.p < cp) :
    ContMDiffOn fiveModel 𝓘(ℝ, Fin 5 → ℝ) ∞ (lowerModelLift C cp) (lowerModelDomain C cp ρ) := by
  intro x hx
  let d := lowerChart C
  have hπ : C.flow.π cp x ∈ d.χ '' Metric.ball 0 d.R' := by
    obtain ⟨y, hy, he⟩ := hx.2
    exact ⟨y, d.mem_ball_of_le (hy.1.le.trans hρ), he⟩
  have hopen : IsOpen {z : ℝ × (Fin 5 → ℝ) | S.f C.p < z.1 ∧ posPart d.hk z.2 ≠ 0} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_ne_fun ((continuous_posPart d.hk).comp continuous_snd) continuous_const)
  have hg : ContDiffAt ℝ ∞ (fun z : ℝ × (Fin 5 → ℝ) => modelLift d.hk (S.f C.p) z.1 z.2)
      (S.f x, d.χ.symm (C.flow.π cp x)) :=
    (contDiffOn_modelLift d.hk (S.f C.p)).contDiffAt
      (hopen.mem_nhds ⟨hcp.trans hx.1.1, (lowerModelProjection_mem C hρ hx).2⟩)
  have hi : ContMDiffAt fiveModel 𝓘(ℝ, ℝ × (Fin 5 → ℝ)) ∞
      (fun z => (S.f z, d.χ.symm (C.flow.π cp z))) x :=
    ContMDiffAt.prodMk_space lowerHeight_smooth.contMDiffAt
      ((d.contMDiffAt_symm hπ).comp x (C.flow.contMDiff_π lowerHeight_smooth cp).contMDiffAt)
  exact (ContDiffAt.comp_contMDiffAt
    (g := fun z : ℝ × (Fin 5 → ℝ) => modelLift d.hk (S.f C.p) z.1 z.2)
    (f := fun z => (S.f z, d.χ.symm (C.flow.π cp z))) hg hi).contMDiffWithinAt

omit [T2Space P] in
theorem lowerModelLift_height (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) (hcp : S.f C.p < cp)
    {x : W U} (hx : x ∈ lowerModelDomain C cp ρ) :
    morseNormalForm (lowerChart C).hk (S.f C.p) (lowerModelLift C cp x) = S.f x :=
  (modelLift_spec (lowerChart C).hk (hcp.trans hx.1.1)
    (lowerModelProjection_mem C hρ hx).2).1

omit [T2Space P] in
private theorem lowerModelDomain_unitRegion (C : NativePair S) {cp ρ : ℝ} {x : W U}
    (hx : x ∈ lowerModelDomain C cp ρ) : x ∈ C.strip.unitRegion := by
  refine ⟨⟨hx.1.2.1.1.le, hx.1.2.1.2.le⟩, fun p hp hm => ?_⟩
  have h := hx.1.2.2 0 left_mem_uIcc p hp
  rw [C.flow.flow_zero] at h
  exact h (C.strip.smallBall_subset_closedSmallBall p hp hm)

omit [T2Space P] in
/-- Local unit-speed transport is valid even if another part of the section meets a small ball. -/
theorem lowerModelLift_flow (C : NativePair S) {cp ρ : ℝ} {x : W U} {t : ℝ}
    (hstay : ∀ u ∈ uIcc 0 t, C.flow.flow u x ∈ lowerModelDomain C cp ρ) :
    S.f (C.flow.flow t x) = S.f x - t ∧ C.flow.π cp (C.flow.flow t x) = C.flow.π cp x ∧
      lowerModelLift C cp (C.flow.flow t x) =
        modelLift (lowerChart C).hk (S.f C.p) (S.f x - t)
          ((lowerChart C).χ.symm (C.flow.π cp x)) := by
  have hunit u hu := lowerModelDomain_unitRegion C (hstay u hu)
  have hx := hunit 0 left_mem_uIcc
  rw [C.flow.flow_zero] at hx
  have ht := hunit t right_mem_uIcc
  have hh := C.flow.f_flow_eq_sub_of_avoid_uIcc' lowerHeight_smooth hx.1 ht.1
    (fun u hu => (hunit u hu).2) t right_mem_uIcc
  have hπ : C.flow.π cp (C.flow.flow t x) = C.flow.π cp x := by
    unfold RelativeGradientFlow.π
    rw [C.flow.add, hh]
    congr 1
    ring
  exact ⟨hh, hπ, by rw [lowerModelLift, hh, hπ]⟩

theorem lowerModelLift_mfderiv (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) (hcp : S.f C.p < cp)
    {x : W U} (hx : x ∈ lowerModelDomain C cp ρ)
    (hbig : (lowerChart C).r₀ / 2 ≤ morseNorm 5 (lowerModelLift C cp x)) :
    mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) (lowerModelLift C cp) x (C.strip.V x) =
      ModelField.modelField (lowerChart C).k (lowerChart C).r₀ (lowerModelLift C cp x) := by
  let d := lowerChart C
  let y := d.χ.symm (C.flow.π cp x)
  have ho := isOpen_lowerModelDomain C (cp := cp) hρ
  have hpath : Continuous (fun t => C.flow.flow t x) := (C.flow.integral x).continuous
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), C.flow.flow t x ∈ lowerModelDomain C cp ρ :=
    hpath.continuousAt (ho.mem_nhds (by rwa [C.flow.flow_zero]))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmem
  have hev : (fun t => lowerModelLift C cp (C.flow.flow t x)) =ᶠ[𝓝 0]
      (fun t => modelLift d.hk (S.f C.p) (S.f x - t) y) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    apply (lowerModelLift_flow C (ρ := ρ) (cp := cp) (x := x) (t := t) ?_).2.2
    intro u hu
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [Real.dist_eq, sub_zero]
    rw [mem_uIcc] at hu
    rcases hu with ⟨hu₁, hu₂⟩ | ⟨hu₁, hu₂⟩ <;>
      rw [abs_lt] at ht ⊢ <;> constructor <;> linarith
  have hd1 : HasDerivAt (fun s => modelLift d.hk (S.f C.p) s y)
      (-ModelField.modelField d.k d.r₀ (lowerModelLift C cp x)) (S.f x - 0) := by
    rw [sub_zero]
    exact hasDerivAt_modelLift d.hk d.hr₀ (hcp.trans hx.1.1)
      (lowerModelProjection_mem C hρ hx).2 hbig
  have hd2 := (hasDerivAt_id (0 : ℝ)).const_sub (S.f x)
  have hd3 := (hd1.scomp (0 : ℝ) hd2).congr_of_eventuallyEq hev
  have hmd : MDifferentiableAt fiveModel 𝓘(ℝ, Fin 5 → ℝ) (lowerModelLift C cp) x :=
    ((contMDiffOn_lowerModelLift C hρ hcp).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt fiveModel 𝓘(ℝ, Fin 5 → ℝ) (lowerModelLift C cp)
      (C.flow.flow 0 x) := by rwa [C.flow.flow_zero]
  have hcomp := hφ.hasMFDerivAt.comp 0 (C.flow.integral x 0)
  let A : W U → (Fin 5 → ℝ) := fun z =>
    NormedSpace.fromTangentSpace (lowerModelLift C cp z)
      (mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) (lowerModelLift C cp) z (C.strip.V z))
  have hd4 : HasDerivAt (fun t => lowerModelLift C cp (C.flow.flow t x)) (A (C.flow.flow 0 x)) 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply (hasMFDerivAt_iff_hasFDerivAt.mp hcomp).congr_fderiv
    apply ContinuousLinearMap.ext
    intro r
    let L := mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) (lowerModelLift C cp) (C.flow.flow 0 x)
    let a : ℝ := NormedSpace.fromTangentSpace (0 : ℝ) r
    change NormedSpace.fromTangentSpace (lowerModelLift C cp (C.flow.flow 0 x))
        (L (a • C.strip.V (C.flow.flow 0 x))) = a • A (C.flow.flow 0 x)
    rw [map_smul]
    rfl
  have he := hd4.unique hd3
  change A x = _
  rw [C.flow.flow_zero] at he
  simpa only [neg_one_smul, neg_neg] using he

/-- A literal orbit section outside the complete lower small ball. -/
structure OriginalLowerModelSection {C : NativePair S} (X : OneCrossing C) where
  cp : ℝ
  ρ : ℝ
  r : ℝ
  τ : ℝ
  δ : ℝ
  cut_lower : S.f C.p < cp
  cut_upper : cp < S.f C.q
  cut_mem : cp ∈ Ioo C.a C.b
  radius_le : ρ ≤ (lowerChart C).R
  ring_lower : (lowerChart C).r₀ < r
  ring_upper : r < C.strip.rm C.p (lower_mem C) / 2
  time_pos : 0 < δ
  section_height : S.f (X.gamma τ) = cp
  section_radius : morseNorm 5 (lowerCoordinates X τ) = r
  section_regular : X.gamma τ ∈ C.flow.regularFlowDomain cp
  section_in_chart : X.gamma τ ∈ (lowerChart C).χ '' lowerModelPatch C ρ
  orbit : ∀ t ∈ Ioo (-δ) 0, X.gamma (t + τ) ∈ lowerModelDomain C cp ρ ∧
    X.gamma (t + τ) ∈ (lowerChart C).χ '' {y | morseNorm 5 y < C.strip.rm C.p (lower_mem C)} ∧
    C.flow.π cp (X.gamma (t + τ)) = X.gamma τ

end Poincare4D.B2S
