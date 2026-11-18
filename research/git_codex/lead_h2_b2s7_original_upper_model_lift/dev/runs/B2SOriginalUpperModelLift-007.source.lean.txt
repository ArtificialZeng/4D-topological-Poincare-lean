import B2SStatements
import B2SOriginalMorseChart
import B2SUpperModelLift
import NativeRegularFlowDomain
import DifferentialGeometry.Topology.Morse.ModelTransport

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap UpperModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

def upperNativeChart (C : NativePair S) : MorseNormalChart fiveModel S.f C.q :=
  C.strip.chart C.q (by simp)

omit [T2Space P] in
theorem upperNativeChart_index (C : NativePair S) :
    (upperNativeChart C).k = Index S C.q := by
  let e : W U ≃ₘ^∞⟮nativeModel,fiveModel⟯ W U :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv nativeModel (W U) fiveCoordinates
  have hInt : nativeModel.IsInteriorPoint C.q :=
    ((e.isLocalDiffeomorph C.q).isInteriorPoint_iff (by simp)).mpr
      (originalMorseChart_interior (upperNativeChart C))
  have hi := DifferentialGeometry.Morse.sigNeg_chartHessianAt_transContinuousLinearEquiv
    nativeModel fiveCoordinates S.smooth hInt C.qcrit.2
  change morseIndex fiveModel S.f C.q = Index S C.q at hi
  exact (upperNativeChart C).hkidx.symm.trans hi

omit [T2Space P] in
theorem upperNativeChart_index_eq_succ (C : NativePair S) :
    (upperNativeChart C).k = Index S C.p + 1 :=
  (upperNativeChart_index C).trans C.adjacent

/-- The open Euclidean patch in the actual upper chart. -/
def upperModelPatch (C : NativePair S) (ρ : ℝ) : Set (Fin 5 → ℝ) :=
  {y | morseNorm 5 y < ρ ∧ negPart (upperNativeChart C).hk y ≠ 0}

/-- The section projection of this native flow lands in the marked patch. -/
def upperModelDomain (C : NativePair S) (cq ρ : ℝ) : Set (W U) :=
  {x | S.f x < cq} ∩ C.flow.regularFlowDomain cq ∩
    (C.flow.π cq) ⁻¹' ((upperNativeChart C).χ '' upperModelPatch C ρ)

/-- The normal-height map uses the native projection and the actual upper inverse chart. -/
def upperModelLift (C : NativePair S) (cq : ℝ) (x : W U) : Fin 5 → ℝ :=
  modelLift (upperNativeChart C).hk (S.f C.q) (S.f x)
    ((upperNativeChart C).χ.symm (C.flow.π cq x))

omit [T2Space P] in
private theorem upperHeight_smooth : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
  fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth

omit [T2Space P] in
private theorem upperModelPatch_subset_source (C : NativePair S) {ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) : upperModelPatch C ρ ⊆ (upperNativeChart C).χ.source :=
  fun y hy => (upperNativeChart C).hsrc y (hy.1.le.trans hρ)

omit [T2Space P] in
private theorem upperModelPatch_image_open (C : NativePair S) {ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) :
    IsOpen ((upperNativeChart C).χ '' upperModelPatch C ρ) :=
  ((upperNativeChart C).χ.isOpen_image_iff_of_subset_source (upperModelPatch_subset_source C hρ)).2
    ((isOpen_morseNorm_lt ρ).inter
      (isOpen_ne_fun (continuous_negPart (upperNativeChart C).hk) continuous_const))

theorem isOpen_upperModelDomain (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) : IsOpen (upperModelDomain C cq ρ) :=
  ((isOpen_lt (upperHeight_smooth (S := S)).continuous continuous_const).inter
    (C.flow.isOpen_regularFlowDomain (upperHeight_smooth (S := S)).continuous cq)).inter
      ((upperModelPatch_image_open C hρ).preimage (C.flow.continuous_π upperHeight_smooth cq))

omit [T2Space P] in
private theorem upperModelProjection_mem (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) {x : W U} (hx : x ∈ upperModelDomain C cq ρ) :
    (upperNativeChart C).χ.symm (C.flow.π cq x) ∈ upperModelPatch C ρ := by
  obtain ⟨y, hy, he⟩ := hx.2
  rw [← he, (upperNativeChart C).χ.left_inv (upperModelPatch_subset_source C hρ hy)]
  exact hy

omit [T2Space P] in
theorem upperModelProjection_height (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) (hc : cq ∈ Icc C.a C.b)
    {x : W U} (hx : x ∈ upperModelDomain C cq ρ) :
    morseNormalForm (upperNativeChart C).hk (S.f C.q)
      ((upperNativeChart C).χ.symm (C.flow.π cq x)) = cq := by
  obtain ⟨y, hy, he⟩ := hx.2
  rw [← he, (upperNativeChart C).χ.left_inv (upperModelPatch_subset_source C hρ hy),
    ← (upperNativeChart C).hnorm y (hy.1.le.trans hρ), he]
  exact C.flow.f_π upperHeight_smooth hc hx.1.2

omit [T2Space P] in
theorem contMDiffOn_upperModelLift (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) (hcq : cq < S.f C.q) :
    ContMDiffOn fiveModel 𝓘(ℝ, Fin 5 → ℝ) ∞ (upperModelLift C cq) (upperModelDomain C cq ρ) := by
  intro x hx
  let d := upperNativeChart C
  have hπ : C.flow.π cq x ∈ d.χ '' Metric.ball 0 d.R' := by
    obtain ⟨y, hy, he⟩ := hx.2
    exact ⟨y, d.mem_ball_of_le (hy.1.le.trans hρ), he⟩
  have hopen : IsOpen {z : ℝ × (Fin 5 → ℝ) | z.1 < S.f C.q ∧ negPart d.hk z.2 ≠ 0} :=
    (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_ne_fun ((continuous_negPart d.hk).comp continuous_snd) continuous_const)
  have hg : ContDiffAt ℝ ∞ (fun z : ℝ × (Fin 5 → ℝ) => modelLift d.hk (S.f C.q) z.1 z.2)
      (S.f x, d.χ.symm (C.flow.π cq x)) :=
    (contDiffOn_modelLift d.hk (S.f C.q)).contDiffAt
      (hopen.mem_nhds ⟨hx.1.1.trans hcq, (upperModelProjection_mem C hρ hx).2⟩)
  have hi : ContMDiffAt fiveModel 𝓘(ℝ, ℝ × (Fin 5 → ℝ)) ∞
      (fun z => (S.f z, d.χ.symm (C.flow.π cq z))) x :=
    ContMDiffAt.prodMk_space upperHeight_smooth.contMDiffAt
      ((d.contMDiffAt_symm hπ).comp x (C.flow.contMDiff_π upperHeight_smooth cq).contMDiffAt)
  exact (ContDiffAt.comp_contMDiffAt
    (g := fun z : ℝ × (Fin 5 → ℝ) => modelLift d.hk (S.f C.q) z.1 z.2)
    (f := fun z => (S.f z, d.χ.symm (C.flow.π cq z))) hg hi).contMDiffWithinAt

omit [T2Space P] in
theorem upperModelLift_height (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) (hcq : cq < S.f C.q)
    {x : W U} (hx : x ∈ upperModelDomain C cq ρ) :
    morseNormalForm (upperNativeChart C).hk (S.f C.q) (upperModelLift C cq x) = S.f x :=
  (modelLift_spec (upperNativeChart C).hk (hx.1.1.trans hcq)
    (upperModelProjection_mem C hρ hx).2).1

omit [T2Space P] in
private theorem upperModelDomain_unitRegion (C : NativePair S) {cq ρ : ℝ} {x : W U}
    (hx : x ∈ upperModelDomain C cq ρ) : x ∈ C.strip.unitRegion := by
  refine ⟨⟨hx.1.2.1.1.le, hx.1.2.1.2.le⟩, fun p hp hm => ?_⟩
  have h := hx.1.2.2 0 left_mem_uIcc p hp
  rw [C.flow.flow_zero] at h
  exact h (C.strip.smallBall_subset_closedSmallBall p hp hm)

omit [T2Space P] in
/-- Local unit-speed transport is valid even if another part of the section meets a small ball. -/
theorem upperModelLift_flow (C : NativePair S) {cq ρ : ℝ} {x : W U} {t : ℝ}
    (hstay : ∀ u ∈ uIcc 0 t, C.flow.flow u x ∈ upperModelDomain C cq ρ) :
    S.f (C.flow.flow t x) = S.f x - t ∧ C.flow.π cq (C.flow.flow t x) = C.flow.π cq x ∧
      upperModelLift C cq (C.flow.flow t x) =
        modelLift (upperNativeChart C).hk (S.f C.q) (S.f x - t)
          ((upperNativeChart C).χ.symm (C.flow.π cq x)) := by
  have hunit u hu := upperModelDomain_unitRegion C (hstay u hu)
  have hx := hunit 0 left_mem_uIcc
  rw [C.flow.flow_zero] at hx
  have ht := hunit t right_mem_uIcc
  have hh := C.flow.f_flow_eq_sub_of_avoid_uIcc' upperHeight_smooth hx.1 ht.1
    (fun u hu => (hunit u hu).2) t right_mem_uIcc
  have hπ : C.flow.π cq (C.flow.flow t x) = C.flow.π cq x := by
    unfold RelativeGradientFlow.π
    rw [C.flow.add, hh]
    congr 1
    ring
  exact ⟨hh, hπ, by rw [upperModelLift, hh, hπ]⟩

omit [T2Space P] in
/-- On a section avoiding all small balls, use the native global projection law. -/
theorem upperModelLift_flow_of_regularSection (C : NativePair S) {cq ρ : ℝ}
    (hc : cq ∈ Icc C.a C.b) (hcU : ∀ p hp, ∀ y ∈ C.strip.smallBall p hp, S.f y ≠ cq)
    {x : W U} {t : ℝ} (hx : x ∈ upperModelDomain C cq ρ)
    (ht : C.flow.flow t x ∈ upperModelDomain C cq ρ) :
    upperModelLift C cq (C.flow.flow t x) =
      modelLift (upperNativeChart C).hk (S.f C.q) (S.f (C.flow.flow t x))
        ((upperNativeChart C).χ.symm (C.flow.π cq x)) := by
  rw [upperModelLift, C.flow.π_flow upperHeight_smooth hc hcU hx.1.2 ht.1.2]

theorem upperModelLift_mfderiv (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) (hcq : cq < S.f C.q)
    {x : W U} (hx : x ∈ upperModelDomain C cq ρ)
    (hbig : (upperNativeChart C).r₀ / 2 ≤ morseNorm 5 (upperModelLift C cq x)) :
    mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) (upperModelLift C cq) x (C.strip.V x) =
      ModelField.modelField (upperNativeChart C).k (upperNativeChart C).r₀ (upperModelLift C cq x) := by
  let d := upperNativeChart C
  let y := d.χ.symm (C.flow.π cq x)
  have ho := isOpen_upperModelDomain C (cq := cq) hρ
  have hpath : Continuous (fun t => C.flow.flow t x) := (C.flow.integral x).continuous
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), C.flow.flow t x ∈ upperModelDomain C cq ρ :=
    hpath.continuousAt (ho.mem_nhds (by rwa [C.flow.flow_zero]))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmem
  have hev : (fun t => upperModelLift C cq (C.flow.flow t x)) =ᶠ[𝓝 0]
      (fun t => modelLift d.hk (S.f C.q) (S.f x - t) y) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    apply (upperModelLift_flow C (ρ := ρ) (cq := cq) (x := x) (t := t) ?_).2.2
    intro u hu
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [Real.dist_eq, sub_zero]
    rw [mem_uIcc] at hu
    rcases hu with ⟨hu₁, hu₂⟩ | ⟨hu₁, hu₂⟩ <;>
      rw [abs_lt] at ht ⊢ <;> constructor <;> linarith
  have hd1 : HasDerivAt (fun s => modelLift d.hk (S.f C.q) s y)
      (-ModelField.modelField d.k d.r₀ (upperModelLift C cq x)) (S.f x - 0) := by
    rw [sub_zero]
    exact hasDerivAt_modelLift d.hk d.hr₀ (hx.1.1.trans hcq)
      (upperModelProjection_mem C hρ hx).2 hbig
  have hd2 := (hasDerivAt_id (0 : ℝ)).const_sub (S.f x)
  have hd3 := (hd1.scomp (0 : ℝ) hd2).congr_of_eventuallyEq hev
  have hmd : MDifferentiableAt fiveModel 𝓘(ℝ, Fin 5 → ℝ) (upperModelLift C cq) x :=
    ((contMDiffOn_upperModelLift C hρ hcq).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt fiveModel 𝓘(ℝ, Fin 5 → ℝ) (upperModelLift C cq)
      (C.flow.flow 0 x) := by rwa [C.flow.flow_zero]
  have hcomp := hφ.hasMFDerivAt.comp 0 (C.flow.integral x 0)
  let A : W U → (Fin 5 → ℝ) := fun z =>
    NormedSpace.fromTangentSpace (upperModelLift C cq z)
      (mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) (upperModelLift C cq) z (C.strip.V z))
  have hd4 : HasDerivAt (fun t => upperModelLift C cq (C.flow.flow t x)) (A (C.flow.flow 0 x)) 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply (hasMFDerivAt_iff_hasFDerivAt.mp hcomp).congr_fderiv
    apply ContinuousLinearMap.ext
    intro r
    let L := mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) (upperModelLift C cq) (C.flow.flow 0 x)
    let a : ℝ := NormedSpace.fromTangentSpace (0 : ℝ) r
    change NormedSpace.fromTangentSpace (upperModelLift C cq (C.flow.flow 0 x))
        (L (a • C.strip.V (C.flow.flow 0 x))) = a • A (C.flow.flow 0 x)
    rw [map_smul]
    rfl
  have he := hd4.unique hd3
  change A x = _
  rw [C.flow.flow_zero] at he
  simpa only [neg_one_smul, neg_neg] using he

end Poincare4D.B2S
