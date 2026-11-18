import B2SCommonCalibratedComparison
import B2SOriginalMixedSpan

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C} {B : OriginalCommonRegularTube X} {A : OriginalCommonBlendCutoffs B}

namespace OriginalCommonRegularTube

variable (B)

abbrev pPerpRead : W U → EuclideanSpace ℝ (Fin (5 - (lowerChart C).k)) :=
  lowerPerp X B.lower.tail.T ∘ B.pRead

abbrev qPerpRead : W U → EuclideanSpace ℝ (Fin (upperNativeChart C).k) :=
  qPerp (upperNativeChart C).hk (upperSectionDirection B.upper) ∘ B.qRead

def pArcLinear : (Fin 5 → ℝ) →L[ℝ] ℝ :=
  (innerSL ℝ (lowerDirection X B.lower.tail.T)).comp (ModelField.posPartL (lowerChart C).hk)

def pPerpLinear : (Fin 5 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (5 - (lowerChart C).k)) :=
  ModelField.posPartL (lowerChart C).hk -
    B.pArcLinear.smulRight (lowerDirection X B.lower.tail.T)

omit [T2Space P] in
theorem pArcLinear_apply (y : Fin 5 → ℝ) : B.pArcLinear y = lowerArc X B.lower.tail.T y := by
  simp [pArcLinear, lowerArc, real_inner_comm]

omit [T2Space P] in
theorem pPerpLinear_apply (y : Fin 5 → ℝ) : B.pPerpLinear y = lowerPerp X B.lower.tail.T y := by
  simp [pPerpLinear, lowerPerp, ContinuousLinearMap.smulRight_apply, B.pArcLinear_apply]

omit [T2Space P] in
theorem transverse_reads_smooth :
    ContMDiffOn fiveModel 𝓘(ℝ,LowerMixed C) ∞ (lowerMixedRead B) B.domain ∧
    ContMDiffOn fiveModel 𝓘(ℝ,UpperMixed C) ∞ (upperMixedRead B) B.domain ∧
    ContMDiffOn fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5 - (lowerChart C).k))) ∞ B.pPerpRead B.domain ∧
    ContMDiffOn fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (upperNativeChart C).k)) ∞ B.qPerpRead B.domain := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (ModelField.negPartL (lowerChart C).hk).contDiff.contMDiff.comp_contMDiffOn B.both_reads_smooth.1
  · exact (ModelField.posPartL (upperNativeChart C).hk).contDiff.contMDiff.comp_contMDiffOn B.both_reads_smooth.2
  · have he := funext B.pPerpLinear_apply
    simpa only [he] using B.pPerpLinear.contDiff.contMDiff.comp_contMDiffOn B.both_reads_smooth.1
  · have he := funext (qPerpL_apply (upperNativeChart C).hk (upperSectionDirection B.upper))
    simpa only [he] using
      (qPerpL (upperNativeChart C).hk (upperSectionDirection B.upper)).contDiff.contMDiff.comp_contMDiffOn
        B.both_reads_smooth.2

end OriginalCommonRegularTube

namespace OriginalCommonCalibratedPatch

variable (R : OriginalCommonCalibratedPatch A)

theorem ascent_axial_smooth :
    ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ B.pAxial R.room ∧
    ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ B.qCalibrated R.room :=
  ⟨(B.pArc_smooth.contMDiff.comp_contMDiffOn B.both_reads_smooth.1).mono inter_subset_left,
    (qHeightCoordinate_smooth B.upper).mono (fun _ hx => (R.admitted hx).2.2.1)⟩

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
private theorem hasMFDerivAt_normSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : W U → E} {x : W U} (h : MDifferentiableAt fiveModel 𝓘(ℝ,E) g x) :
    HasMFDerivAt fiveModel 𝓘(ℝ,ℝ) (fun y => ‖g y‖ ^ 2) x
      ((2 • innerSL ℝ (g x)).comp (mfderiv fiveModel 𝓘(ℝ,E) g x)) := by
  have hs : HasFDerivAt (fun z : E => ‖z‖ ^ 2) (2 • innerSL ℝ (g x)) (g x) := by
    simpa only [id_eq, ContinuousLinearMap.comp_id] using
      (hasFDerivAt_id (𝕜 := ℝ) (g x)).norm_sq
  exact hs.hasMFDerivAt.comp x h.hasMFDerivAt

private theorem normSqCLM_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (y : E) (L : F →L[ℝ] E) (u : F) :
    ((2 • innerSL ℝ y).comp L) u = 2 * ⟪y, L u⟫ := by
  rw [ContinuousLinearMap.comp_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, real_inner_comm]

set_option backward.isDefEq.respectTransparency false in
/-- The branch differentials on the original five-model. In particular the
negative and positive blocks on the right are the actual mixed differential. -/
theorem branch_derivatives {x : W U} (hx : x ∈ R.room) (η μ : ℝ)
    (v : TangentSpace fiveModel x) :
    (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) (B.pBranch η μ) x v) =
      2 * ⟪lowerMixedRead B x, (mixedDifferential B x v).1⟫ -
        2 * η * ⟪B.pPerpRead x, mfderiv fiveModel 𝓘(ℝ,_) B.pPerpRead x v⟫ +
        μ * (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) B.pAxial x v) ∧
    (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) (B.qBranch η μ) x v) =
      2 * η * ⟪B.qPerpRead x, mfderiv fiveModel 𝓘(ℝ,_) B.qPerpRead x v⟫ -
        2 * ⟪upperMixedRead B x, (mixedDifferential B x v).2⟫ +
        μ * (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) B.qCalibrated x v) := by
  have hDom := B.open_tube.mem_nhds hx.1
  have ha := (B.transverse_reads_smooth.1.contMDiffAt hDom).mdifferentiableAt (by simp)
  have hb := (B.transverse_reads_smooth.2.1.contMDiffAt hDom).mdifferentiableAt (by simp)
  have hg := (B.transverse_reads_smooth.2.2.1.contMDiffAt hDom).mdifferentiableAt (by simp)
  have hh := (B.transverse_reads_smooth.2.2.2.contMDiffAt hDom).mdifferentiableAt (by simp)
  have hp := (R.ascent_axial_smooth.1.contMDiffAt (R.open_room.mem_nhds hx)).mdifferentiableAt (by simp)
  have hq := (R.ascent_axial_smooth.2.contMDiffAt (R.open_room.mem_nhds hx)).mdifferentiableAt (by simp)
  have d₁ := (((hasMFDerivAt_normSq ha).sub ((hasMFDerivAt_normSq hg).const_smul η)).add
    (hp.hasMFDerivAt.const_smul μ)).mfderiv
  have d₂ := ((((hasMFDerivAt_normSq hh).const_smul η).sub (hasMFDerivAt_normSq hb)).add
    (hq.hasMFDerivAt.const_smul μ)).mfderiv
  constructor
  · change (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ)
      ((fun y => ‖lowerMixedRead B y‖ ^ 2) - η • (fun y => ‖B.pPerpRead y‖ ^ 2) + μ • B.pAxial) x v) = _
    rw [d₁]
    erw [show (mixedDifferential B x v).1 =
      mfderiv fiveModel 𝓘(ℝ,LowerMixed C) (lowerMixedRead B) x v from rfl]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    erw [normSqCLM_apply, normSqCLM_apply]
    let I : ℝ := ⟪lowerMixedRead B x, (mixedDifferential B x v).1⟫
    let J : ℝ := ⟪B.pPerpRead x, mfderiv fiveModel 𝓘(ℝ,_) B.pPerpRead x v⟫
    let K : ℝ := mfderiv fiveModel 𝓘(ℝ,ℝ) B.pAxial x v
    change 2 * I - η * (2 * J) + μ * K = 2 * I - 2 * η * J + μ * K
    ring
  · change (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ)
      (η • (fun y => ‖B.qPerpRead y‖ ^ 2) - (fun y => ‖upperMixedRead B y‖ ^ 2) + μ • B.qCalibrated) x v) = _
    rw [d₂]
    erw [show (mixedDifferential B x v).2 =
      mfderiv fiveModel 𝓘(ℝ,UpperMixed C) (upperMixedRead B) x v from rfl]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    erw [normSqCLM_apply, normSqCLM_apply]
    let I : ℝ := ⟪upperMixedRead B x, (mixedDifferential B x v).2⟫
    let J : ℝ := ⟪B.qPerpRead x, mfderiv fiveModel 𝓘(ℝ,_) B.qPerpRead x v⟫
    let K : ℝ := mfderiv fiveModel 𝓘(ℝ,ℝ) B.qCalibrated x v
    change η * (2 * J) - 2 * I + μ * K = 2 * η * J - 2 * I + μ * K
    ring

end OriginalCommonCalibratedPatch
end Poincare4D.B2S
