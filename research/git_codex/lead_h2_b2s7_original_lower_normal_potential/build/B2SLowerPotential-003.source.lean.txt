import B2SLowerTail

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

open scoped RealInnerProductSpace

private def lowerArcL (X : OneCrossing C) (T : ℝ) : (Fin 5 → ℝ) →L[ℝ] ℝ :=
  (innerSL ℝ (lowerDirection X T)).comp (ModelField.posPartL (lowerChart C).hk)

omit [T2Space P] in
private theorem lowerArcL_apply (X : OneCrossing C) (T : ℝ) (y : Fin 5 → ℝ) :
    lowerArcL X T y = lowerArc X T y := by
  simp only [lowerArcL, lowerArc, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ModelField.posPartL_apply]
  exact real_inner_comm _ _

private def lowerPerpL (X : OneCrossing C) (T : ℝ) :
    (Fin 5 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (5 - (lowerChart C).k)) :=
  ModelField.posPartL (lowerChart C).hk - (lowerArcL X T).smulRight (lowerDirection X T)

omit [T2Space P] in
private theorem lowerPerpL_apply (X : OneCrossing C) (T : ℝ) (y : Fin 5 → ℝ) :
    lowerPerpL X T y = lowerPerp X T y := by
  simp only [lowerPerpL, lowerPerp, sub_apply, ContinuousLinearMap.smulRight_apply,
    ModelField.posPartL_apply, lowerArcL_apply]

omit [T2Space P] in
private theorem lowerQuad_eq (X : OneCrossing C) (T η : ℝ) :
    lowerQuad X T η = fun y =>
      ‖ModelField.negPartL (lowerChart C).hk y‖ ^ 2 - η * ‖lowerPerpL X T y‖ ^ 2 := by
  funext y
  simp only [lowerQuad, ModelField.negPartL_apply, lowerPerpL_apply]

omit [T2Space P] in
theorem lowerQuad_contDiff (X : OneCrossing C) (T η : ℝ) :
    ContDiff ℝ ∞ (lowerQuad X T η) := by
  rw [lowerQuad_eq]
  have hn := (contDiff_norm_sq ℝ (n := ∞)).comp (ModelField.negPartL (lowerChart C).hk).contDiff
  have hp := (contDiff_norm_sq ℝ (n := ∞)).comp (lowerPerpL X T).contDiff
  exact hn.sub (contDiff_const.mul hp)

omit [T2Space P] in
/-- The positive coordinate component decreases along the whole model field. -/
theorem lowerArc_model_deriv (X : OneCrossing C) (T : ℝ) (y : Fin 5 → ℝ) :
    fderiv ℝ (lowerArc X T) y (ModelField.modelField (lowerChart C).k (lowerChart C).r₀ y) =
      -(ModelField.theta (lowerChart C).r₀ y * lowerArc X T y) := by
  have h : lowerArc X T = lowerArcL X T := funext fun z => (lowerArcL_apply X T z).symm
  rw [h, ContinuousLinearMap.fderiv, ← h]
  simp only [lowerArc, ModelField.posPart_modelField (lowerChart C).hk, inner_neg_left,
    inner_smul_left, RCLike.conj_to_real]

omit [T2Space P] in
/-- Both transverse terms, including the actual negative Morse block,
contribute with positive sign to the lower potential's model derivative. -/
theorem lowerQuad_model_deriv (X : OneCrossing C) (T η : ℝ) (y : Fin 5 → ℝ) :
    fderiv ℝ (lowerQuad X T η) y (ModelField.modelField (lowerChart C).k (lowerChart C).r₀ y) =
      lowerQuadRate X T η y := by
  let P := lowerPerpL X T
  have h₁ := (ModelField.negPartL (lowerChart C).hk).hasFDerivAt (x := y) |>.norm_sq
  have h₂ := P.hasFDerivAt (x := y) |>.norm_sq
  have h : HasFDerivAt (fun z => ‖ModelField.negPartL (lowerChart C).hk z‖ ^ 2 - η * ‖P z‖ ^ 2) _ y :=
    h₁.sub (h₂.const_mul η)
  have hPw : P (ModelField.modelField (lowerChart C).k (lowerChart C).r₀ y) =
      -(ModelField.theta (lowerChart C).r₀ y • lowerPerp X T y) := by
    change lowerPerpL X T _ = _
    rw [lowerPerpL_apply]
    simp only [lowerPerp, lowerArc, ModelField.posPart_modelField (lowerChart C).hk, inner_neg_left,
      inner_smul_left, neg_smul, smul_sub, smul_smul, RCLike.conj_to_real]
    abel
  have hPy : P y = lowerPerp X T y := lowerPerpL_apply X T y
  rw [lowerQuad_eq, h.fderiv]
  simp only [lowerQuadRate, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ModelField.negPartL_apply, ModelField.negPart_modelField (lowerChart C).hk,
    hPw, hPy, smul_eq_mul, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

omit [T2Space P] in
theorem lowerQuad_rate_pos (X : OneCrossing C) (T : ℝ) {η : ℝ} (hη : 0 < η)
    {y : Fin 5 → ℝ}
    (hy : negPart (lowerChart C).hk y ≠ 0 ∨ lowerPerp X T y ≠ 0) :
    0 < lowerQuadRate X T η y := by
  unfold lowerQuadRate
  apply mul_pos (ModelField.theta_pos (lowerChart C).hr₀ y)
  rcases hy with hn | hp
  · have := norm_pos_iff.mpr hn
    positivity
  · have := norm_pos_iff.mpr hp
    positivity

omit [T2Space P] in
theorem lowerQuad_chart_deriv (X : OneCrossing C) (T η : ℝ) {y : Fin 5 → ℝ}
    (hy : morseNorm 5 y < C.strip.rm C.p (lower_mem C)) :
    dfV fiveModel (lowerQuad X T η ∘ (lowerChart C).χ.symm) C.strip.V
      ((lowerChart C).χ y) = lowerQuadRate X T η y ∧
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (lowerQuad X T η y)
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (lowerQuad X T η ∘ (lowerChart C).χ.symm)
        ((lowerChart C).χ y) (toNativeField C.strip.V ((lowerChart C).χ y))) =
        lowerQuadRate X T η y := by
  let dp := lowerChart C
  let x := dp.χ y
  let Q := lowerQuad X T η
  let G := Q ∘ dp.χ.symm
  have hyb : y ∈ Metric.ball 0 dp.R' :=
    mem_ball_of_morseNorm_lt (hy.trans (C.strip.rm_lt_R' C.p (lower_mem C)))
  have hx : x ∈ dp.χ '' Metric.ball 0 dp.R' := ⟨y, hyb, rfl⟩
  have hxy : dp.χ.symm x = y := dp.χ.left_inv (dp.hball hyb)
  have hQ : MDifferentiableAt 𝓘(ℝ,Fin 5 → ℝ) 𝓘(ℝ,ℝ) Q y :=
    ((lowerQuad_contDiff X T η).differentiable (by simp) y).mdifferentiableAt
  have hQ' : MDifferentiableAt 𝓘(ℝ,Fin 5 → ℝ) 𝓘(ℝ,ℝ) Q (dp.χ.symm x) := hxy.symm ▸ hQ
  have hχ := dp.mdifferentiableAt_symm hx
  have hc := mfderiv_comp x hQ' hχ
  rw [mfderiv_eq_fderiv] at hc
  have hmodel : (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) dp.χ.symm x) (C.strip.V x) =
      ModelField.modelField dp.k dp.r₀ y := C.strip.model C.p (lower_mem C) y hy
  have hval := DFunLike.congr_fun hc (C.strip.V x)
  change (mfderiv fiveModel 𝓘(ℝ,ℝ) G x) (C.strip.V x) =
    fderiv ℝ Q (dp.χ.symm x) ((mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) dp.χ.symm x) (C.strip.V x)) at hval
  rw [hmodel, hxy] at hval
  have hv : dfV fiveModel G C.strip.V x = lowerQuadRate X T η y :=
    hval.trans (lowerQuad_model_deriv X T η y)
  refine ⟨hv, ?_⟩
  have hG : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) G x := hQ'.comp x hχ
  have hchange : MDifferentiableAt nativeModel fiveModel (modelChange U) x :=
    ((modelChange U).contMDiff x).mdifferentiableAt (by simp)
  have hG' : MDifferentiableAt nativeModel 𝓘(ℝ,ℝ) G x :=
    MDifferentiableAt.comp (g := G) x hG hchange
  have hl : mfderiv fiveModel 𝓘(ℝ,ℝ) G x =
      (mfderiv nativeModel 𝓘(ℝ,ℝ) G x).comp
        (mfderiv fiveModel nativeModel (modelChange U).symm x) :=
    mfderiv_comp x hG' (((modelChange U).symm.contMDiff x).mdifferentiableAt (by simp))
  have he : (mfderiv fiveModel 𝓘(ℝ,ℝ) G x) (C.strip.V x) =
      (mfderiv nativeModel 𝓘(ℝ,ℝ) G x) (toNativeField C.strip.V x) :=
    DFunLike.congr_fun hl (C.strip.V x)
  change (mfderiv nativeModel 𝓘(ℝ,ℝ) G x) (toNativeField C.strip.V x) = _
  exact he.symm.trans hv

/-- The exact original lower ray supplies the anchored potential and both
of its chart derivative formulas. -/
theorem originalLowerPotential_holds (X : OneCrossing C) :
    OriginalLowerPotential X := by
  obtain ⟨tail⟩ := exists_originalLowerTail X
  exact ⟨tail, fun η y => ⟨lowerQuad_model_deriv X tail.T η y,
    lowerQuad_chart_deriv X tail.T η, fun hη ht => lowerQuad_rate_pos X tail.T hη ht⟩⟩

end Poincare4D.B2S
