import B2SOriginalAscentRates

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

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem originalExtended_read_chart_injective
    (e : OpenPartialHomeomorph (W U) (Fin 5 → ℝ))
    (he : ContMDiffOn fiveModel 𝓘(ℝ,Fin 5 → ℝ) ∞ e e.source)
    (hi : ContMDiffOn 𝓘(ℝ,Fin 5 → ℝ) fiveModel ∞ e.symm e.target)
    {x : W U} (hx : x ∈ e.source) :
    Injective (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) e x) := by
  have hf := (he.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hb := (hi.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))).mdifferentiableAt (by simp)
  have hEq : e.symm ∘ e =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have h := ((hb.hasMFDerivAt.comp x hf.hasMFDerivAt).congr_of_eventuallyEq_abuse hEq.symm).mfderiv
  intro v w heq
  have h' (u : TangentSpace fiveModel x) :
      u = mfderiv 𝓘(ℝ,Fin 5 → ℝ) fiveModel e.symm (e x)
        (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) e x u) := by
    have h₁ := DFunLike.congr_fun h u
    rw [mfderiv_id] at h₁
    exact h₁
  exact (h' v).trans (by rw [heq, ← h' w])

namespace OriginalCommonRegularTube

variable (B)

theorem reads_eq_charts {x : W U} (hx : x ∈ B.domain) :
    B.pRead x = B.lower.chart x ∧ B.qRead x = B.upper.chart x := by
  constructor
  · change lowerExtendedModelChart C B.cp x = B.lower.chart x
    rw [lowerExtendedModelChart_on_tube C B.lower.sectionData.radius_le
      (Ioo_subset_Icc_self B.lower.sectionData.cut_mem) B.lower.sectionData.cut_lower hx.1.1,
      B.lower.chart_forward]
  · change upperExtendedModelChart C B.cq x = B.upper.chart x
    rw [upperExtendedModelChart_on_tube C B.upper.radius_le
      (Ioo_subset_Icc_self B.upper.cut_mem) B.upper.cut_lt hx.1.2, B.upper.chart_forward]

theorem both_read_differentials_injective {x : W U} (hx : x ∈ B.domain) :
    Injective (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) B.pRead x) ∧
    Injective (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) B.qRead x) := by
  have hp := Filter.eventuallyEq_of_mem (B.open_tube.mem_nhds hx)
    (fun y hy => (B.reads_eq_charts hy).1)
  have hq := Filter.eventuallyEq_of_mem (B.open_tube.mem_nhds hx)
    (fun y hy => (B.reads_eq_charts hy).2)
  rw [hp.mfderiv_eq, hq.mfderiv_eq]
  exact ⟨originalExtended_read_chart_injective B.lower.chart B.lower.smooth B.lower.inverse_smooth
    (B.lower.chart_source.symm ▸ hx.1.1),
    originalExtended_read_chart_injective B.upper.chart B.upper.smooth B.upper.inverse_smooth
      (B.upper.chart_source.symm ▸ hx.1.2)⟩

end OriginalCommonRegularTube

namespace OriginalCommonCalibratedPatch

variable (R : OriginalCommonCalibratedPatch A)

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
private theorem model_read_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : W U} {read : W U → Fin 5 → ℝ} {F : (Fin 5 → ℝ) → E}
    (h : MDifferentiableAt fiveModel 𝓘(ℝ,Fin 5 → ℝ) read x)
    (hF : DifferentiableAt ℝ F (read x)) (v : TangentSpace fiveModel x) :
    mfderiv fiveModel 𝓘(ℝ,E) (F ∘ read) x v =
      fderiv ℝ F (read x) (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) read x v) :=
  DFunLike.congr_fun (hF.hasFDerivAt.hasMFDerivAt.comp x h.hasMFDerivAt).mfderiv v

set_option backward.isDefEq.respectTransparency false in
/-- Along the original orbit, either pair of transverse blocks detects every
vector in the old-height kernel. Both calibrated axial derivatives vanish. -/
theorem native_orbit_kernel {x : W U} (hx : x ∈ R.room) (hγ : x ∈ range X.gamma)
    (v : TangentSpace fiveModel x) (hv : v ∈ oldHeightKernel S x) :
    mfderiv fiveModel 𝓘(ℝ,ℝ) B.pAxial x v = 0 ∧
    mfderiv fiveModel 𝓘(ℝ,ℝ) B.qCalibrated x v = 0 ∧
    ((mixedDifferential B x v).1 = 0 →
      mfderiv fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5 - (lowerChart C).k))) B.pPerpRead x v = 0 → v = 0) ∧
    ((mixedDifferential B x v).2 = 0 →
      mfderiv fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (upperNativeChart C).k)) B.qPerpRead x v = 0 → v = 0) := by
  let dp := lowerChart C
  let dq := upperNativeChart C
  let e := lowerDirection X B.lower.tail.T
  let u := upperSectionDirection B.upper
  let vp : Fin 5 → ℝ := mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) B.pRead x v
  let vq : Fin 5 → ℝ := mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) B.qRead x v
  have hs := B.open_tube.mem_nhds hx.1
  have hdP := (B.both_reads_smooth.1.contMDiffAt hs).mdifferentiableAt (by simp)
  have hdQ := (B.both_reads_smooth.2.contMDiffAt hs).mdifferentiableAt (by simp)
  have hfP : (morseNormalForm dp.hk (S.f C.p) ∘ B.pRead) =ᶠ[𝓝 x] S.f :=
    Filter.eventuallyEq_of_mem hs (fun _ hy => (B.both_reads_height hy).1)
  have hfQ : (morseNormalForm dq.hk (S.f C.q) ∘ B.qRead) =ᶠ[𝓝 x] S.f :=
    Filter.eventuallyEq_of_mem hs (fun _ hy => (B.both_reads_height hy).2)
  have hv0 : mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x v = 0 := hv
  have hNP : (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x v) =
      fderiv ℝ (morseNormalForm dp.hk (S.f C.p)) (B.pRead x) vp := by
    have hd := ModelField.hasFDerivAt_nf dp.hk (S.f C.p) (B.pRead x)
    rw [hd.fderiv]
    exact DFunLike.congr_fun ((hd.hasMFDerivAt.comp x hdP.hasMFDerivAt).congr_of_eventuallyEq_abuse hfP.symm).mfderiv v
  have hNQ : (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x v) =
      fderiv ℝ (morseNormalForm dq.hk (S.f C.q)) (B.qRead x) vq := by
    have hd := ModelField.hasFDerivAt_nf dq.hk (S.f C.q) (B.qRead x)
    rw [hd.fderiv]
    exact DFunLike.congr_fun ((hd.hasMFDerivAt.comp x hdQ.hasMFDerivAt).congr_of_eventuallyEq_abuse hfQ.symm).mfderiv v
  erw [hv0] at hNP hNQ
  have hpRay : B.pRead x = recombine dp.hk 0 (Real.sqrt (2 * (S.f x - S.f C.p)) • e) :=
    lowerExtended_coord_on_crossing B.lower (Or.inr hx.1.1.1) hγ
  have hqRay : B.qRead x = recombine dq.hk (Real.sqrt (2 * (S.f C.q - S.f x)) • u) 0 :=
    upperTube_coord_on_crossing B.upper hx.1.1.2 hγ
  have hpR : 0 < Real.sqrt (2 * (S.f x - S.f C.p)) :=
    Real.sqrt_pos.2 (by linarith [B.lower.sectionData.cut_lower, (B.height_mem hx.1).1])
  have hqR : 0 < Real.sqrt (2 * (S.f C.q - S.f x)) :=
    Real.sqrt_pos.2 (by linarith [B.upper.cut_lt, (B.height_mem hx.1).2])
  have hp : lowerArc X B.lower.tail.T vp = 0 := by
    change 0 = fderiv ℝ (morseNormalForm dp.hk (S.f C.p)) (B.pRead x) vp at hNP
    rw [hpRay, ModelField.fderiv_nf_apply, ModelField.posPart_recombine,
      ModelField.negPart_recombine, inner_zero_left, sub_zero, real_inner_smul_left,
      ← real_inner_comm e (posPart dp.hk vp)] at hNP
    exact (mul_eq_zero.mp hNP.symm).resolve_left hpR.ne'
  have hq : qArc dq.hk u vq = 0 := by
    change 0 = fderiv ℝ (morseNormalForm dq.hk (S.f C.q)) (B.qRead x) vq at hNQ
    rw [hqRay, ModelField.fderiv_nf_apply, ModelField.posPart_recombine,
      ModelField.negPart_recombine, inner_zero_left, zero_sub, real_inner_smul_left,
      ← real_inner_comm u (negPart dq.hk vq), eq_comm, neg_eq_zero] at hNQ
    exact (mul_eq_zero.mp hNQ).resolve_left hqR.ne'
  have heP : (⇑B.pArcLinear) = lowerArc X B.lower.tail.T := funext B.pArcLinear_apply
  have heQ : (⇑(qArcL dq.hk u)) = qArc dq.hk u := funext (qArcL_apply dq.hk u)
  have hQDom : x ∈ qProfileDomain B.upper := (R.admitted hx).2.2.1
  have hProfile := ((qHeightProfile_spec B.upper hQDom.2.1.le hQDom.2.2).1.differentiableAt (by simp)).hasDerivAt
  have hpd := model_read_deriv hdP (F := B.pArcLinear) B.pArcLinear.differentiableAt v
  have hpd0 : mfderiv fiveModel 𝓘(ℝ,ℝ) B.pAxial x v = 0 := by
    rw [B.pArcLinear.fderiv, heP] at hpd
    exact hpd.trans hp
  have hqd0 : mfderiv fiveModel 𝓘(ℝ,ℝ) B.qCalibrated x v = 0 := by
    have hqa : HasFDerivAt (qArc dq.hk u) (qArcL dq.hk u) (B.qRead x) := by
      rw [← heQ]
      exact (qArcL dq.hk u).hasFDerivAt
    have hd := (hProfile.comp_hasFDerivAt (B.qRead x) hqa).fderiv
    change mfderiv fiveModel 𝓘(ℝ,ℝ) B.qCalibrated x v = 0
    calc
      _ = fderiv ℝ (qHeightProfile B.upper ∘ qArc dq.hk u) (B.qRead x) vq :=
        model_read_deriv hdQ (hProfile.comp_hasFDerivAt (B.qRead x) hqa).differentiableAt v
      _ = 0 := by rw [hd, smul_apply, qArcL_apply, hq, smul_zero]
  refine ⟨hpd0,hqd0,?_,?_⟩
  · intro ha hg
    have hn := model_read_deriv hdP (F := ModelField.negPartL dp.hk)
      (ModelField.negPartL dp.hk).differentiableAt v
    have he : (⇑B.pPerpLinear) = lowerPerp X B.lower.tail.T := funext B.pPerpLinear_apply
    have hperp := model_read_deriv hdP (F := B.pPerpLinear) B.pPerpLinear.differentiableAt v
    rw [(ModelField.negPartL dp.hk).fderiv] at hn
    rw [B.pPerpLinear.fderiv, he] at hperp
    have hn0 : negPart dp.hk vp = 0 := hn.symm.trans ha
    have hpos0 := hperp.symm.trans hg
    change posPart dp.hk vp - lowerArc X B.lower.tail.T vp • e = 0 at hpos0
    rw [hp, zero_smul, sub_zero] at hpos0
    have hvp : vp = 0 := by
      rw [← recombine_decompose dp.hk vp, hn0, hpos0, ← ModelField.recombineL_apply]
      exact map_zero _
    exact (B.both_read_differentials_injective hx.1).1 (hvp.trans (map_zero _).symm)
  · intro hb hh
    have hpos := model_read_deriv hdQ (F := ModelField.posPartL dq.hk)
      (ModelField.posPartL dq.hk).differentiableAt v
    have he : (⇑(qPerpL dq.hk u)) = qPerp dq.hk u := funext (qPerpL_apply dq.hk u)
    have hperp := model_read_deriv hdQ (F := qPerpL dq.hk u) (qPerpL dq.hk u).differentiableAt v
    rw [(ModelField.posPartL dq.hk).fderiv] at hpos
    rw [(qPerpL dq.hk u).fderiv, he] at hperp
    have hpos0 : posPart dq.hk vq = 0 := hpos.symm.trans hb
    have hn0 := hperp.symm.trans hh
    change negPart dq.hk vq - qArc dq.hk u vq • u = 0 at hn0
    rw [hq, zero_smul, sub_zero] at hn0
    have hvq : vq = 0 := by
      rw [← recombine_decompose dq.hk vq, hn0, hpos0, ← ModelField.recombineL_apply]
      exact map_zero _
    exact (B.both_read_differentials_injective hx.1).2 (hvq.trans (map_zero _).symm)

end OriginalCommonCalibratedPatch
end Poincare4D.B2S
