import B2SOriginalUpperStableAxis
import B2SOriginalUpperModelSupplier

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
  {C : NativePair S} {X : OneCrossing C}

omit [T2Space P] in
private theorem flow_projection_eq (c : ℝ) (x : W U) (t : ℝ) :
    C.flow.flow t (C.flow.π c x) = C.flow.flow (t + (S.f x - c)) x := by
  unfold RelativeGradientFlow.π
  rw [C.flow.add, add_comm]

omit [T2Space P] in
private theorem lowerLimit_projection (c : ℝ) {x : W U}
    (h : Tendsto (fun t => C.flow.flow t x) atTop (𝓝 C.p)) :
    Tendsto (fun t => C.flow.flow t (C.flow.π c x)) atTop (𝓝 C.p) := by
  have ht : Tendsto (fun t : ℝ => t + (S.f x - c)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  simpa only [Function.comp_def, flow_projection_eq] using h.comp ht

omit [T2Space P] in
private theorem upperLimit_projection (c : ℝ) {x : W U}
    (h : Tendsto (fun t => C.flow.flow t x) atBot (𝓝 C.q)) :
    Tendsto (fun t => C.flow.flow t (C.flow.π c x)) atBot (𝓝 C.q) := by
  have ht : Tendsto (fun t : ℝ => t + (S.f x - c)) atBot atBot :=
    tendsto_atBot_add_const_right _ _ tendsto_id
  simpa only [Function.comp_def, flow_projection_eq] using h.comp ht

/-- On the original lower tube, an actual stable point has zero negative
block as soon as its original orbit projection is in the lower model ball. -/
theorem lowerTube_negPart_zero_of_tendsto (B : OriginalLowerModelTube X) {x : W U}
    (hx : x ∈ lowerModelDomain C B.sectionData.cp B.sectionData.ρ)
    (hproj : C.flow.π B.sectionData.cp x ∈ lowerNativeModelBall C)
    (hlim : Tendsto (fun t => C.flow.flow t x) atTop (𝓝 C.p)) :
    negPart (lowerChart C).hk (lowerExtendedModelChart C B.sectionData.cp x) = 0 := by
  have hz := lowerNative_negPart_zero_of_tendsto C hproj (lowerLimit_projection B.sectionData.cp hlim)
  rw [lowerExtendedModelChart_on_tube C B.sectionData.radius_le
    (Ioo_subset_Icc_self B.sectionData.cut_mem) B.sectionData.cut_lower hx,
    lowerModelLift, LowerModel.modelLift, ModelField.negPart_recombine, hz, smul_zero]

/-- On the original upper tube, an actual unstable point has zero positive
block as soon as its original orbit projection is in the upper model ball. -/
theorem upperTube_posPart_zero_of_tendsto (B : OriginalUpperModelTube X) {x : W U}
    (hx : x ∈ upperModelDomain C B.cq B.ρ)
    (hproj : C.flow.π B.cq x ∈ upperNativeModelBall C)
    (hlim : Tendsto (fun t => C.flow.flow t x) atBot (𝓝 C.q)) :
    posPart (upperNativeChart C).hk (upperExtendedModelChart C B.cq x) = 0 := by
  have hz := upperNative_posPart_zero_of_tendsto C hproj (upperLimit_projection B.cq hlim)
  rw [upperExtendedModelChart_on_tube C B.radius_le (Ioo_subset_Icc_self B.cut_mem)
    B.cut_lt hx, upperModelLift, UpperModel.modelLift, ModelField.posPart_recombine, hz, smul_zero]

omit [T2Space P] in
private theorem cont_π (c : ℝ) : Continuous (C.flow.π c) := by
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  exact (C.flow.contMDiff_π hf c).continuous

/-- The negative read on the actual stable source has zero germ when the
original central point and its projection are admitted by the lower reads. -/
theorem lowerPlaque_negative_germ (B : OriginalLowerModelTube X)
    (hx : X.gamma 0 ∈ lowerModelDomain C B.sectionData.cp B.sectionData.ρ)
    (hproj : C.flow.π B.sectionData.cp (X.gamma 0) ∈ lowerNativeModelBall C) :
    (fun w => negPart (lowerChart C).hk (lowerExtendedModelChart C B.sectionData.cp (X.v w)))
      =ᶠ[𝓝 0] (fun _ => 0) := by
  have hn : ∀ᶠ w in 𝓝 0, X.v w ∈ lowerModelDomain C B.sectionData.cp B.sectionData.ρ :=
    X.v_smooth.continuous.continuousAt.eventually
      ((isOpen_lowerModelDomain C B.sectionData.radius_le).mem_nhds (X.v_zero.symm ▸ hx))
  have hc := (cont_π (C := C) B.sectionData.cp).comp X.v_smooth.continuous
  have hp0 : C.flow.π B.sectionData.cp (X.v 0) ∈ lowerNativeModelBall C := by
    rwa [X.v_zero]
  have hp : ∀ᶠ w in 𝓝 0, C.flow.π B.sectionData.cp (X.v w) ∈ lowerNativeModelBall C :=
    hc.continuousAt.eventually ((isOpen_lowerNativeModelBall C).mem_nhds hp0)
  have hunit : ∀ᶠ (w : Fin (5 - Index S C.p - 1) → ℝ) in 𝓝 0, w ∈ Metric.ball 0 (1 : ℝ) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))
  filter_upwards [hn,hp,hunit] with w hw hwπ hsmall
  exact lowerTube_negPart_zero_of_tendsto B hw hwπ (X.v_limit w hsmall)

/-- The positive read on the actual unstable source has zero germ when the
original central point and its projection are admitted by the upper reads. -/
theorem upperPlaque_positive_germ (B : OriginalUpperModelTube X)
    (hx : X.gamma 0 ∈ upperModelDomain C B.cq B.ρ)
    (hproj : C.flow.π B.cq (X.gamma 0) ∈ upperNativeModelBall C) :
    (fun w => posPart (upperNativeChart C).hk (upperExtendedModelChart C B.cq (X.u w)))
      =ᶠ[𝓝 0] (fun _ => 0) := by
  have hn : ∀ᶠ w in 𝓝 0, X.u w ∈ upperModelDomain C B.cq B.ρ :=
    X.u_smooth.continuous.continuousAt.eventually
      ((isOpen_upperModelDomain C B.radius_le).mem_nhds (X.u_zero.symm ▸ hx))
  have hc := (cont_π (C := C) B.cq).comp X.u_smooth.continuous
  have hp0 : C.flow.π B.cq (X.u 0) ∈ upperNativeModelBall C := by
    rwa [X.u_zero]
  have hp : ∀ᶠ w in 𝓝 0, C.flow.π B.cq (X.u w) ∈ upperNativeModelBall C :=
    hc.continuousAt.eventually ((C.strip.isOpen_modelBall C.q (by simp)).mem_nhds hp0)
  have hunit : ∀ᶠ (w : Fin (Index S C.q - 1) → ℝ) in 𝓝 0, w ∈ Metric.ball 0 (1 : ℝ) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))
  filter_upwards [hn,hp,hunit] with w hw hwπ hsmall
  exact upperTube_posPart_zero_of_tendsto B hw hwπ (X.u_limit w hsmall)

theorem lowerPlaque_negative_fderiv_zero (B : OriginalLowerModelTube X)
    (hx : X.gamma 0 ∈ lowerModelDomain C B.sectionData.cp B.sectionData.ρ)
    (hproj : C.flow.π B.sectionData.cp (X.gamma 0) ∈ lowerNativeModelBall C) :
    fderiv ℝ (fun w => negPart (lowerChart C).hk (lowerExtendedModelChart C B.sectionData.cp (X.v w)))
      0 = 0 :=
  (lowerPlaque_negative_germ B hx hproj).fderiv_eq.trans (fderiv_const_apply _)

theorem upperPlaque_positive_fderiv_zero (B : OriginalUpperModelTube X)
    (hx : X.gamma 0 ∈ upperModelDomain C B.cq B.ρ)
    (hproj : C.flow.π B.cq (X.gamma 0) ∈ upperNativeModelBall C) :
    fderiv ℝ (fun w => posPart (upperNativeChart C).hk (upperExtendedModelChart C B.cq (X.u w)))
      0 = 0 :=
  (upperPlaque_positive_germ B hx hproj).fderiv_eq.trans (fderiv_const_apply _)

end Poincare4D.B2S
