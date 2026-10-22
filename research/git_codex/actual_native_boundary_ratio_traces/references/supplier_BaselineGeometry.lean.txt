import BaselineReadingTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOldBaselineNormalReading
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger
open ActualGlobalBoundaryTwistInsertion ActualNormalQuotientBundle ActualImmersionNormalFrame ActualWholePatchQuotient
open ActualPrescribedFramingConsumerSpec ActualFramingCoordinateNaturality Bundle
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}


abbrev P2 := ActualBoundaryTwistStrip.Plane
abbrev V4 := ActualBoundaryTwistStrip.Four

def baselineLinear : P2→L[ℝ]V4 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ,0,ContinuousLinearMap.snd ℝ ℝ ℝ,0]

theorem baselineLinear_apply (v : P2) : baselineLinear v=straightBaseline v := by
  ext i; fin_cases i <;> rfl

theorem baseline_fderiv (q : P2) : fderiv ℝ straightBaseline q=baselineLinear := by
  have he : straightBaseline=(baselineLinear : P2→V4) := funext (fun v=>(baselineLinear_apply v).symm)
  rw [he]
  exact baselineLinear.fderiv

theorem e1_not_baseline_range : ClosedBoundaryTwistPatch.e1∉baselineLinear.range := by
  rintro ⟨v,hv⟩
  have h := congrFun hv (1:Fin 4)
  simp [baselineLinear_apply,straightBaseline,ClosedBoundaryTwistPatch.e1] at h

variable {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
  {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {U : Set X} {V : Set P2}

theorem baseline_point_eq (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (q : rectangle) : B.beta (sourcePoint τ ε q.val)=nativeBaseline room τ ε q.val :=
  (G.old_germ.2.1 (G.fitting.2.2.1 q.property)).symm

theorem baseline_chart_mem (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (q : rectangle) : affine τ ε (straightBaseline q.val)∈room.chart.source :=
  (G.fitting.2.2.2.2.1 _ (G.fitting.2.2.1 q.property)).1

theorem baselinePush_bijective (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (q : rectangle) : Bijective (baselinePush G q) := by
  have hs : Bijective (fun w : V4=>ε • w) :=
    ⟨smul_right_injective _ G.fitting.1.ne',fun y=>⟨ε⁻¹ • y,by simp [smul_smul,G.fitting.1.ne']⟩⟩
  exact (tangentSpaceCast JFour (nativeBaseline room τ ε q.val)
    (B.beta (sourcePoint τ ε q.val))).bijective.comp
    (((room_mdifferentiable room).mfderiv_bijective (baseline_chart_mem G q)).comp hs)

theorem original_inverse_germ (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (q : rectangle) : B.beta =ᶠ[𝓝 (sourcePoint τ ε q.val)]
      (nativeBaseline room τ ε ∘ inverseSource τ ε) := by
  have hq : inverseSource τ ε (sourcePoint τ ε q.val)∈V := by
    change inverseSource τ ε (sourceMap τ ε q.val)∈V
    rw [inverse_source G.fitting.1]
    exact G.fitting.2.2.1 q.property
  have hv : ∀ᶠ z in 𝓝 (sourcePoint τ ε q.val), inverseSource τ ε z∈V :=
    (inverseSource_smooth τ ε).continuous.continuousAt.preimage_mem_nhds (G.fitting.2.1.mem_nhds hq)
  filter_upwards [hv] with z hz
  have h := (G.old_germ.2.1 hz).symm
  change B.beta (sourceMap τ ε (inverseSource τ ε z))=nativeBaseline room τ ε (inverseSource τ ε z) at h
  simpa only [source_inverse G.fitting.1,Function.comp_apply] using h

theorem native_baseline_derivative (q : P2)
    (hs : affine τ ε (straightBaseline q)∈room.chart.source) :
    mfderiv planeModel JFour (nativeBaseline room τ ε) q=
      (mfderiv sourceModel JFour room.chart (affine τ ε (straightBaseline q))).comp
        ((ε • ContinuousLinearMap.id ℝ V4).comp baselineLinear) := by
  have hi : ContDiff ℝ ∞ (affine τ ε ∘ straightBaseline) := (affine_smooth τ ε).comp ActualNativeTwistFitting.baseline_smooth
  change mfderiv planeModel JFour (room.chart ∘ (affine τ ε ∘ straightBaseline)) q=_
  rw [mfderiv_comp q ((room_mdifferentiable room).mdifferentiableAt hs)
    (hi.contMDiff.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
    fderiv_comp q ((affine_smooth τ ε).differentiable (by simp) (x:=straightBaseline q))
      (ActualNativeTwistFitting.baseline_smooth.differentiable (by simp) (x:=q)),
    (affine_hasFDerivAt τ ε (straightBaseline q)).fderiv,baseline_fderiv]
  ext v; rfl

theorem original_baseline_derivative (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (q : rectangle) :
    mfderiv IPlane JFour B.beta (sourcePoint τ ε q.val)=
      (baselinePush G q).comp (baselineLinear.comp
        (fderiv ℝ (inverseSource τ ε) (sourcePoint τ ε q.val))) := by
  have he := G.fitting.1
  have hi : ContMDiffAt planeModel JFour ∞ (nativeBaseline room τ ε) q.val := by
    change ContMDiffAt planeModel JFour ∞
      (room.chart ∘ (affine τ ε ∘ straightBaseline)) q.val
    exact ((room.smooth _ (baseline_chart_mem G q)).contMDiffAt
      (room.chart.open_source.mem_nhds (baseline_chart_mem G q))).comp q.val
        (((affine_smooth τ ε).comp ActualNativeTwistFitting.baseline_smooth).contMDiff.contMDiffAt)
  rw [(original_inverse_germ G q).mfderiv_eq]
  have hq : inverseSource τ ε (sourcePoint τ ε q.val)=q.val := inverse_source he q.val
  rw [mfderiv_comp _ (by simpa only [hq] using hi.mdifferentiableAt (by simp))
    ((inverseSource_smooth τ ε).contMDiff.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,hq,
    native_baseline_derivative q.val (baseline_chart_mem G q)]
  ext v; rfl

/-- Exact old tangent range; the model plane is span(e0,e2). The source
inverse derivative is genuinely onto, reused from the existing source diffeomorphism. -/
theorem original_baseline_range (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (q : rectangle) :
    (mfderiv IPlane JFour B.beta (sourcePoint τ ε q.val)).range=
      ((baselinePush G q).comp baselineLinear).range := by
  rw [original_baseline_derivative G q]
  ext y; constructor
  · rintro ⟨v,rfl⟩
    exact ⟨fderiv ℝ (inverseSource τ ε) (sourcePoint τ ε q.val) v,rfl⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨v,hv⟩ := ActualNativeQuotientTransition.inverse_derivative_surjective (τ:=τ) G.fitting.1 q.val w
    refine ⟨v,?_⟩
    change baselinePush G q (baselineLinear (fderiv ℝ (inverseSource τ ε) (sourcePoint τ ε q.val) v))=_
    exact congrArg (fun z=>baselinePush G q (baselineLinear z)) hv

theorem baseline_quotient_nonzero (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (q : rectangle) :
    (Submodule.Quotient.mk (baselinePush G q ClosedBoundaryTwistPatch.e1) :
      DiskNormalQuotient B.beta (baselineBase G q))≠0 := by
  change (Submodule.Quotient.mk (baselinePush G q ClosedBoundaryTwistPatch.e1) :
    TangentSpace JFour (B.beta (sourcePoint τ ε q.val)) ⧸
      (mfderiv IPlane JFour B.beta (sourcePoint τ ε q.val)).range)≠0
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  change baselinePush G q ClosedBoundaryTwistPatch.e1∈
    (mfderiv IPlane JFour B.beta (sourcePoint τ ε q.val)).range at h
  rw [original_baseline_derivative G q] at h
  obtain ⟨v,hv⟩ := h
  apply e1_not_baseline_range
  exact ⟨fderiv ℝ (inverseSource τ ε) (sourcePoint τ ε q.val) v,
    (baselinePush_bijective G q).1 hv⟩

end Poincare4D.ActualOldBaselineNormalReading
