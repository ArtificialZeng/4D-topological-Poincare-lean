import NativeRatioTraceTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeBoundaryRatioTraces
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
open ActualOldBaselineNormalReading ActualNativeQuotientTransition
open ActualTwistWholeBoundaryIndex ActualLoopRatioWinding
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




open ActualNativeRatioTraceSpec

variable {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
  {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {U : Set X}
  {V : Set ActualBoundaryTwistStrip.Plane}

theorem new_inverse_germ (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (q : rectangle) : B'.beta =ᶠ[𝓝 (sourcePoint τ ε q.val)]
      (nativePatch room τ ε sg ∘ inverseSource τ ε) := by
  have hq : inverseSource τ ε (sourcePoint τ ε q.val)∈V := by
    change inverseSource τ ε (sourceMap τ ε q.val)∈V
    rw [inverse_source G.fitting.1]
    exact G.fitting.2.2.1 q.property
  have hv : ∀ᶠ z in 𝓝 (sourcePoint τ ε q.val), inverseSource τ ε z∈V :=
    (inverseSource_smooth τ ε).continuous.continuousAt.preimage_mem_nhds (G.fitting.2.1.mem_nhds hq)
  filter_upwards [hv] with z hz
  have h := G.new_patch hz
  change B'.beta (sourceMap τ ε (inverseSource τ ε z))=nativePatch room τ ε sg (inverseSource τ ε z) at h
  simpa only [source_inverse G.fitting.1,Function.comp_apply] using h

theorem geometry_patch_derivative (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (q : rectangle) :
    mfderiv IPlane JFour B'.beta (sourceMap τ ε q.val)=
      (tangentSpaceCast JFour (nativePatch room τ ε sg q.val) (B'.beta (sourceMap τ ε q.val)) :
        TangentSpace JFour (nativePatch room τ ε sg q.val) →L[ℝ]
        TangentSpace JFour (B'.beta (sourceMap τ ε q.val))) ∘L
      ((mfderiv sourceModel JFour room.chart (affine τ ε (patch sg q.val))) ∘L
        ((fderiv ℝ (affine τ ε ∘ patch sg) q.val) ∘L
          fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q.val))) := by
  have hs := (G.fitting.2.2.2.2.1 _ (G.fitting.2.2.1 q.property)).2 sg
  have hi : ContMDiffAt planeModel JFour ∞ (nativePatch room τ ε sg) q.val := by
    change ContMDiffAt planeModel JFour ∞
      (room.chart ∘ (affine τ ε ∘ patch sg)) q.val
    exact ((room.smooth _ hs).contMDiffAt (room.chart.open_source.mem_nhds hs)).comp q.val
      (((affine_smooth τ ε).comp (ActualNativeTwistFitting.patch_smooth sg)).contMDiff.contMDiffAt)
  have hg : B'.beta =ᶠ[𝓝 (sourceMap τ ε q.val)]
      (nativePatch room τ ε sg ∘ inverseSource τ ε) := new_inverse_germ G q
  rw [hg.mfderiv_eq]
  have hq : inverseSource τ ε (sourceMap τ ε q.val)=q.val := inverse_source G.fitting.1 q.val
  rw [mfderiv_comp _ (by simpa only [hq] using hi.mdifferentiableAt (by simp))
    ((inverseSource_smooth τ ε).contMDiff.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,hq,
    native_patch_derivative room sg q.val hs]
  ext v; rfl

/-- The actual open geometric equality supplies every PatchDisk field. -/
theorem geometryPatchDisk (G : RelativeTwistGeometry B B' theta room τ ε sg U V) :
    PatchDisk room τ ε sg B'.beta where
  epsilon_pos:=G.fitting.1
  source_mem:=G.source_mem
  chart_mem:=fun q hq=>(G.fitting.2.2.2.2.1 _ (G.fitting.2.2.1 hq)).2 sg
  point_eq:=fun q hq=>G.new_patch (G.fitting.2.2.1 hq)
  derivative_eq:=fun q hq=>geometry_patch_derivative G ⟨q,hq⟩

theorem relativeGeometryPatchDiskTarget_holds :
    relativeGeometryPatchDiskTarget (W:=W) (F:=F) (N:=N) := by
  intro B B' theta room τ ε sg U V G
  exact ⟨geometryPatchDisk G⟩

/-- The two native quotient formulas agree literally, by source definitions. -/
theorem nativeValue_eq_nativeReading
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    {e : Lens ≃ₜ ClosedDisk} {he : BoundaryComparison e}
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he))
    (q : rectangle) (w : ActualBoundaryTwistStrip.Four) :
    nativeValue (geometryPatchDisk G) D'.diskCoordinates q w=nativeReading G D' q w := rfl
end Poincare4D.ActualNativeBoundaryRatioTraces
