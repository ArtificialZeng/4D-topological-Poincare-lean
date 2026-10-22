import GeometryPatchDisk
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

theorem frontierRectanglePoint_continuous : Continuous frontierRectanglePoint :=
  ((Complex.continuous_re.prodMk Complex.continuous_im).comp continuous_subtype_val).subtype_mk _

theorem nativeReading_continuous
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    {e : Lens ≃ₜ ClosedDisk} {he : BoundaryComparison e}
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he)) :
    Continuous (fun q : rectangle=>nativeReading G D' q ClosedBoundaryTwistPatch.e1) :=
  (nativeValue_continuous (geometryPatchDisk G) D'.diskCoordinates D'.disk_baseSet).comp
    (continuous_id.prodMk continuous_const)

theorem nativeReading_frontier_nonzero
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    {e : Lens ≃ₜ ClosedDisk} {he : BoundaryComparison e}
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he))
    (q : frontier RectangleRadialExcision.rectangle) :
    nativeReading G D' (frontierRectanglePoint q) ClosedBoundaryTwistPatch.e1≠0 := by
  obtain ⟨L,_hL,_hc,_hi,_hv,b,_hb,hm,c,hc,_hw⟩ :=
    ActualNativePatchBoundaryIndex.nativeBoundaryLaws_holds room τ ε sg B'.beta
      (geometryPatchDisk G) D'.diskCoordinates D'.disk_baseSet D'.disk_linear
      G.tau_left G.tau_right G.tau_flat G.tau_derivative
  let z := b.symm q
  have hz : b z=q := b.apply_symm_apply q
  have hv := hc z
  have hqq : (⟨planeOf (b z).val,hm z⟩ : rectangle)=frontierRectanglePoint q :=
    Subtype.ext (congrArg (fun p : frontier RectangleRadialExcision.rectangle=>planeOf p.val) hz)
  rw [hqq] at hv
  have hn := (c z).property
  rw [hv] at hn
  exact hn

/-- Literal ratio on EVERY original rectangle frontier point. -/
def nativeFrontierRatio
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he)) :
    C(frontier RectangleRadialExcision.rectangle,Punctured) :=
  ⟨fun q=>⟨nativeReading G D' (frontierRectanglePoint q) ClosedBoundaryTwistPatch.e1 /
      baselineValue G e he D (frontierRectanglePoint q),
      div_ne_zero (nativeReading_frontier_nonzero G D' q)
        (baselineValue_nonzero G e he D (frontierRectanglePoint q))⟩,
    (((nativeReading_continuous G D').comp frontierRectanglePoint_continuous).div
      ((baselineValue_continuous G e he D).comp frontierRectanglePoint_continuous)
      (fun q=>baselineValue_nonzero G e he D (frontierRectanglePoint q))).subtype_mk _⟩

@[simp] theorem nativeFrontierRatio_value
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he))
    (q : frontier RectangleRadialExcision.rectangle) :
    (nativeFrontierRatio G e he D D' q).val=
      nativeReading G D' (frontierRectanglePoint q) ClosedBoundaryTwistPatch.e1 /
        baselineValue G e he D (frontierRectanglePoint q) := rfl
end Poincare4D.ActualNativeBoundaryRatioTraces
