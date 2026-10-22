import IntegerTraceRatios
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerNativeRatioTraces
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



open ActualIntegerGlobalInsertionSpec ActualIntegerFrequencyTwistPatch
open ActualIntegerFrequencyQuotient

open ActualNativeRatioTraceSpec ActualIntegerPrescribedSection
open ActualNativeBoundaryRatioTraces (circleFrontier_lower circleFrontier_upper lowerFrontier_outside quotient_coordinates_smul)
variable {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
  {room : NativeRoom A E W F N B} {τ ε η : ℝ} {m : ℤ} {U : Set X}
  {V D0 Vg : Set ActualBoundaryTwistStrip.Plane}
variable (G : Input B' theta room τ ε η m U V D0 Vg)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    {sigma : ActualBoundarySection B'.beta ActualWholeWhitneyBoundarySection.complexLens (sameSourceDiskHomeo e)}
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens (sameSourceDiskHomeo e) sigma)
    (hsigma : ∀z:Circle,sigma.value z=Submodule.Quotient.mk
      (transportedPrescribedLift B B' theta (circleFrontier e he z)))

include hsigma in
theorem whole_loop_values (z:Circle) :
    (D.integer.loop z).val=(D.integer.diskCoordinates
      ⟨frontierBase (circleFrontier e he z),Submodule.Quotient.mk (theta.lift (circleFrontier e he z))⟩).2 ∧
    (D'.loop z).val=(D'.diskCoordinates
      ⟨frontierBase (circleFrontier e he z),Submodule.Quotient.mk
        (transportedPrescribedLift B B' theta (circleFrontier e he z))⟩).2 := by
  constructor
  · rw [D.integer.loop_value,D.sigma_value];rfl
  · rw [D'.loop_value,hsigma];rfl

include hsigma in
theorem whole_ratio_outside (hmatch:CoordinateAgreement G e he D D')
    (z:Circle) (hz:(frontierBase (circleFrontier e he z)).val∉relativePatchInterior τ ε) :
    loopQuotient D'.loop D.integer.loop z=⟨1,one_ne_zero⟩ := by
  have hc:=hmatch (frontierBase (circleFrontier e he z)) hz (theta.lift (circleFrontier e he z))
  have hl:(D'.loop z).val=(D.integer.loop z).val := by
    rw [(whole_loop_values e he D D' hsigma z).1,(whole_loop_values e he D D' hsigma z).2]
    exact hc.symm
  apply Subtype.ext
  change (D'.loop z).val/(D.integer.loop z).val=1
  rw [hl]
  exact div_self (D.integer.loop z).property

include hsigma in
theorem whole_ratio_upper_physical (hmatch:CoordinateAgreement G e he D D')
    (z:Circle) (hz:z.val.im≤0) : loopQuotient D'.loop D.integer.loop z=⟨1,one_ne_zero⟩ := by
  apply whole_ratio_outside G e he D D' hsigma hmatch
  rw [circleFrontier_upper e he z hz]
  exact upperFrontier_outside G _

theorem bottom_base (u:unitInterval) :
    frontierBase (lowerFrontier ⟨time τ ε ((u:ℝ),0),(multi_bottom_bounds room G.fitting u).1⟩)=
      traceBase G (bottomRectanglePoint u) := by
  apply Subtype.ext
  simp [frontierBase,lowerFrontier,lensDiam,WholeWhitneyCollar.diam,
    traceBase,sourceMap,oldSource,lowerRibbonSource,bottomRectanglePoint]

theorem prescribed_bottom_vector (u:unitInterval) :
    theta.lift (lowerFrontier ⟨time τ ε ((u:ℝ),0),(multi_bottom_bounds room G.fitting u).1⟩)=
      (theta.sign/ε) • oldPush (room:=room) (τ:=τ) (ε:=ε) (bottomRectanglePoint u) ClosedBoundaryTwistPatch.e1 := by
  rw [multi_actual_bottom_lift theta G.literal_old room G.fitting u]
  change tangentSpaceCast JFour _ _ (theta.sign •
      mfderiv sourceModel JFour room.chart _ ClosedBoundaryTwistPatch.e1)=
    (theta.sign/ε) • tangentSpaceCast JFour _ _
      (mfderiv sourceModel JFour room.chart _ (ε • ClosedBoundaryTwistPatch.e1))
  simp only [map_smul,smul_smul,div_mul_cancel₀ theta.sign G.fitting.1.ne']
  rfl

include G in
theorem bottom_scalar_nonzero : theta.sign/ε≠0 := by
  apply div_ne_zero _ G.fitting.1.ne'
  rcases theta.sign_unit with h|h <;> rw [h] <;> norm_num

include D' hsigma in
theorem old_loop_bottom_value (u:unitInterval) (z:Circle)
    (hz:circleFrontier e he z=lowerFrontier ⟨time τ ε ((u:ℝ),0),(multi_bottom_bounds room G.fitting u).1⟩) :
    (D.integer.loop z).val=(theta.sign/ε) • oldReading G e he D (bottomRectanglePoint u) := by
  rw [(whole_loop_values e he D D' hsigma z).1,hz,prescribed_bottom_vector G u,bottom_base G u]
  change (D.integer.diskCoordinates ⟨traceBase G (bottomRectanglePoint u),
    (theta.sign/ε) • (Submodule.Quotient.mk (oldPush (room:=room) (τ:=τ) (ε:=ε) (bottomRectanglePoint u) ClosedBoundaryTwistPatch.e1) :
      DiskNormalQuotient B.beta (traceBase G (bottomRectanglePoint u)))⟩).2=_
  exact quotient_coordinates_smul B.beta ActualWholeWhitneyBoundarySection.complexLens
    D.integer.diskCoordinates D.integer.disk_baseSet D.integer.disk_linear _ _ _

include D hsigma in
theorem new_loop_bottom_value (u:unitInterval) (z:Circle)
    (hz:circleFrontier e he z=lowerFrontier ⟨time τ ε ((u:ℝ),0),(multi_bottom_bounds room G.fitting u).1⟩) :
    (D'.loop z).val=(theta.sign/ε) • newReading G D' (bottomRectanglePoint u) ClosedBoundaryTwistPatch.e1 := by
  rw [(whole_loop_values e he D D' hsigma z).2]
  unfold transportedPrescribedLift
  rw [hz,prescribed_bottom_vector G u,bottom_base G u,map_smul]
  change (D'.diskCoordinates ⟨traceBase G (bottomRectanglePoint u),
    (theta.sign/ε) • (Submodule.Quotient.mk
      (tangentSpaceCast JFour (B.beta (sourceMap τ ε ((u:ℝ),0)))
        (B'.beta (sourceMap τ ε ((u:ℝ),0)))
        (oldPush (room:=room) (τ:=τ) (ε:=ε) (bottomRectanglePoint u) ClosedBoundaryTwistPatch.e1)) :
      DiskNormalQuotient B'.beta (traceBase G (bottomRectanglePoint u)))⟩).2=_
  rw [quotient_coordinates_smul B'.beta ActualWholeWhitneyBoundarySection.complexLens
    D'.diskCoordinates D'.disk_baseSet D'.disk_linear]
  unfold newReading
  simp only [bottomRectanglePoint]
  rw [multi_bottom]
  rfl

include hsigma in
theorem whole_ratio_bottom (u:unitInterval) (z:Circle)
    (hz:circleFrontier e he z=lowerFrontier ⟨time τ ε ((u:ℝ),0),(multi_bottom_bounds room G.fitting u).1⟩) :
    loopQuotient D'.loop D.integer.loop z=nativeBottomRatio G e he D D' u := by
  apply Subtype.ext
  change (D'.loop z).val/(D.integer.loop z).val=_
  rw [new_loop_bottom_value G e he D D' hsigma u z hz,old_loop_bottom_value G e he D D' hsigma u z hz]
  rw [nativeBottomRatio_value]
  simp only [Algebra.smul_def]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (bottom_scalar_nonzero G))

end Poincare4D.ActualIntegerNativeRatioTraces
