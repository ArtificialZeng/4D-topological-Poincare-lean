import IntegerTraceWhole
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
theorem whole_ratio_lower_physical (hmatch : CoordinateAgreement G e he D D')
    (z : Circle) (hz : 0≤z.val.im) :
    loopQuotient D'.loop D.integer.loop z=
      nativeBottomRatio G e he D D' (Set.projIcc 0 1 zero_le_one
        (((circleTime z:ℝ)-1/2)/ε+τ)) := by
  let x : ℝ := ((circleTime z:ℝ)-1/2)/ε+τ
  by_cases h0 : x≤0
  · rw [Set.projIcc_of_le_left zero_le_one h0]
    change loopQuotient D'.loop D.integer.loop z=nativeBottomRatio G e he D D' 0
    rw [nativeBottomRatio_zero G e he D D' hmatch]
    apply whole_ratio_outside G e he D D' hsigma hmatch
    rw [circleFrontier_lower e he z hz]
    exact lowerFrontier_outside G.fitting.1 _ (Or.inl h0)
  by_cases h1 : 1≤x
  · rw [Set.projIcc_of_right_le zero_le_one h1]
    change loopQuotient D'.loop D.integer.loop z=nativeBottomRatio G e he D D' 1
    rw [nativeBottomRatio_one G e he D D' hmatch]
    apply whole_ratio_outside G e he D D' hsigma hmatch
    rw [circleFrontier_lower e he z hz]
    exact lowerFrontier_outside G.fitting.1 _ (Or.inr h1)
  have hx : x∈Icc (0:ℝ) 1 := ⟨(lt_of_not_ge h0).le,(lt_of_not_ge h1).le⟩
  rw [Set.projIcc_of_mem zero_le_one hx]
  have ht : time τ ε (x,0)=(circleTime z:ℝ) := by
    dsimp [time,x]
    field_simp [G.fitting.1.ne']
    ring
  apply whole_ratio_bottom G e he D D' hsigma ⟨x,hx⟩ z
  rw [circleFrontier_lower e he z hz]
  congr 1
  exact Subtype.ext ht.symm

theorem integerNativeRatioTraceTarget_holds : integerNativeRatioTraceTarget (B:=B) := by
  intro B' theta room τ ε η m U V D0 Vg G e he D sigma hsigma D' hmatch
  refine ⟨nativeBottomRatio G e he D D',nativeFrontierRatio G e he D D',
    (bottom_time_bounds G).1,(bottom_time_bounds G).2,
    nativeBottomRatio_value G e he D D',nativeFrontierRatio_value G e he D D',
    nativeBottomRatio_zero G e he D D' hmatch,nativeBottomRatio_one G e he D D' hmatch,
    nativeFrontierRatio_bottom G e he D D',nativeFrontierRatio_sides G e he D D' hmatch,
    whole_ratio_lower_physical G e he D D' hsigma hmatch,whole_ratio_upper_physical G e he D D' hsigma hmatch⟩
#print axioms integerNativeRatioTraceTarget_holds
end Poincare4D.ActualIntegerNativeRatioTraces
