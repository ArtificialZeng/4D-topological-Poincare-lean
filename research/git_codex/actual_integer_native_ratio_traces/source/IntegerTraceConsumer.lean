import IntegerTraceFinal
import IntegerPrescribedMain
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

theorem integerNativeRatioTrace_raw_consumer :
  ∀ (B' : InsertedDisk (X:=X)) (theta : WholeBoundarySection B)
    (room : NativeRoom A E W F N B) (τ ε η : ℝ) (m : ℤ) (U : Set X)
    (V D0 Vg : Set ActualBoundaryTwistStrip.Plane)
    (G : Input B' theta room τ ε η m U V D0 Vg)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (sigma : ActualBoundarySection B'.beta ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e)),
    (∀ z:Circle,sigma.value z=Submodule.Quotient.mk
      (transportedPrescribedLift B B' theta (circleFrontier e he z))) →
    ∀ D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) sigma,
    CoordinateAgreement G e he D D' →
    ∃ (ell : C(unitInterval,Punctured))
      (rho : C(frontier RectangleRadialExcision.rectangle,Punctured)),
      (0<1/2-ε*τ) ∧ (1/2+ε*(1-τ)<1) ∧
      (∀ u:unitInterval,(ell u).val=
        newReading G D' (ActualNativeRatioTraceSpec.bottomRectanglePoint u) ClosedBoundaryTwistPatch.e1 /
        oldReading G e he D (ActualNativeRatioTraceSpec.bottomRectanglePoint u)) ∧
      (∀ q:frontier RectangleRadialExcision.rectangle,(rho q).val=
        newReading G D' (ActualNativeRatioTraceSpec.frontierRectanglePoint q) ClosedBoundaryTwistPatch.e1 /
        oldReading G e he D (ActualNativeRatioTraceSpec.frontierRectanglePoint q)) ∧
      ell 0=⟨1,one_ne_zero⟩ ∧ ell 1=⟨1,one_ne_zero⟩ ∧
      (∀ q:frontier RectangleRadialExcision.rectangle,∀ hq:q.val.re∈Icc (0:ℝ) 1,
        q.val.im=0 → rho q=ell ⟨q.val.re,hq⟩) ∧
      (∀ q:frontier RectangleRadialExcision.rectangle,
        q.val.re=0 ∨ q.val.re=1 ∨ q.val.im=2 → rho q=⟨1,one_ne_zero⟩) ∧
      (∀ z:Circle,0≤z.val.im → loopQuotient D'.loop D.integer.loop z=
        ell (Set.projIcc 0 1 zero_le_one (((circleTime z:ℝ)-1/2)/ε+τ))) ∧
      (∀ z:Circle,z.val.im≤0 → loopQuotient D'.loop D.integer.loop z=⟨1,one_ne_zero⟩)
 := by
  exact integerNativeRatioTraceTarget_holds (B:=B)

variable {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
  {room : NativeRoom A E W F N B} {τ ε η : ℝ} {m : ℤ} {U : Set X}
  {V D0 Vg : Set ActualBoundaryTwistStrip.Plane}
open ActualIntegerPrescribedSection
/-- Literal produced section adapter; equality to the old prescribed lift is rfl. -/
theorem integerPrescribedRatio_consumer
    (G:Input B' theta room τ ε η m U V D0 Vg)
    (P:IntegerPrescribedData B B' theta) (e:Lens ≃ₜ ClosedDisk) (he:BoundaryComparison e)
    (D:WholeBoundaryIntegerData B e he theta)
    (D':ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) (integerInsertedSigma P e he))
    (hmatch:CoordinateAgreement G e he D D') :
    ∃ (ell : C(unitInterval,Punctured))
      (rho : C(frontier RectangleRadialExcision.rectangle,Punctured)),
      (0<1/2-ε*τ) ∧ (1/2+ε*(1-τ)<1) ∧
      (∀ u:unitInterval,(ell u).val=
        newReading G D' (ActualNativeRatioTraceSpec.bottomRectanglePoint u) ClosedBoundaryTwistPatch.e1 /
        oldReading G e he D (ActualNativeRatioTraceSpec.bottomRectanglePoint u)) ∧
      (∀ q:frontier RectangleRadialExcision.rectangle,(rho q).val=
        newReading G D' (ActualNativeRatioTraceSpec.frontierRectanglePoint q) ClosedBoundaryTwistPatch.e1 /
        oldReading G e he D (ActualNativeRatioTraceSpec.frontierRectanglePoint q)) ∧
      ell 0=⟨1,one_ne_zero⟩ ∧ ell 1=⟨1,one_ne_zero⟩ ∧
      (∀ q:frontier RectangleRadialExcision.rectangle,∀ hq:q.val.re∈Icc (0:ℝ) 1,
        q.val.im=0 → rho q=ell ⟨q.val.re,hq⟩) ∧
      (∀ q:frontier RectangleRadialExcision.rectangle,
        q.val.re=0 ∨ q.val.re=1 ∨ q.val.im=2 → rho q=⟨1,one_ne_zero⟩) ∧
      (∀ z:Circle,0≤z.val.im → loopQuotient D'.loop D.integer.loop z=
        ell (Set.projIcc 0 1 zero_le_one (((circleTime z:ℝ)-1/2)/ε+τ))) ∧
      (∀ z:Circle,z.val.im≤0 → loopQuotient D'.loop D.integer.loop z=⟨1,one_ne_zero⟩)
 :=
  integerNativeRatioTraceTarget_holds B' theta room τ ε η m U V D0 Vg G e he D
    (integerInsertedSigma P e he) (fun _=>rfl) D' hmatch

#print axioms integerNativeRatioTrace_raw_consumer
#print axioms integerPrescribedRatio_consumer
end Poincare4D.ActualIntegerNativeRatioTraces
