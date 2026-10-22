import IntegerGlobalFinal
import IntegerNativeMain
import NativeRatioTraceFinal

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

/-- Only the actual existing insertion outputs and literal OLD prescribed section.
No successful coordinate comparison, trace, nonzero loop, or winding is hidden here. -/
structure Input (B' : InsertedDisk (X:=X)) (theta : WholeBoundarySection B)
    (room : NativeRoom A E W F N B) (τ ε η : ℝ) (m : ℤ) (U : Set X)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane) where
  fitting : multiFittingLaws room U τ ε m V
  insertion : multiInsertionLaws room U τ ε η m V D Vg
  same_map : B'.beta=multiReplacement room τ ε η D m
  literal_old : LiteralTheta theta

variable {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
  {room : NativeRoom A E W F N B} {τ ε η : ℝ} {m : ℤ} {U : Set X}
  {V D0 Vg : Set ActualBoundaryTwistStrip.Plane}

/-- Actual original source point, with membership supplied by the existing fit. -/
def traceBase (G : Input B' theta room τ ε η m U V D0 Vg) (q : rectangle) :
    ActualWholeWhitneyBoundarySection.complexLens :=
  ⟨sourceMap τ ε q.val,by
    have h := (G.fitting.2.2.2.2.2 q.val q.property).2.2.2.2.1
    simpa only [sourceMap,ActualWholeWhitneyBoundarySection.complexLens,
      planeCoordinates.apply_symm_apply,Set.mem_preimage] using h⟩

def oldPush (q : rectangle) :
    ActualBoundaryTwistStrip.Four→L[ℝ] TangentSpace JFour (B.beta (sourceMap τ ε q.val)) :=
  (tangentSpaceCast JFour (nativeBaseline room τ ε q.val)
    (B.beta (sourceMap τ ε q.val))).toContinuousLinearMap.comp
      ((mfderiv sourceModel JFour room.chart (affine τ ε (straightBaseline q.val))).comp
        (ε • ContinuousLinearMap.id ℝ ActualBoundaryTwistStrip.Four))

def oldReading (G : Input B' theta room τ ε η m U V D0 Vg)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta) (q : rectangle) : ℂ :=
  (D.integer.diskCoordinates ⟨traceBase G q,
    Submodule.Quotient.mk (oldPush (room:=room) (τ:=τ) (ε:=ε) q ClosedBoundaryTwistPatch.e1)⟩).2

def newReading (G : Input B' theta room τ ε η m U V D0 Vg)
    {e : Lens ≃ₜ ClosedDisk} {sigma : ActualBoundarySection B'.beta
      ActualWholeWhitneyBoundarySection.complexLens (sameSourceDiskHomeo e)}
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) sigma) (q : rectangle) (w : ActualBoundaryTwistStrip.Four) : ℂ :=
  (D'.diskCoordinates ⟨traceBase G q,Submodule.Quotient.mk (tangentSpaceCast JFour
    (room.chart (affine τ ε (multiPatch m q.val))) (B'.beta (sourceMap τ ε q.val))
      (mfderiv sourceModel JFour room.chart (affine τ ε (multiPatch m q.val)) (ε • w)))⟩).2

/-- The original forall-vector coordinate comparison supplied separately by C1. -/
def CoordinateAgreement (G : Input B' theta room τ ε η m U V D0 Vg)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    {sigma : ActualBoundarySection B'.beta ActualWholeWhitneyBoundarySection.complexLens (sameSourceDiskHomeo e)}
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) sigma) : Prop :=
  ∀ z:ActualWholeWhitneyBoundarySection.complexLens,z.val∉relativePatchInterior τ ε →
    ∀ v:TangentSpace JFour (B.beta z),
      (D.integer.diskCoordinates ⟨z,Submodule.Quotient.mk v⟩).2=
      (D'.diskCoordinates ⟨z,Submodule.Quotient.mk
        (tangentSpaceCast JFour (B.beta z) (B'.beta z) v)⟩).2

/-- Genuine native integer trace target. sigma is the actual new section, whose
explicit value identification is produced by the separate prescribed-section task. -/
def integerNativeRatioTraceTarget : Prop :=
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

#print axioms integerNativeRatioTraceTarget
end Poincare4D.ActualIntegerNativeRatioTraces
