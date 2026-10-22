import IntegerTraceReading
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

open ActualNativeRatioTraceSpec
variable {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
  {room : NativeRoom A E W F N B} {τ ε η : ℝ} {m : ℤ} {U : Set X}
  {V D0 Vg : Set ActualBoundaryTwistStrip.Plane}
variable (G : Input B' theta room τ ε η m U V D0 Vg)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    {sigma : ActualBoundarySection B'.beta ActualWholeWhitneyBoundarySection.complexLens (sameSourceDiskHomeo e)}
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens (sameSourceDiskHomeo e) sigma)

def nativeFrontierRatio : C(frontier RectangleRadialExcision.rectangle,Punctured) :=
  ⟨fun q=>⟨newReading G D' (frontierRectanglePoint q) ClosedBoundaryTwistPatch.e1 /
      oldReading G e he D (frontierRectanglePoint q),
      div_ne_zero (newReading_frontier_nonzero G D' q) (oldReading_nonzero G e he D _)⟩,
    (((newReading_continuous G D').comp ActualNativeBoundaryRatioTraces.frontierRectanglePoint_continuous).div
      ((oldReading_continuous G e he D).comp ActualNativeBoundaryRatioTraces.frontierRectanglePoint_continuous)
      (fun q=>oldReading_nonzero G e he D (frontierRectanglePoint q))).subtype_mk _⟩

@[simp] theorem nativeFrontierRatio_value (q:frontier RectangleRadialExcision.rectangle) :
    (nativeFrontierRatio G e he D D' q).val=newReading G D' (frontierRectanglePoint q) ClosedBoundaryTwistPatch.e1 /
      oldReading G e he D (frontierRectanglePoint q) := rfl

def nativeBottomRatio : C(unitInterval,Punctured) :=
  (nativeFrontierRatio G e he D D').comp ActualNativeBoundaryRatioTraces.bottomFrontier

@[simp] theorem nativeBottomRatio_value (u:unitInterval) :
    (nativeBottomRatio G e he D D' u).val=newReading G D' (bottomRectanglePoint u) ClosedBoundaryTwistPatch.e1 /
      oldReading G e he D (bottomRectanglePoint u) := rfl

theorem nativeReading_sides (hmatch:CoordinateAgreement G e he D D')
    (q:rectangle) (hs:q.val.1=0 ∨ q.val.1=1 ∨ q.val.2=2) :
    newReading G D' q ClosedBoundaryTwistPatch.e1=oldReading G e he D q := by
  have hz : sourceMap τ ε q.val∉relativePatchInterior τ ε := by
    change sourcePoint τ ε q.val∉relativePatchInterior τ ε
    rw [ActualNativeBoundaryRatioTraces.sourcePoint_patchInterior_iff G.fitting.1]
    rcases hs with h|h|h <;> rw [h] <;> norm_num
  have hg : q.val.1<1/4 ∨ 3/4<q.val.1 ∨ 1<q.val.2 := by
    rcases hs with h|h|h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  have hp := multi_fixed_germs m hg
  have hc := hmatch (traceBase G q) hz (oldPush (room:=room) (τ:=τ) (ε:=ε) q ClosedBoundaryTwistPatch.e1)
  have hn : newReading G D' q ClosedBoundaryTwistPatch.e1=
      (D'.diskCoordinates ⟨traceBase G q,Submodule.Quotient.mk
        (tangentSpaceCast JFour (B.beta (sourceMap τ ε q.val)) (B'.beta (sourceMap τ ε q.val))
          (oldPush (room:=room) (τ:=τ) (ε:=ε) q ClosedBoundaryTwistPatch.e1))⟩).2 := by
    unfold newReading
    rw [hp]
    rfl
  exact hn.trans hc.symm

theorem nativeFrontierRatio_sides (hmatch:CoordinateAgreement G e he D D')
    (q:frontier RectangleRadialExcision.rectangle) (hs:q.val.re=0 ∨ q.val.re=1 ∨ q.val.im=2) :
    nativeFrontierRatio G e he D D' q=⟨1,one_ne_zero⟩ := by
  apply Subtype.ext
  change newReading G D' (frontierRectanglePoint q) ClosedBoundaryTwistPatch.e1 /
    oldReading G e he D (frontierRectanglePoint q)=1
  rw [nativeReading_sides G e he D D' hmatch _ hs]
  exact div_self (oldReading_nonzero G e he D _)

theorem nativeFrontierRatio_bottom (q:frontier RectangleRadialExcision.rectangle)
    (hq:q.val.re∈Icc (0:ℝ) 1) (hi:q.val.im=0) :
    nativeFrontierRatio G e he D D' q=nativeBottomRatio G e he D D' ⟨q.val.re,hq⟩ := by
  apply Subtype.ext
  change newReading G D' (frontierRectanglePoint q) ClosedBoundaryTwistPatch.e1 /
    oldReading G e he D (frontierRectanglePoint q)=
    newReading G D' (bottomRectanglePoint ⟨q.val.re,hq⟩) ClosedBoundaryTwistPatch.e1 /
    oldReading G e he D (bottomRectanglePoint ⟨q.val.re,hq⟩)
  have hp : frontierRectanglePoint q=bottomRectanglePoint ⟨q.val.re,hq⟩ := Subtype.ext (Prod.ext rfl hi)
  rw [hp]

theorem nativeBottomRatio_zero (hmatch:CoordinateAgreement G e he D D') :
    nativeBottomRatio G e he D D' 0=⟨1,one_ne_zero⟩ :=
  nativeFrontierRatio_sides G e he D D' hmatch (ActualNativeBoundaryRatioTraces.bottomFrontier 0) (Or.inl rfl)

theorem nativeBottomRatio_one (hmatch:CoordinateAgreement G e he D D') :
    nativeBottomRatio G e he D D' 1=⟨1,one_ne_zero⟩ :=
  nativeFrontierRatio_sides G e he D D' hmatch (ActualNativeBoundaryRatioTraces.bottomFrontier 1) (Or.inr (Or.inl rfl))

end Poincare4D.ActualIntegerNativeRatioTraces
