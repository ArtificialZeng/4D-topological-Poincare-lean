import IntegerCommonOrientationTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerCommonOrientation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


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




open ActualIntegerNativeQuotientTransition ActualTwistWholeBoundaryIndex ActualIntegerFramingObstruction
open ActualIntegerWholeBoundaryIndex ActualNativePatchBoundaryIndex

open ActualIntegerFrequencyQuotient ActualIntegerFrequencyTwistPatch ActualIntegerNativeBoundaryIndex

theorem multiReading_anchor (m : ℤ) :
    multiReading m (0,0)=multiReading 0 (0,0) := by
  have hu (k : ℤ) : ActualIntegerFrequencyQuotient.uColumn k (0,0)=![1,0,0,0] := multi_bottom_tangent k 0 1
  have hv (k : ℤ) : ActualIntegerFrequencyQuotient.vColumn k (0,0)=![0,0,1,0] := by
    simpa [ActualIntegerFrequencyQuotient.vColumn,angle_m,flatTime_left (by norm_num : (0:ℝ)≤1/4)] using multi_bottom_inward k 0
  simp only [multiReading,normalReflect,ActualIntegerFrequencyQuotient.shear,ActualIntegerFrequencyQuotient.lengthV,ActualIntegerFrequencyQuotient.aCoeff,ActualIntegerFrequencyQuotient.bCoeff,ActualIntegerFrequencyQuotient.dCoeff,hu,hv]

theorem multiPatch_anchor (m : ℤ) :
    multiPatch m originalCorner.val=straightBaseline originalCorner.val := by
  simpa [originalCorner,straightBaseline] using multi_bottom m 0

theorem native_anchor_agreement
    (room : NativeRoom A E W F N B) (τ ε : ℝ) (d : ℤ → ℂ → X)
    (P : ∀ m, ActualIntegerNativeQuotientTransition.PatchDisk room τ ε m (d m))
    (eold : Trivialization ℂ (π ℂ (NormalFiber B.beta ActualWholeWhitneyBoundarySection.complexLens)))
    (en : ∀ m, Trivialization ℂ (π ℂ (NormalFiber (d m) ActualWholeWhitneyBoundarySection.complexLens)))
    (hm : ∀ m (z : ActualWholeWhitneyBoundarySection.complexLens),
      z.val∉relativePatchInterior τ ε → ∀ v : TangentSpace JFour (B.beta z),
      (eold ⟨z,Submodule.Quotient.mk v⟩).2=
      (en m ⟨z,Submodule.Quotient.mk
        (tangentSpaceCast JFour (B.beta z) (d m z) v)⟩).2)
    (m n : ℤ) (w : ActualBoundaryTwistStrip.Four) :
    nativeValue (P m) (en m) originalCorner w = nativeValue (P n) (en n) originalCorner w := by
  let z : ActualWholeWhitneyBoundarySection.complexLens :=
    ⟨sourcePoint τ ε originalCorner.val,(P 0).source_mem originalCorner.val originalCorner.property⟩
  have hout : z.val∉relativePatchInterior τ ε :=
    ActualTwoSignTransitionOrientation.anchor_outside (P 0).epsilon_pos
  let v : TangentSpace JFour (B.beta z) := tangentSpaceCast JFour
    (room.chart (affine τ ε (straightBaseline originalCorner.val))) (B.beta z)
    (mfderiv sourceModel JFour room.chart (affine τ ε (straightBaseline originalCorner.val)) (ε • w))
  have hv (k : ℤ) : nativeValue (P k) (en k) originalCorner w=
      (en k ⟨z,Submodule.Quotient.mk
        (tangentSpaceCast JFour (B.beta z) (d k z) v)⟩).2 := by
    unfold nativeValue
    rw [multiPatch_anchor k]
    rfl
  exact (hv m).trans ((hm m z hout v).symm.trans ((hm n z hout v).trans (hv n).symm))

theorem integerCommonOrientationTarget_holds : integerCommonOrientationTarget (B:=B) := by
  intro room τ ε d P eold en hen hlin hm m n q q'
  let Lm := actualTransition (P m) (en m) (hen m) (hlin m)
  let Ln := actualTransition (P n) (en n) (hen n) (hlin n)
  have heq : Lm originalCorner=Ln originalCorner := by
    apply ContinuousLinearEquiv.ext
    funext z
    obtain ⟨w,hw⟩ := multiReading_surjective 0 originalCorner.val originalCorner.property.2.1 z
    change multiReading 0 (0,0) w=z at hw
    have h := native_anchor_agreement room τ ε d P eold en hm m n w
    rw [actualTransition_value,actualTransition_value] at h
    change Lm originalCorner (multiReading m (0,0) w)=Ln originalCorner (multiReading n (0,0) w) at h
    rw [multiReading_anchor m,multiReading_anchor n] at h
    simpa only [hw] using h
  exact (ActualTwoSignTransitionOrientation.orientationSign_constant Lm
    (actualTransition_continuous _ _ _ _) q originalCorner).trans
    ((congrArg orientationSign heq).trans
      (ActualTwoSignTransitionOrientation.orientationSign_constant Ln
        (actualTransition_continuous _ _ _ _) originalCorner q'))
#print axioms integerCommonOrientationTarget_holds
end Poincare4D.ActualIntegerCommonOrientation
