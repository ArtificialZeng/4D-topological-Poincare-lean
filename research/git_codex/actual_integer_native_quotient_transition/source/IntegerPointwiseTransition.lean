import IntegerNativeKernel
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerNativeQuotientTransition
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualIntegerFrequencyTwistPatch ActualIntegerFrequencyQuotient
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



def transitionMap {room : NativeRoom A E W F N B} {τ ε : ℝ} {m : ℤ} {d : ℂ→X}
    (G : PatchDisk room τ ε m d) (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (he : e.baseSet=univ) (hlin : e.IsLinear ℝ) (q : rectangle) : ℂ→L[ℝ]ℂ :=
  (nativeLinear G e he hlin q).comp (multiRightInverse m q.val)

theorem reading_factor {room : NativeRoom A E W F N B} {τ ε : ℝ} {m : ℤ} {d : ℂ→X}
    (G : PatchDisk room τ ε m d) (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (he : e.baseSet=univ) (hlin : e.IsLinear ℝ) (q : rectangle) (w : ActualBoundaryTwistStrip.Four) :
    nativeLinear G e he hlin q w=transitionMap G e he hlin q (multiReading m q.val w) := by
  have hm : w-multiRightInverse m q.val (multiReading m q.val w)∈(multiReading m q.val).ker := by
    change multiReading m q.val (w-multiRightInverse m q.val (multiReading m q.val w))=0
    rw [map_sub,model_right_inverse m q.val q.property.2.1]; simp
  rw [←nativeLinear_kernel G e he hlin q] at hm
  change nativeLinear G e he hlin q (w-multiRightInverse m q.val (multiReading m q.val w))=0 at hm
  rw [map_sub] at hm
  exact sub_eq_zero.mp hm

theorem transitionMap_bijective {room : NativeRoom A E W F N B} {τ ε : ℝ} {m : ℤ} {d : ℂ→X}
    (G : PatchDisk room τ ε m d) (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (he : e.baseSet=univ) (hlin : e.IsLinear ℝ) (q : rectangle) : Bijective (transitionMap G e he hlin q) := by
  constructor
  · apply (transitionMap G e he hlin q).toLinearMap.ker_eq_bot.mp
    ext z
    change transitionMap G e he hlin q z=0 ↔ z=0
    constructor
    · intro hz
      have hm : multiRightInverse m q.val z∈(nativeLinear G e he hlin q).ker := hz
      rw [nativeLinear_kernel G e he hlin q] at hm
      change multiReading m q.val (multiRightInverse m q.val z)=0 at hm
      rwa [model_right_inverse m q.val q.property.2.1] at hm
    · intro hz; simp [hz]
  · intro z
    obtain ⟨w,hw⟩ := nativeLinear_surjective G e he hlin q z
    exact ⟨multiReading m q.val w,(reading_factor G e he hlin q w).symm.trans hw⟩

def actualTransition {room : NativeRoom A E W F N B} {τ ε : ℝ} {m : ℤ} {d : ℂ→X}
    (G : PatchDisk room τ ε m d) (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (he : e.baseSet=univ) (hlin : e.IsLinear ℝ) (q : rectangle) : ℂ≃L[ℝ]ℂ :=
  (LinearEquiv.ofBijective (transitionMap G e he hlin q).toLinearMap
    (transitionMap_bijective G e he hlin q)).toContinuousLinearEquiv

theorem actualTransition_value {room : NativeRoom A E W F N B} {τ ε : ℝ} {m : ℤ} {d : ℂ→X}
    (G : PatchDisk room τ ε m d) (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (he : e.baseSet=univ) (hlin : e.IsLinear ℝ) (q : rectangle) (w : ActualBoundaryTwistStrip.Four) :
    nativeValue G e q w=actualTransition G e he hlin q (multiReading m q.val w) :=
  (nativeLinear_value G e he hlin q w).symm.trans (reading_factor G e he hlin q w)
end Poincare4D.ActualIntegerNativeQuotientTransition
