import IntegerTracePhysical
import IntegerPrescribedGeometry
import BoundaryGeometry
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

variable {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
  {room : NativeRoom A E W F N B} {τ ε η : ℝ} {m : ℤ} {U : Set X}
  {V D0 Vg : Set ActualBoundaryTwistStrip.Plane}
open ActualIntegerPrescribedSection

def oldDisk : InsertedDisk (X:=X) := ⟨B.beta,B.smooth,B.rank,B.interior_target⟩

theorem oldPatchDisk (G : Input B' theta room τ ε η m U V D0 Vg) :
    ActualIntegerNativeQuotientTransition.PatchDisk room τ ε 0 B.beta :=
  integerPatchDisk (B':=oldDisk (B:=B)) room (zeroFitting G) (zeroInsertion G) (zeroReplacement G)

theorem newPatchDisk (G : Input B' theta room τ ε η m U V D0 Vg) :
    ActualIntegerNativeQuotientTransition.PatchDisk room τ ε m B'.beta :=
  integerPatchDisk room G.fitting G.insertion G.same_map

variable (G : Input B' theta room τ ε η m U V D0 Vg)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)

 theorem oldReading_value (q : rectangle) :
    oldReading G e he D q=ActualIntegerNativeQuotientTransition.nativeValue
      (oldPatchDisk G) D.integer.diskCoordinates q ClosedBoundaryTwistPatch.e1 := by
  unfold ActualIntegerNativeQuotientTransition.nativeValue
  rw [integerFrequencyGeometryTarget_holds.1]
  rfl

theorem oldReading_continuous : Continuous (oldReading G e he D) := by
  have h := (ActualIntegerNativeQuotientTransition.nativeValue_continuous (oldPatchDisk G)
    D.integer.diskCoordinates D.integer.disk_baseSet).comp (continuous_id.prodMk (continuous_const (y:=ClosedBoundaryTwistPatch.e1)))
  exact h.congr (fun q=>(oldReading_value G e he D q).symm)

theorem oldReading_nonzero (q : rectangle) : oldReading G e he D q≠0 := by
  rw [oldReading_value]
  rw [ActualIntegerNativeQuotientTransition.actualTransition_value (oldPatchDisk G)
    D.integer.diskCoordinates D.integer.disk_baseSet D.integer.disk_linear]
  have hm : multiReading 0 q.val ClosedBoundaryTwistPatch.e1= -Complex.I := by
    apply reading_e1_eq_neg_I
    rw [ActualIntegerFrequencyQuotient.a_formula]
    simp [angle_m]
  rw [hm]
  exact (map_ne_zero_iff _ (ContinuousLinearEquiv.injective _)).mpr (neg_ne_zero.mpr Complex.I_ne_zero)

/-- The true OLD native baseline is nonzero over the entire original rectangle. -/
def oldReadingCM : C(rectangle,Punctured) :=
  ⟨fun q=>⟨oldReading G e he D q,oldReading_nonzero G e he D q⟩,
    (oldReading_continuous G e he D).subtype_mk _⟩

variable {e} {sigma : ActualBoundarySection B'.beta ActualWholeWhitneyBoundarySection.complexLens (sameSourceDiskHomeo e)}
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) sigma)

 theorem newReading_continuous : Continuous (fun q : rectangle=>newReading G D' q ClosedBoundaryTwistPatch.e1) :=
  (ActualIntegerNativeQuotientTransition.nativeValue_continuous (newPatchDisk G)
    D'.diskCoordinates D'.disk_baseSet).comp (continuous_id.prodMk (continuous_const (y:=ClosedBoundaryTwistPatch.e1)))

theorem modelReading_frontier_nonzero (q : frontier RectangleRadialExcision.rectangle) :
    multiReading m (ActualNativeRatioTraceSpec.frontierRectanglePoint q).val ClosedBoundaryTwistPatch.e1≠0 := by
  change multiReading m (q.val.re,q.val.im) ClosedBoundaryTwistPatch.e1≠0
  rcases ActualOriginalBoundaryRatioExcision.frontier_rectangle_sides q with h|h|h|h
  · rw [h,left_edge_reading];exact neg_ne_zero.mpr Complex.I_ne_zero
  · rw [h,right_edge_reading];exact neg_ne_zero.mpr Complex.I_ne_zero
  · rw [h,bottom_reading_formula];exact bottom_reading_nonzero m q.val.re
  · rw [h,top_edge_reading];exact neg_ne_zero.mpr Complex.I_ne_zero

theorem newReading_frontier_nonzero (q : frontier RectangleRadialExcision.rectangle) :
    newReading G D' (ActualNativeRatioTraceSpec.frontierRectanglePoint q) ClosedBoundaryTwistPatch.e1≠0 := by
  change ActualIntegerNativeQuotientTransition.nativeValue (newPatchDisk G) D'.diskCoordinates
    (ActualNativeRatioTraceSpec.frontierRectanglePoint q) ClosedBoundaryTwistPatch.e1≠0
  rw [ActualIntegerNativeQuotientTransition.actualTransition_value (newPatchDisk G)
    D'.diskCoordinates D'.disk_baseSet D'.disk_linear]
  exact (map_ne_zero_iff _ (ContinuousLinearEquiv.injective _)).mpr (modelReading_frontier_nonzero q)

#print axioms oldReading_nonzero
#print axioms newReading_frontier_nonzero

end Poincare4D.ActualIntegerNativeRatioTraces
