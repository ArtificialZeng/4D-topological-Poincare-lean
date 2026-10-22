import PhysicalSourceGeometry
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
variable (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he))

/-- The whole loops use the SAME prescribed lift, in their actual quotients. -/
theorem whole_loop_values (z : Circle) :
    (D.integer.loop z).val=(D.integer.diskCoordinates
      ⟨frontierBase (circleFrontier e he z),Submodule.Quotient.mk (theta.lift (circleFrontier e he z))⟩).2 ∧
    (D'.loop z).val=(D'.diskCoordinates
      ⟨frontierBase (circleFrontier e he z),Submodule.Quotient.mk
        (transportedPrescribedLift B B' theta (circleFrontier e he z))⟩).2 := by
  constructor
  · rw [D.integer.loop_value,D.sigma_value]
    rfl
  · rw [D'.loop_value]
    rfl

theorem whole_ratio_outside (hmatch : RelativeCoordinateAgreement G e he D D')
    (z : Circle) (hz : (frontierBase (circleFrontier e he z)).val∉relativePatchInterior τ ε) :
    loopQuotient D'.loop D.integer.loop z=⟨1,one_ne_zero⟩ := by
  have hc := hmatch (frontierBase (circleFrontier e he z)) hz (theta.lift (circleFrontier e he z))
  have hl : (D'.loop z).val=(D.integer.loop z).val := by
    rw [(whole_loop_values G e he D D' z).1,(whole_loop_values G e he D D' z).2]
    exact hc.symm
  apply Subtype.ext
  change (D'.loop z).val/(D.integer.loop z).val=1
  rw [hl]
  exact div_self (D.integer.loop z).property

theorem whole_ratio_upper_physical (hmatch : RelativeCoordinateAgreement G e he D D')
    (z : Circle) (hz : z.val.im≤0) :
    loopQuotient D'.loop D.integer.loop z=⟨1,one_ne_zero⟩ := by
  apply whole_ratio_outside G e he D D' hmatch
  rw [circleFrontier_upper e he z hz]
  exact upperFrontier_outside G _

/-- Arbitrary genuine REAL-linear normal coordinates respect real scaling. -/
theorem quotient_coordinates_smul (f : ℂ→X) (K : Set ℂ)
    (ee : Trivialization ℂ (π ℂ (NormalFiber f K))) (hbase : ee.baseSet=univ)
    (hlinear : ee.IsLinear ℝ) (z : K) (v : DiskNormalQuotient f z) (a : ℝ) :
    (ee ⟨z,a • v⟩).2=a • (ee ⟨z,v⟩).2 := by
  let _ := hlinear
  have hz : z∈ee.baseSet := by rw [hbase]; trivial
  simpa only [ee.linearEquivAt_apply (R:=ℝ) z hz] using
    (ee.linearEquivAt ℝ z hz).map_smul a v

end Poincare4D.ActualNativeBoundaryRatioTraces
