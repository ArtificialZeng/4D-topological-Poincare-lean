import IntegerBoundaryClassTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualIntegerBoundaryClass
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ActualImmersionSelfPairs ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualNativeTwistRoom ActualNativeTwistFitting
open ActualFramingCoordinateNaturality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}


variable {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}


open ActualPrescribedFramingConsumerSpec ActualIntegerGlobalInsertionSpec

open ActualIntegerFrequencyTwistPatch ActualIntegerFrequencyQuotient
open ActualGlobalBoundaryTwistInsertion ClosedBoundaryTwistPatch ActualBoundaryTwistStrip EndpointFlatTwistStrip

variable {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}


open ActualIntegerPrescribedSection

/-- Transport is exactly the fixed original sheet/arc/corner native curve.
No comparison of two freely chosen quotient frames occurs. -/
theorem transported_original_curve (B : ProtectedGenericDisk W.collar F N)
    (B' : InsertedDisk (X:=X)) (theta : WholeBoundarySection B)
    (hlit : LiteralTheta theta) (p : Frontier) :
    transportedPrescribedLift B B' theta p = originalCurveAtDisk (E:=E) B' theta.sign p := by
  unfold transportedPrescribedLift
  rw [hlit p]
  rfl

/-- Boundary base equality is used explicitly for equality in the native TOTAL
bundle, rather than silently identifying fibers over unrelated points. -/
theorem original_curve_marks (B : ProtectedGenericDisk W.collar F N)
    (B' : InsertedDisk (X:=X)) (theta : WholeBoundarySection B)
    (hlit : LiteralTheta theta)
    (hb : ∀ p : Frontier, B'.beta (frontierBase p) = B.beta (frontierBase p))
    (hc0 : B'.beta =ᶠ[𝓝 (planeCoordinates.symm (0,0))] B.beta)
    (hc1 : B'.beta =ᶠ[𝓝 (planeCoordinates.symm (1,0))] B.beta) :
    OriginalGeometricBoundaryClass B B' theta := by
  have hn := transported_original_curve B B' theta hlit
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_, hc0, hc1⟩
  · intro p
    rw [hn]
    apply Bundle.TotalSpace.ext ((hb p).trans (frontierNativeCurve_base B theta.sign p).symm)
    exact HEq.rfl
  · intro t h0 h1
    rw [hn]
    unfold originalCurveAtDisk
    rw [frontierNativeCurve_lower, edgeCurve_middle E theta.sign false t h0 h1]
    rfl
  · intro t h0 h1
    rw [hn]
    unfold originalCurveAtDisk
    rw [frontierNativeCurve_upper, edgeCurve_middle E theta.sign true t h0 h1]
    rfl
  · intro side
    cases side
    · rw [hn]
      change tangentSpaceCast JFour
        (frontierNativeCurve E theta.sign (lowerFrontier 0)).proj
        (B'.beta (frontierBase (lowerFrontier 0)))
        (frontierNativeCurve E theta.sign (lowerFrontier 0)).2 =
        tangentSpaceCast JFour (E.edges.F.C₀.map (cornerAxis false (cornerOrigin E)))
          (B'.beta (frontierBase (lowerFrontier 0))) (zeroCornerNative E false (cornerOrigin E))
      rw [frontierNativeCurve_lower, edgeCurve_zero]
    · rw [hn]
      change tangentSpaceCast JFour
        (frontierNativeCurve E theta.sign (upperFrontier 0)).proj
        (B'.beta (frontierBase (upperFrontier 0)))
        (frontierNativeCurve E theta.sign (upperFrontier 0)).2 =
        tangentSpaceCast JFour (E.edges.F.C₀.map (cornerAxis true (cornerOrigin E)))
          (B'.beta (frontierBase (upperFrontier 0))) (zeroCornerNative E true (cornerOrigin E))
      rw [frontierNativeCurve_upper, edgeCurve_zero]
  · intro side
    cases side
    · rw [hn]
      change tangentSpaceCast JFour
        (frontierNativeCurve E theta.sign (lowerFrontier 1)).proj
        (B'.beta (frontierBase (lowerFrontier 1)))
        (frontierNativeCurve E theta.sign (lowerFrontier 1)).2 =
        tangentSpaceCast JFour (E.edges.F.C₁.map (cornerAxis false (cornerOrigin E)))
          (B'.beta (frontierBase (lowerFrontier 1))) (oneCornerNative E false (cornerOrigin E))
      rw [frontierNativeCurve_lower, edgeCurve_one]
    · rw [hn]
      change tangentSpaceCast JFour
        (frontierNativeCurve E theta.sign (upperFrontier 1)).proj
        (B'.beta (frontierBase (upperFrontier 1)))
        (frontierNativeCurve E theta.sign (upperFrontier 1)).2 =
        tangentSpaceCast JFour (E.edges.F.C₁.map (cornerAxis true (cornerOrigin E)))
          (B'.beta (frontierBase (upperFrontier 1))) (oneCornerNative E true (cornerOrigin E))
      rw [frontierNativeCurve_upper, edgeCurve_one]

theorem integerOriginalBoundaryClassTarget_holds : integerOriginalBoundaryClassTarget (X:=X) (E:=E) (W:=W) (F:=F) (N:=N) := by
  intro B B' theta hlit room U τ ε η m V D Vg hf hil hbeta
  have hb := (insertionGeometry room hf hil hbeta).boundary_value
  obtain ⟨hη,hD,hrectD,hKD,hDV,hVgeq,hVgo,hRectVg,hVgV,
    hSourceSmooth,hInvSmooth,hInvSource,hSourceInv,hCompact,hChart,hlen,
    hSmooth,hRank,hInterior,hBoundary,hOutside,hGerm,hC0,hC1,
    hEq,hModelGerm,hInvChart,hDeriv,hInc,hFinite,hZero⟩ := hil
  have hc0 : B'.beta =ᶠ[𝓝 (planeCoordinates.symm (0,0))] B.beta := by
    simpa only [hbeta] using hC0
  have hc1 : B'.beta =ᶠ[𝓝 (planeCoordinates.symm (1,0))] B.beta := by
    simpa only [hbeta] using hC1
  refine ⟨original_curve_marks B B' theta hlit hb hc0 hc1, ?_⟩
  intro P e he w
  change Submodule.Quotient.mk (transportedPrescribedLift B B' theta (circleFrontier e he w)) = _
  rw [transported_original_curve B B' theta hlit]

#print axioms integerOriginalBoundaryClassTarget_holds
end Poincare4D.ActualIntegerBoundaryClass
