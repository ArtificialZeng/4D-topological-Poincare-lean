import IntegerPrescribedTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualIntegerPrescribedSection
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

/-- Derived genuine geometry only; every field is supplied from raw C2 clauses below. -/
structure InsertionGeometry (room : NativeRoom A E W F N B) (τ ε : ℝ) (m : ℤ) where
  patch : ActualIntegerNativeQuotientTransition.PatchDisk room τ ε m B'.beta
  boundary_value : ∀ p : Frontier,B'.beta (frontierBase p)=B.beta (frontierBase p)
  outside_germ : ∀ z∈complexLens,z∉relativeStrip τ ε → B'.beta =ᶠ[𝓝 z] B.beta

/-- Actual adapter; no successful PatchDisk is accepted as a premise. -/
theorem insertionGeometry (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ}
    {m : ℤ} {V D Vg : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room U τ ε m V)
    (hil : multiInsertionLaws room U τ ε η m V D Vg)
    (hbeta : B'.beta=multiReplacement room τ ε η D m) :
    InsertionGeometry (B':=B') room τ ε m := by
  rcases hil with ⟨hη,hD,hrectD,hKD,hDV,hVgeq,hVgo,hRectVg,hVgV,
    hSourceSmooth,hInvSmooth,hInvSource,hSourceInv,hCompact,hChart,hlen,
    hSmooth,hRank,hInterior,hBoundary,hOutside,hGerm,hC0,hC1,
    hEq,hModelGerm,hInvChart,hDeriv,hInc,hFinite,hZero⟩
  refine ⟨?_,?_,?_⟩
  · exact {
      epsilon_pos := hf.1
      source_mem := by
        intro q hq
        change planeCoordinates (sourceMap τ ε q)∈lens
        simpa only [sourceMap,planeCoordinates.apply_symm_apply] using
          (hf.2.2.2.2.2 q hq).2.2.2.2.1
      chart_mem := fun q hq => (hf.2.2.2.2.1 q (hf.2.2.1 hq)).2.1
      point_eq := by
        intro q hq
        simpa only [hbeta,ActualIntegerNativeQuotientTransition.integerNativePatch,multiNative]
          using hEq (hRectVg hq)
      derivative_eq := by
        intro q hq
        rw [hbeta]
        simpa only [ActualIntegerNativeQuotientTransition.integerNativePatch,multiNative]
          using hDeriv q (hRectVg hq) }
  · intro p
    rw [hbeta]
    exact hBoundary _ (by simpa only [mem_preimage,frontierBase,planeCoordinates.apply_symm_apply] using p.property)
  · intro z hz hout
    simpa only [hbeta] using hGerm z hz hout

theorem integerPatchDisk (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ}
    {m : ℤ} {V D Vg : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room U τ ε m V)
    (hil : multiInsertionLaws room U τ ε η m V D Vg)
    (hbeta : B'.beta=multiReplacement room τ ε η D m) :
    ActualIntegerNativeQuotientTransition.PatchDisk room τ ε m B'.beta :=
  (insertionGeometry room hf hil hbeta).patch

theorem multi_bottom_bounds (room : NativeRoom A E W F N B) {τ ε : ℝ} {U : Set X}
    {m : ℤ} {V : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room U τ ε m V) (u : unitInterval) :
    time τ ε ((u:ℝ),0)∈Icc (0:ℝ) 1 ∧
    endpointRoom E≤time τ ε ((u:ℝ),0) ∧ time τ ε ((u:ℝ),0)≤1-endpointRoom E ∧
    |time τ ε ((u:ℝ),0)-1/2|<room.delta := by
  have hq : ((u:ℝ),(0:ℝ))∈rectangle := ⟨u.property,⟨le_rfl,by norm_num⟩⟩
  obtain ⟨hfit,_,_,⟨w,hw,heq⟩,_,_⟩ := hf.2.2.2.2.2 _ hq
  have he : w=(0,time τ ε ((u:ℝ),0)) := by
    apply lowerRibbonSource.injective
    simpa only [oldSource,mul_zero] using heq
  rw [he] at hw
  have hm : endpointRoom E≤E.edges.F.width/16 := min_le_right _ _
  exact ⟨⟨by linarith [hw.2.1,E.edges.F.width_pos],by linarith [hw.2.2,E.edges.F.width_pos]⟩,
    by linarith [hw.2.1,E.edges.F.width_pos,hm],
    by linarith [hw.2.2,E.edges.F.width_pos,hm],hfit⟩

theorem multi_actual_bottom_lift (theta : WholeBoundarySection B) (hlit : LiteralTheta theta)
    (room : NativeRoom A E W F N B) {τ ε : ℝ} {U : Set X} {m : ℤ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : multiFittingLaws room U τ ε m V)
    (u : unitInterval) :
    theta.lift (lowerFrontier ⟨time τ ε ((u:ℝ),0),(multi_bottom_bounds room hf u).1⟩)=
      tangentSpaceCast JFour
        (room.chart (affine τ ε (straightBaseline ((u:ℝ),0))))
        (B.beta (frontierBase (lowerFrontier
          ⟨time τ ε ((u:ℝ),0),(multi_bottom_bounds room hf u).1⟩)))
        (theta.sign • mfderiv sourceModel JFour room.chart
          (affine τ ε (straightBaseline ((u:ℝ),0))) ClosedBoundaryTwistPatch.e1) := by
  let t : unitInterval := ⟨time τ ε ((u:ℝ),0),(multi_bottom_bounds room hf u).1⟩
  have hb := multi_bottom_bounds room hf u
  have hx : affine τ ε (straightBaseline ((u:ℝ),0))=![time τ ε ((u:ℝ),0),0,0,0] := by
    ext i;fin_cases i <;> simp [affine,straightBaseline,time]
  rw [hx]
  rw [ActualTwistedWholePrescribedSection.literal_lower_middle theta hlit t hb.2.1 hb.2.2.1]
  have hn : room.sphere.normal=CanonicalSphereArcNormal.canonicalNativeNormal γL :=
    funext (ActualTwistedWholePrescribedSection.canonical_normal_equal room)
  rw [←hn]
  obtain ⟨ha,hv⟩ := room.canonical_lift (time τ ε ((u:ℝ),0)) hb.2.2.2
  rw [map_smul,←hv,ActualTwistedWholePrescribedSection.cast_transport]
  rfl

end Poincare4D.ActualIntegerPrescribedSection
